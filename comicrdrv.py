#!/usr/bin/env python3
"""
Comic Reader  (customtkinter + Pillow)

Setup (Arch):
    sudo pacman -S tk python-pillow
    pip install customtkinter --break-system-packages     # or: yay -S python-customtkinter

Run:
    python comic_reader.py                 # uses your saved folders
    python comic_reader.py "/path/to/comics"   # also adds that folder

Modes:
    Casual  - the normal library (folders + recent history saved while in Casual).
    Private - behind a PIN (set on first use). Has its own folder list and its own
              recent history, saved the same way as Casual's but never shown or mixed
              into it. Switch with the Casual/Private toggle in the header or the Mode
              menu. Ctrl+L (or switching back to Casual) locks it instantly.
    Forgot the PIN? Delete the "pin" entry in the config file below.

Settings (folders, cover size, PIN hash, reading mode, animate speed) are saved in
~/.config/comic_reader/config.json
Image folders and .cbz archives under a library directory are treated as comics.

Menu bar:
    File  -> Add Folder, Manage Folders, Open Recent, Refresh, Quit
    View  -> Library / Recent, Pages <-> Scroll mode, Animate, Fullscreen, Shuffle

Library:
    Library / Recent tabs, cover size slider, "Per row" box, Ctrl+wheel to resize.
    Search bar (Ctrl+F): type words, every word must appear in the title. Esc clears.
    Related titles (same series, Vol/Ch/number differences) are placed next to each other.
    Right-click a cover to open / delete it.

Reading modes (toolbar "Pages | Scroll" switch, or press M; remembered between runs):
    Pages   - one page at a time, flip with Prev / Next.
    Scroll  - every page stacked top to bottom in one long strip (webtoon style).
              Pages load lazily as you scroll. GIFs show their first frame here.
              Left/Right (or PageUp/PageDown) jump to the previous / next page.

Animate (bottom bar, or press A):
    Asks how many seconds each page should get, then plays the comic hands-free.
      Pages mode  - every page is shown for that many seconds. If the page is taller
                    than the window (zoomed in, Fit width, webtoon pages...) it glides
                    from the top to the bottom of the page during those seconds, then
                    moves on to the next page. Pages that already fit just wait.
      Scroll mode - the strip glides continuously at a speed that covers one page
                    height per "seconds per page".
    While it runs:  P pause/resume,  [ and ] (or the - / + buttons) change the speed,
                    A or the Stop button ends it.  "Loop when finished" is optional.
                    Scrolling / dragging by hand while it plays is fine: in Scroll
                    mode it carries on from wherever you moved to.

Keys (reader):
    Left / Right / PageUp / PageDown   previous / next page
    Space / Shift+Space                scroll down / up (flips page at the edge in Pages mode)
    Up / Down, mouse wheel             scroll   (Shift+wheel = horizontal)
    Ctrl + wheel, + / -                zoom
    0 or F                             fit to screen   (Scroll mode: fit to width)
    W                                  fit to width
    1                                  100 %
    M                                  switch Pages / Scroll mode
    S                                  toggle shuffle
    A                                  start / stop Animate
    P                                  pause / resume Animate
    [ / ]                              Animate slower / faster
    Delete                             delete current page (from disk)
    Ctrl+Delete                        delete the ENTIRE comic folder/archive (from disk)
    Esc / Backspace                    back to library (Esc leaves fullscreen first)
Global:
    F11 fullscreen, Ctrl+O add folder, Ctrl+F search, F5 refresh, Ctrl+Q quit
"""
import bisect
import hashlib
import hmac
import io
import json
import math
import os
import queue
import random
import re
import shutil
import stat
import sys
import time
import zipfile
import tkinter as tk
from concurrent.futures import ThreadPoolExecutor
from tkinter import filedialog, messagebox

import customtkinter as ctk
from PIL import Image, ImageOps, ImageTk

# ───────────────────────────── CONFIG ──────────────────────────────
DEFAULT_DIR = None   # no implicit library path; add folders from the UI or command line
CONFIG_PATH = os.path.expanduser("~/.config/comic_reader/config.json")
MAX_RECENT = 40

EXTS = {".jpg", ".jpeg", ".png", ".gif", ".bmp", ".webp"}
THUMB_RATIO = 260 / 180
DEFAULT_SIZE = 180
SIZE_MIN, SIZE_MAX = 90, 500
MIN_TW = 50
CELL_EXTRA = 32
ZOOM_STEP = 1.25
MIN_ZOOM, MAX_ZOOM = 0.02, 10.0
MAX_PIXELS = 60_000_000
FRAME_CACHE_BYTES = 300_000_000
SCROLL_GAP = 4                      # px between pages in Scroll mode
SCROLL_MIN_ZOOM, SCROLL_MAX_ZOOM = 0.2, 4.0

# Animate (auto-play)
AUTO_DEFAULT_SECS = 5.0
AUTO_MIN_SECS, AUTO_MAX_SECS = 0.5, 600.0
AUTO_TICK_MS = 16                   # ~60 updates per second
NORMAL_Y_INCREMENT = 40             # canvas vertical scroll step used outside Animate

# theme
BG, PANEL, CARD, CANVAS_BG = "#16161a", "#202026", "#2b2b33", "#0c0c0f"
FG, MUTED, ACCENT = "#e6e6e6", "#9a9aa5", "#4f8cff"
BTN, BTN_H = "#34343d", "#44444f"
DANGER, DANGER_H = "#7a2e2e", "#a03a3a"
FONT = "Noto Sans"

ctk.set_appearance_mode("dark")
ctk.set_default_color_theme("blue")

Image.MAX_IMAGE_PIXELS = None
_R = getattr(Image, "Resampling", Image)
RESAMPLE, RESAMPLE_FAST = _R.LANCZOS, _R.BILINEAR


# ───────────────────────────── helpers ─────────────────────────────
def natural_key(s):
    return [int(t) if t.isdigit() else t.lower() for t in re.split(r"(\d+)", s)]


def series_key(name):
    """Normalised title used to group related comics together
    (e.g. 'Fox Tail Vol 1', 'Fox Tail Vol 2', 'Fox Tail - 03' all share 'fox tail')."""
    s = name.lower()
    s = re.sub(r"[\[\(\{].*?[\]\)\}]", " ", s)                       # drop [group] (year) tags
    s = re.sub(r"\b(vol(ume)?|ch(apter)?|part|pt|issue|ep(isode)?|no)\b\.?\s*\d+.*$", "", s)
    s = re.sub(r"[\d_\-\.#]+", " ", s)                               # drop numbers/separators
    s = re.sub(r"\s+", " ", s).strip()
    return s or name.lower()


CBZ_EXT = ".cbz"
PAGE_REF_PREFIX = "cbz://"


def is_cbz(path):
    return str(path).lower().endswith(CBZ_EXT)


def make_cbz_page(archive_path, member):
    return PAGE_REF_PREFIX + os.path.abspath(archive_path) + "::" + member


def split_cbz_page(page_ref):
    if not isinstance(page_ref, str) or not page_ref.startswith(PAGE_REF_PREFIX):
        return None
    value = page_ref[len(PAGE_REF_PREFIX):]
    archive, sep, member = value.partition("::")
    if not sep:
        return None
    return archive, member


def page_name(page_ref):
    parsed = split_cbz_page(page_ref)
    return os.path.basename(parsed[1]) if parsed else os.path.basename(page_ref)


def recent_page_value(page_ref):
    parsed = split_cbz_page(page_ref)
    return parsed[1] if parsed else os.path.basename(page_ref)


def page_ref_from_recent(comic, saved_page):
    if not saved_page:
        return None
    if is_cbz(comic["path"]):
        return make_cbz_page(comic["path"], saved_page)
    return os.path.join(comic["path"], saved_page)


def open_page_bytes(page_ref):
    parsed = split_cbz_page(page_ref)
    if parsed:
        archive, member = parsed
        with zipfile.ZipFile(archive, "r") as zf:
            return io.BytesIO(zf.read(member))
    with open(page_ref, "rb") as f:
        return io.BytesIO(f.read())


def delete_cbz_page(page_ref):
    """Remove one image from a CBZ by safely rebuilding the archive."""
    parsed = split_cbz_page(page_ref)
    if not parsed:
        raise ValueError("Not a CBZ page")
    archive, member = parsed
    temp = archive + ".rewrite.tmp"
    try:
        with zipfile.ZipFile(archive, "r") as src, zipfile.ZipFile(temp, "w") as dst:
            for info in src.infolist():
                if info.filename == member:
                    continue
                dst.writestr(info, src.read(info.filename))
        with zipfile.ZipFile(temp, "r") as check:
            bad = check.testzip()
            if bad:
                raise zipfile.BadZipFile(f"Archive verification failed at {bad}")
        os.replace(temp, archive)
    except Exception:
        try:
            if os.path.exists(temp):
                os.remove(temp)
        except OSError:
            pass
        raise


def list_images(dirpath, filenames):
    return sorted(
        (os.path.join(dirpath, f) for f in filenames
         if os.path.splitext(f)[1].lower() in EXTS),
        key=lambda p: natural_key(os.path.basename(p)),
    )


def scan_comics(roots, exclude=()):
    """Find image folders and CBZ archives under the configured library roots."""
    comics, seen = [], set()
    multi = len(roots) > 1
    ex = [os.path.realpath(p) for p in exclude]

    def blocked(p):
        rp = os.path.realpath(p)
        return any(rp == x or rp.startswith(x + os.sep) for x in ex)

    for root in roots:
        if os.path.isfile(root) and is_cbz(root):
            c = comic_from_path(root)
            if c:
                real_archive = os.path.realpath(root)
                if real_archive not in seen:
                    seen.add(real_archive)
                    comics.append(c)
            continue
        if not os.path.isdir(root):
            continue
        base = os.path.basename(os.path.abspath(root)) or root
        for dirpath, dirnames, filenames in os.walk(root):
            if ex and blocked(dirpath):
                dirnames[:] = []
                continue
            dirnames.sort(key=natural_key)

            # Folder comics (direct image files only)
            pages = list_images(dirpath, filenames)
            real = os.path.realpath(dirpath)
            if pages and real not in seen:
                seen.add(real)
                rel = os.path.relpath(dirpath, root)
                name = base if rel == "." else rel
                if multi and rel != ".":
                    name = f"{base}/{rel}"
                comics.append({"name": name, "path": dirpath, "pages": pages})

            # CBZ archives are individual comics, wherever they appear in the tree.
            for filename in filenames:
                if not filename.lower().endswith(CBZ_EXT):
                    continue
                archive = os.path.join(dirpath, filename)
                real_archive = os.path.realpath(archive)
                if real_archive in seen:
                    continue
                try:
                    with zipfile.ZipFile(archive, "r") as zf:
                        members = sorted(
                            (i.filename for i in zf.infolist()
                             if not i.is_dir()
                             and os.path.splitext(i.filename)[1].lower() in EXTS),
                            key=natural_key)
                    if not members:
                        continue
                except (OSError, zipfile.BadZipFile):
                    continue
                seen.add(real_archive)
                rel_dir = os.path.relpath(dirpath, root)
                title = os.path.splitext(filename)[0]
                name = title if rel_dir == "." else os.path.join(rel_dir, title)
                if multi:
                    name = f"{base}/{name}"
                comics.append({
                    "name": name,
                    "path": archive,
                    "pages": [make_cbz_page(archive, member) for member in members],
                })

    comics.sort(key=lambda c: (series_key(c["name"]), natural_key(c["name"])))
    return comics


def comic_from_path(path):
    """Build a comic from either a folder or a CBZ archive (used by Recent)."""
    if is_cbz(path):
        try:
            with zipfile.ZipFile(path, "r") as zf:
                members = sorted(
                    (i.filename for i in zf.infolist()
                     if not i.is_dir()
                     and os.path.splitext(i.filename)[1].lower() in EXTS),
                    key=natural_key)
        except (OSError, zipfile.BadZipFile):
            return None
        if not members:
            return None
        return {
            "name": os.path.splitext(os.path.basename(path))[0],
            "path": path,
            "pages": [make_cbz_page(path, member) for member in members],
        }

    try:
        pages = list_images(path, os.listdir(path))
    except OSError:
        return None
    if not pages:
        return None
    return {"name": os.path.basename(path.rstrip("/")) or path, "path": path, "pages": pages}


def make_thumb(path, w):
    h = int(round(w * THUMB_RATIO))
    try:
        with Image.open(open_page_bytes(path)) as src:
            try:
                src.draft("RGB", (w * 2, h * 2))
            except Exception:
                pass
            im = src.convert("RGB")
    except Exception:
        im = Image.new("RGB", (w, h), "#5a2a2a")
    im.thumbnail((w, h), RESAMPLE)
    canvas = Image.new("RGB", (w, h), CARD)
    canvas.paste(im, ((w - im.width) // 2, (h - im.height) // 2))
    return canvas


def image_size(path):
    """Displayed (width, height) of an image without decoding it (EXIF rotation aware)."""
    try:
        with Image.open(open_page_bytes(path)) as im:
            w, h = im.size
            try:
                if im.getexif().get(274) in (5, 6, 7, 8):
                    w, h = h, w
            except Exception:
                pass
            return max(1, w), max(1, h)
    except Exception:
        return 800, 1200


def _force(func, path, *_):
    os.chmod(path, stat.S_IWRITE)
    func(path)


def delete_path(path):
    if os.path.isdir(path):
        if sys.version_info >= (3, 12):
            shutil.rmtree(path, onexc=_force)
        else:
            shutil.rmtree(path, onerror=_force)
    else:
        try:
            os.remove(path)
        except PermissionError:
            os.chmod(path, stat.S_IWRITE)
            os.remove(path)


def wheel_steps(e):
    if getattr(e, "num", None) == 4:
        return 1
    if getattr(e, "num", None) == 5:
        return -1
    if sys.platform == "darwin":
        return e.delta
    return e.delta / 120


def units(steps, mult=3):
    n = int(round(steps * mult))
    if n == 0 and steps:
        n = 1 if steps > 0 else -1
    return n


def clamp_secs(v):
    return max(AUTO_MIN_SECS, min(AUTO_MAX_SECS, float(v)))


def load_config():
    cfg = {"dirs": [], "private_dirs": [], "pin": None, "recent": [], "private_recent": [],
           "size": DEFAULT_SIZE, "per_row": "Auto", "read_mode": "page",
           "auto_secs": AUTO_DEFAULT_SECS, "auto_loop": False}
    try:
        with open(CONFIG_PATH, "r", encoding="utf-8") as f:
            cfg.update(json.load(f))
    except (OSError, ValueError):
        if DEFAULT_DIR and os.path.isdir(DEFAULT_DIR):
            cfg["dirs"] = [DEFAULT_DIR]
    if cfg.get("read_mode") not in ("page", "scroll"):
        cfg["read_mode"] = "page"
    try:
        cfg["auto_secs"] = clamp_secs(cfg.get("auto_secs", AUTO_DEFAULT_SECS))
    except (TypeError, ValueError):
        cfg["auto_secs"] = AUTO_DEFAULT_SECS
    cfg["auto_loop"] = bool(cfg.get("auto_loop", False))
    return cfg


def save_config(cfg):
    try:
        os.makedirs(os.path.dirname(CONFIG_PATH), exist_ok=True)
        with open(CONFIG_PATH, "w", encoding="utf-8") as f:
            json.dump(cfg, f, indent=2)
        os.chmod(CONFIG_PATH, 0o600)          # config holds the PIN hash + private paths
    except OSError:
        pass


def button(parent, text, cmd, width=None, kind="normal", **kw):
    colors = {
        "normal": (BTN, BTN_H),
        "accent": (ACCENT, "#3d74dc"),
        "danger": (DANGER, DANGER_H),
    }[kind]
    b = ctk.CTkButton(parent, text=text, command=cmd, fg_color=colors[0], hover_color=colors[1],
                      corner_radius=8, height=30, font=(FONT, 12), **kw)
    if width:
        b.configure(width=width)
    return b


# ───────────────────────────── PIN ─────────────────────────────
def hash_pin(pin, salt=None):
    salt = salt or os.urandom(16)
    h = hashlib.pbkdf2_hmac("sha256", pin.encode("utf-8"), salt, 200_000)
    return {"salt": salt.hex(), "hash": h.hex()}


def check_pin(pin, rec):
    if not rec:
        return False
    try:
        h = hashlib.pbkdf2_hmac("sha256", pin.encode("utf-8"), bytes.fromhex(rec["salt"]), 200_000)
        return hmac.compare_digest(h.hex(), rec["hash"])
    except (KeyError, ValueError, TypeError):
        return False


def ask_pin(app, title, prompt, confirm=False):
    """Modal PIN box. Returns the typed PIN, or None if cancelled."""
    result = {"v": None}
    win = ctk.CTkToplevel(app)
    win.title(title)
    win.geometry("440x350" if confirm else "440x350")
    win.configure(fg_color=BG)
    win.resizable(False, False)
    win.transient(app)

    ctk.CTkLabel(win, text=prompt, font=(FONT, 14), text_color=FG).pack(pady=(20, 10))
    e1 = ctk.CTkEntry(win, show="•", width=220, justify="center",
                      placeholder_text="PIN (min 4 characters)" if confirm else "PIN")
    e1.pack(pady=4)
    e2 = None
    if confirm:
        e2 = ctk.CTkEntry(win, show="•", width=220, justify="center",
                          placeholder_text="Repeat PIN")
        e2.pack(pady=4)
    err = ctk.CTkLabel(win, text="", text_color="#e67e7e", font=(FONT, 11))
    err.pack(pady=(2, 0))

    def ok(_e=None):
        v = e1.get()
        if confirm and len(v) < 4:
            err.configure(text="PIN must be at least 4 characters")
            return
        if e2 is not None and e2.get() != v:
            err.configure(text="PINs do not match")
            return
        if not v:
            return
        result["v"] = v
        win.destroy()

    row = tk.Frame(win, bg=BG)
    row.pack(pady=10)
    button(row, "OK", ok, width=90, kind="accent").pack(side="left", padx=6)
    button(row, "Cancel", win.destroy, width=90).pack(side="left", padx=6)
    e1.bind("<Return>", ok)
    if e2 is not None:
        e2.bind("<Return>", ok)
    win.bind("<Escape>", lambda _e: win.destroy())
    win.protocol("WM_DELETE_WINDOW", win.destroy)
    win.after(150, lambda: (win.lift(), e1.focus_force()))
    try:
        win.wait_visibility()
        win.grab_set()
    except tk.TclError:
        pass
    app.wait_window(win)
    return result["v"]


def ask_auto(app, secs, loop):
    """Modal 'Animate' box. Returns (seconds_per_page, loop) or None if cancelled."""
    result = {"v": None}
    win = ctk.CTkToplevel(app)
    win.title("Animate")
    win.geometry("460x380")
    win.configure(fg_color=BG)
    win.resizable(False, False)
    win.transient(app)

    ctk.CTkLabel(win, text="Seconds per page", font=(FONT, 15, "bold"), text_color=FG).pack(
        pady=(18, 4))
    ctk.CTkLabel(
        win, text_color=MUTED, font=(FONT, 11), justify="center",
        text="Each page gets this much time.\nPages taller than the window (zoomed in)\n"
             "glide from top to bottom during it.").pack()
    entry = ctk.CTkEntry(win, width=140, justify="center", font=(FONT, 16))
    entry.insert(0, f"{secs:g}")
    entry.pack(pady=(12, 6))

    presets = tk.Frame(win, bg=BG)
    presets.pack(pady=2)

    def preset(v):
        entry.delete(0, "end")
        entry.insert(0, f"{v:g}")
        entry.focus_set()

    for v in (2, 3, 5, 8, 12, 20):
        button(presets, f"{v}s", lambda v=v: preset(v), width=44).pack(side="left", padx=3)

    loop_var = tk.BooleanVar(value=bool(loop))
    ctk.CTkCheckBox(win, text="Loop when finished", variable=loop_var, font=(FONT, 12)).pack(
        pady=(14, 2))
    err = ctk.CTkLabel(win, text="", text_color="#e67e7e", font=(FONT, 11))
    err.pack(pady=(2, 0))

    def ok(_e=None):
        raw = entry.get().strip().replace(",", ".")
        try:
            v = float(raw)
        except ValueError:
            err.configure(text="Enter a number of seconds, e.g. 5 or 7.5")
            return
        if not (AUTO_MIN_SECS <= v <= AUTO_MAX_SECS):
            err.configure(text=f"Use a value between {AUTO_MIN_SECS:g} and {AUTO_MAX_SECS:g}")
            return
        result["v"] = (v, bool(loop_var.get()))
        win.destroy()

    row = tk.Frame(win, bg=BG)
    row.pack(pady=12)
    button(row, "Start", ok, width=100, kind="accent").pack(side="left", padx=6)
    button(row, "Cancel", win.destroy, width=100).pack(side="left", padx=6)
    entry.bind("<Return>", ok)
    win.bind("<Escape>", lambda _e: win.destroy())
    win.protocol("WM_DELETE_WINDOW", win.destroy)

    def focus():
        win.lift()
        entry.focus_force()
        entry.select_range(0, "end")

    win.after(150, focus)
    try:
        win.wait_visibility()
        win.grab_set()
    except tk.TclError:
        pass
    app.wait_window(win)
    return result["v"]


# ───────────────────────────── library ─────────────────────────────
class Library(tk.Frame):
    def __init__(self, app):
        super().__init__(app, bg=BG)
        self.app = app
        self.loaded = False
        self.mode = "Library"          # "Library" | "Recent"
        self.query = ""                # current (lower-cased) search text
        self.search_var = tk.StringVar()
        self._search_job = None
        self.comics = []
        self.by_path = {}
        self.cards = []
        self.card_by_cover = {}
        self.cols = 0
        self.thumb_cache = {}
        self.pending = {}
        self.q = queue.Queue()
        self.generation = 0
        self.executor = ThreadPoolExecutor(max_workers=4)
        self.per_row_val = app.cfg.get("per_row", "Auto")
        self.size_var = tk.DoubleVar(value=app.cfg.get("size", DEFAULT_SIZE))
        self.thumb_w = int(self.size_var.get())
        self._apply_job = None
        self._built_mode = None         # which mode the current grid was built for
        self._built_comics = None       # the comics list it was built from (identity check)

        # ── header ──
        header = ctk.CTkFrame(self, fg_color=PANEL, corner_radius=0)
        header.pack(fill="x")
        top = tk.Frame(header, bg=PANEL)
        top.pack(fill="x", padx=12, pady=(10, 4))
        self.heading = ctk.CTkLabel(top, text="Comic Library", font=(FONT, 18, "bold"),
                                    text_color=FG)
        self.heading.pack(side="left")
        self.mode_sw = ctk.CTkSegmentedButton(top, values=["Casual", "Private"],
                                              command=app.on_mode_click, font=(FONT, 12))
        self.mode_sw.set("Private" if app.zone == "private" else "Casual")
        self.mode_sw.pack(side="left", padx=(16, 0))
        self.tabs = ctk.CTkSegmentedButton(top, values=["Library", "Recent"],
                                           command=self.set_mode, font=(FONT, 12))
        self.tabs.set("Library")
        self.tabs.pack(side="left", padx=16)
        self.info = ctk.CTkLabel(top, text="", text_color=MUTED, font=(FONT, 11))
        self.info.pack(side="left")

        right = tk.Frame(top, bg=PANEL)
        right.pack(side="right")
        button(right, "Fullscreen", app.toggle_fullscreen).pack(side="right", padx=(6, 0))
        button(right, "Refresh", self.refresh).pack(side="right", padx=(6, 0))
        button(right, "🔀 Shuffle comic", self.shuffle_comic, kind="accent").pack(
            side="right", padx=(6, 0))
        button(right, "Folders", app.manage_folders).pack(side="right", padx=(6, 0))
        button(right, "+ Add folder", app.add_directory, kind="accent").pack(side="right", padx=(6, 0))

        ctl = tk.Frame(header, bg=PANEL)
        ctl.pack(fill="x", padx=12, pady=(0, 10))
        ctk.CTkLabel(ctl, text="Cover size", text_color=MUTED, font=(FONT, 11)).pack(side="left")
        self.size_scale = ctk.CTkSlider(ctl, from_=SIZE_MIN, to=SIZE_MAX, width=170,
                                        variable=self.size_var,
                                        command=lambda _v: self._schedule_apply())
        self.size_scale.pack(side="left", padx=(8, 20))
        ctk.CTkLabel(ctl, text="Per row", text_color=MUTED, font=(FONT, 11)).pack(side="left")
        self.per_row_menu = ctk.CTkOptionMenu(
            ctl, values=["Auto"] + [str(i) for i in range(1, 13)], width=80,
            command=self._on_mode, fg_color=BTN, button_color=BTN_H,
            button_hover_color=ACCENT, font=(FONT, 12))
        self.per_row_menu.set(self.per_row_val)
        self.per_row_menu.pack(side="left", padx=8)
        if self.per_row_val != "Auto":
            self.size_scale.configure(state="disabled")

        # search bar
        ctk.CTkLabel(ctl, text="Search", text_color=MUTED, font=(FONT, 11)).pack(
            side="left", padx=(20, 0))
        self.search_entry = ctk.CTkEntry(ctl, textvariable=self.search_var, width=280,
                                         placeholder_text="Search by name...  (Ctrl+F)",
                                         font=(FONT, 12))
        self.search_entry.pack(side="left", padx=8)
        button(ctl, "✕", self._clear_search, width=32).pack(side="left")
        self.search_var.trace_add("write", self._on_search)
        self.search_entry.bind(
            "<Escape>", lambda e: (self._clear_search(), self.canvas.focus_set(), "break")[-1])

        # ── grid ──
        body = tk.Frame(self, bg=BG)
        body.pack(fill="both", expand=True)
        self.canvas = tk.Canvas(body, bg=BG, highlightthickness=0, yscrollincrement=30)
        vsb = ctk.CTkScrollbar(body, orientation="vertical", command=self.canvas.yview)
        self.canvas.configure(yscrollcommand=vsb.set)
        vsb.pack(side="right", fill="y")
        self.canvas.pack(side="left", fill="both", expand=True)
        self.canvas.bind("<Button-1>", lambda e: self.canvas.focus_set())

        self.grid_frame = tk.Frame(self.canvas, bg=BG)
        self.win_id = self.canvas.create_window((0, 0), window=self.grid_frame, anchor="nw")
        self.grid_frame.bind(
            "<Configure>",
            lambda e: self.canvas.configure(scrollregion=self.canvas.bbox("all")))
        self.canvas.bind("<Configure>", self._on_canvas_configure)

        self.placeholder = self._make_placeholder(self.thumb_w)
        self.menu = tk.Menu(self, tearoff=0, bg=PANEL, fg=FG, activebackground=ACCENT,
                            activeforeground="#fff", bd=0)
        self.after(60, self._poll)

    # ── search ──
    def _on_search(self, *_):
        if self._search_job:
            self.after_cancel(self._search_job)
        self._search_job = self.after(200, self._run_search)      # debounce typing

    def _run_search(self):
        self._search_job = None
        q = self.search_var.get().strip().lower()
        if q == self.query:
            return
        self.query = q
        self.rebuild()
        self.canvas.yview_moveto(0)

    def _clear_search(self):
        self.search_var.set("")

    def reset_search(self):
        """Clear the search without triggering a rebuild (used when switching modes)."""
        if self._search_job:
            self.after_cancel(self._search_job)
            self._search_job = None
        self.query = ""
        self.search_var.set("")

    def _filter(self, comics):
        words = self.query.split()
        if not words:
            return comics
        return [c for c in comics if all(w in c["name"].lower() for w in words)]

    # ── data ──
    def apply_zone(self):
        """Sync header widgets with the current mode (casual / private)."""
        priv = self.app.zone == "private"
        self.heading.configure(text="Private Library" if priv else "Comic Library")
        self.mode_sw.set("Private" if priv else "Casual")

    def refresh(self):
        """Rescan the disk, then rebuild the grid."""
        hide = self.app.cfg["private_dirs"] if self.app.zone == "casual" else ()
        self.comics = scan_comics(self.app.active_dirs(), exclude=hide)
        self.by_path = {c["path"]: c for c in self.comics}
        self.loaded = True
        self.app.reader.modified = False
        self.rebuild()

    def set_mode(self, value):
        self.mode = value
        self.rebuild()
        self.canvas.yview_moveto(0)

    def shuffle_comic(self):
        """Open a random comic from the currently displayed gallery."""
        comics = [card["comic"] for card in self.cards]
        if not comics:
            messagebox.showinfo("Shuffle comic", "There are no comics to shuffle.", parent=self.app)
            return
        self.app.open_comic(random.choice(comics))

    def _recent_comics(self):
        out = []
        for ent in self.app.active_recent():
            c = self.by_path.get(ent["path"]) or comic_from_path(ent["path"])
            if c:
                out.append((c, ent))
        return out

    def _message(self, text, button_cmd=None, button_text=None):
        box = tk.Frame(self.grid_frame, bg=BG)
        box.grid(padx=30, pady=40)
        ctk.CTkLabel(box, text=text, text_color=MUTED, font=(FONT, 14), justify="left").pack()
        if button_cmd:
            button(box, button_text, button_cmd, kind="accent").pack(pady=14)

    def rebuild(self):
        self.generation += 1
        self.pending.clear()
        for w in self.grid_frame.winfo_children():
            w.destroy()
        self.cards = []
        self.cols = 0

        dirs = self.app.active_dirs()
        missing = [d for d in dirs if not os.path.isdir(d)]
        warn = f"   -   {len(missing)} folder(s) missing" if missing else ""

        if self.mode == "Recent":
            items = [(c, e) for c, e in self._recent_comics() if self._filter([c])]
            self.info.configure(text=f"{len(items)} recent{warn}")
            if not items:
                self._message("No matching recent comics." if self.query
                              else "Nothing opened yet.\nComics you read show up here.")
            for comic, ent in items:
                try:
                    pg = comic["pages"].index(page_ref_from_recent(comic, ent.get("page", "")))
                    sub = f"page {pg + 1} / {len(comic['pages'])}"
                except ValueError:
                    sub = f"{len(comic['pages'])} pages"
                self.cards.append(self._make_card(comic, sub, ent.get("page")))
        else:
            shown = self._filter(self.comics)
            count = (f"{len(shown)} of {len(self.comics)} comics" if self.query
                     else f"{len(self.comics)} comics in {len(dirs)} folder(s)")
            self.info.configure(text=f"{count}{warn}")
            if not dirs:
                self._message("No library folders yet.", self.app.add_directory, "+ Add folder")
            elif not self.comics:
                self._message("No folders, images, or CBZ archives found.", self.app.add_directory, "+ Add folder")
            elif not shown:
                self._message(f'No comics match "{self.query}".')
            for comic in shown:
                self.cards.append(self._make_card(comic, f"{len(comic['pages'])} pages", None))

        self.card_by_cover = {c["cover"]: c for c in self.cards}
        self._apply(force=True)
        self._built_mode = self.mode
        self._built_comics = self.comics

    def show_current(self):
        """Called when returning to the library without new data (e.g. after closing a
        comic). Reuses the existing grid instead of tearing down and recreating every
        card, which is what made going back to the library feel laggy. "Recent" is
        always rebuilt since the read order / resume pages change on every page view."""
        if self.mode == "Recent" or self.mode != self._built_mode or self.comics is not self._built_comics:
            self.rebuild()

    # ── cards ──
    def _make_placeholder(self, tw):
        th = int(round(tw * THUMB_RATIO))
        ph = tk.PhotoImage(width=tw, height=th)
        ph.put(CARD, to=(0, 0, tw, th))
        return ph

    def _make_card(self, comic, sub, resume_page):
        frame = tk.Frame(self.grid_frame, bg=CARD, cursor="hand2",
                         highlightthickness=2, highlightbackground=CARD)
        img = tk.Label(frame, image=self.placeholder, bg=CARD, bd=0)
        img.pack(padx=6, pady=(6, 2))
        name = comic["name"] if len(comic["name"]) <= 60 else comic["name"][:57] + "..."
        txt = tk.Label(frame, text=f"{name}\n{sub}", bg=CARD, fg=FG,
                       wraplength=self.thumb_w, justify="center", font=(FONT, 9))
        txt.pack(padx=6, pady=(2, 8))

        start = page_ref_from_recent(comic, resume_page)
        for w in (frame, img, txt):
            w.bind("<Button-1>", lambda e, c=comic, s=start: self.app.open_comic(c, s))
            w.bind("<Button-3>", lambda e, c=comic: self._popup(e, c))
            w.bind("<Button-2>", lambda e, c=comic: self._popup(e, c))
            w.bind("<Enter>", lambda e, f=frame: f.configure(highlightbackground=ACCENT))
            w.bind("<Leave>", lambda e, f=frame: f.configure(highlightbackground=CARD))
        return {"frame": frame, "img": img, "txt": txt, "comic": comic,
                "cover": comic["pages"][0], "photo": None}

    # ── sizing ──
    @staticmethod
    def _bucket(tw):
        return max(SIZE_MIN * 2, int(math.ceil(tw / 60.0)) * 60)

    def _schedule_apply(self):
        if self._apply_job:
            self.after_cancel(self._apply_job)
        self._apply_job = self.after(80, self._apply)

    def _on_mode(self, value):
        self.per_row_val = value
        self.app.cfg["per_row"] = value
        self.size_scale.configure(state="normal" if value == "Auto" else "disabled")
        self._schedule_apply()

    def _apply(self, force=False):
        self._apply_job = None
        if not self.cards:
            return
        width = max(self.canvas.winfo_width(), 1)
        mode = self.per_row_val
        if mode == "Auto":
            tw = int(self.size_var.get())
            cols = max(1, width // (tw + CELL_EXTRA))
        else:
            cols = int(mode)
            tw = max(MIN_TW, width // cols - CELL_EXTRA)
        self.app.cfg["size"] = int(self.size_var.get())

        if tw != self.thumb_w or force:
            self.thumb_w = tw
            self.placeholder = self._make_placeholder(tw)
            need = self._bucket(tw)
            for card in self.cards:
                self._show(card)
                card["txt"].configure(wraplength=tw)
                cover = card["cover"]
                im = self.thumb_cache.get(cover)
                if (im is None or im.width < tw) and self.pending.get(cover, 0) < need:
                    self.pending[cover] = need
                    self.executor.submit(self._job, self.generation, cover, need)

        if cols != self.cols or force:
            for c in range(max(cols, self.cols)):
                self.grid_frame.grid_columnconfigure(c, weight=1 if c < cols else 0)
            self.cols = cols
            for i, card in enumerate(self.cards):
                card["frame"].grid(row=i // cols, column=i % cols, padx=8, pady=8, sticky="n")

    def _on_canvas_configure(self, e):
        self.canvas.itemconfigure(self.win_id, width=e.width)
        self._schedule_apply()

    def zoom(self, steps):
        if self.per_row_val == "Auto":
            v = self.size_var.get() + (20 if steps > 0 else -20)
            self.size_var.set(max(SIZE_MIN, min(SIZE_MAX, v)))
        else:
            n = int(self.per_row_val) + (-1 if steps > 0 else 1)
            self.per_row_val = str(max(1, min(12, n)))
            self.per_row_menu.set(self.per_row_val)
            self.app.cfg["per_row"] = self.per_row_val
        self._schedule_apply()

    # ── thumbnails ──
    def _job(self, gen, path, w):
        if gen != self.generation or w < self._bucket(self.thumb_w):
            return
        self.q.put((gen, path, w, make_thumb(path, w)))

    def _poll(self):
        try:
            for _ in range(8):
                gen, path, w, im = self.q.get_nowait()
                if gen != self.generation:
                    continue                 # stale (e.g. made before a mode switch)
                old = self.thumb_cache.get(path)
                if old is None or old.width < im.width:
                    self.thumb_cache[path] = im
                if gen != self.generation:
                    continue
                if self.pending.get(path) == w:
                    del self.pending[path]
                card = self.card_by_cover.get(path)
                if card:
                    self._show(card)
        except queue.Empty:
            pass
        self.after(60, self._poll)

    def _show(self, card):
        tw = self.thumb_w
        im = self.thumb_cache.get(card["cover"])
        if im is None:
            card["photo"] = None
            card["img"].configure(image=self.placeholder)
            return
        if im.width != tw:
            im = im.resize((tw, int(round(tw * THUMB_RATIO))), RESAMPLE_FAST)
        card["photo"] = ImageTk.PhotoImage(im)
        card["img"].configure(image=card["photo"])

    # ── misc ──
    def scroll(self, steps):
        self.canvas.yview_scroll(-units(steps), "units")

    def _popup(self, e, comic):
        self.menu.delete(0, "end")
        self.menu.add_command(label="Open", command=lambda: self.app.open_comic(comic))
        self.menu.add_separator()
        self.menu.add_command(label="Delete comic from disk...",
                              command=lambda: self.delete_comic(comic))
        self.menu.tk_popup(e.x_root, e.y_root)

    def delete_comic(self, comic):
        if not messagebox.askyesno(
                "Delete comic",
                f"PERMANENTLY delete this comic from disk?\n\n{comic['name']}\n{comic['path']}\n\n"
                f"The comic folder/archive will be removed. This cannot be undone.",
                icon="warning", parent=self.app):
            return False
        try:
            delete_path(comic["path"])
        except Exception as ex:
            messagebox.showerror("Delete failed", str(ex), parent=self.app)
            return False
        self.app.forget_recent(comic["path"])
        self.refresh()
        return True


# ───────────────────────────── reader ──────────────────────────────
class Reader(tk.Frame):
    def __init__(self, app):
        super().__init__(app, bg=BG)
        self.app = app
        self.comic = None
        self.all_pages = []
        self.order = []
        self.idx = 0
        self.modified = False

        self.read_mode = app.cfg.get("read_mode", "page")     # "page" | "scroll"

        self.fit_mode = "screen"
        self.zoom = 1.0

        self.base = None
        self.anim = None
        self.n_frames = 1
        self.frame_i = 0
        self.anim_job = None
        self.frame_cache = {}
        self.cache_ok = True
        self.img_size = (1, 1)
        self.disp = (1, 1)
        self.scale = 1.0
        self.photo = None
        self._resize_job = None
        self.shuffle_var = tk.BooleanVar(value=False)
        self.load_executor = ThreadPoolExecutor(max_workers=2)
        self.load_q = queue.Queue()
        self.load_gen = 0

        # ── scroll-mode state ──
        self.size_cache = {}          # path -> (w, h) of the displayed image
        self.s_gen = 0                # bumped on every relayout / mode change (stales old jobs)
        self.s_zoom = 1.0             # width multiplier relative to the canvas width
        self.s_ys = []                # top y of each page
        self.s_dims = []              # drawn (w, h) of each page
        self.s_total = 1
        self.s_sw = 1                 # scroll-region width
        self.s_cw = 0                 # canvas width the layout was built for
        self.s_items = {}             # page index -> (canvas item, PhotoImage)
        self.s_loading = set()
        self.s_q = queue.Queue()
        self.s_executor = ThreadPoolExecutor(max_workers=3)
        self._s_job = None
        self._s_anchor_val = None

        # ── animate (auto-play) state ──
        self.auto_on = False
        self.auto_paused = False
        self.auto_secs = app.cfg.get("auto_secs", AUTO_DEFAULT_SECS)
        self.auto_loop = app.cfg.get("auto_loop", False)
        self._auto_job = None
        self._auto_ready = False      # Pages mode: current page is on screen and timing
        self._auto_elapsed = 0.0      # Pages mode: seconds spent on the current page
        self._auto_last = 0.0         # time of the previous tick
        self._auto_last_y = -9999.0   # Scroll mode: canvas top after our last move
        self._auto_pos = 0.0          # Scroll mode: float scroll position (px)

        # ── toolbar ──
        bar = ctk.CTkFrame(self, fg_color=PANEL, corner_radius=0)
        bar.pack(fill="x")
        left = tk.Frame(bar, bg=PANEL)
        left.pack(side="left", padx=8, pady=6)
        button(left, "< Library", self.app.show_library).pack(side="left", padx=3)
        button(left, "Prev", self.prev_page, width=60).pack(side="left", padx=3)
        button(left, "Next", self.next_page, width=60).pack(side="left", padx=3)
        self.mode_seg = ctk.CTkSegmentedButton(left, values=["Pages", "Scroll"],
                                               command=self.set_read_mode, font=(FONT, 12))
        self.mode_seg.set("Scroll" if self.read_mode == "scroll" else "Pages")
        self.mode_seg.pack(side="left", padx=(10, 3))

        right = tk.Frame(bar, bg=PANEL)
        right.pack(side="right", padx=8, pady=6)
        self.shuffle_sw = ctk.CTkSwitch(right, text="Shuffle", variable=self.shuffle_var,
                                        command=self.on_shuffle, font=(FONT, 12), width=90)
        self.shuffle_sw.pack(side="left", padx=8)
        button(right, "🔀 Shuffle comic", self.shuffle_comic, kind="accent").pack(
            side="left", padx=(0, 8))

        button(right, "-", lambda: self.zoom_by(1 / ZOOM_STEP), width=34).pack(side="left", padx=2)
        self.zoom_lbl = ctk.CTkLabel(right, text="", width=110, text_color=FG, font=(FONT, 11))
        self.zoom_lbl.pack(side="left")
        button(right, "+", lambda: self.zoom_by(ZOOM_STEP), width=34).pack(side="left", padx=2)
        button(right, "Fit screen", lambda: self.set_fit("screen")).pack(side="left", padx=3)
        button(right, "Fit width", lambda: self.set_fit("width")).pack(side="left", padx=3)
        button(right, "100%", self.set_actual, width=54).pack(side="left", padx=3)
        button(right, "Delete page", self.delete_page, kind="danger").pack(side="left", padx=3)
        button(right, "Delete comic", self.delete_comic, kind="danger").pack(side="left", padx=3)
        button(right, "Fullscreen", self.app.toggle_fullscreen).pack(side="left", padx=3)

        # ── status bar (with the Animate controls) ──
        status = ctk.CTkFrame(self, fg_color=PANEL, corner_radius=0, height=38)
        status.pack(side="bottom", fill="x")

        auto = tk.Frame(status, bg=PANEL)
        auto.pack(side="left", padx=(8, 6), pady=4)
        self.auto_btn = button(auto, "▶ Animate", self.auto_toggle, width=104, kind="accent")
        self.auto_btn.configure(height=26)
        self.auto_btn.pack(side="left", padx=2)
        self.auto_pause_btn = button(auto, "Pause", self.auto_pause_toggle, width=70)
        self.auto_pause_btn.configure(height=26, state="disabled")
        self.auto_pause_btn.pack(side="left", padx=2)
        slower = button(auto, "-", lambda: self.auto_adjust(-1), width=28)
        slower.configure(height=26)
        slower.pack(side="left", padx=(8, 2))
        self.auto_lbl = ctk.CTkLabel(auto, text="", width=96, text_color=FG, font=(FONT, 11))
        self.auto_lbl.pack(side="left")
        faster = button(auto, "+", lambda: self.auto_adjust(1), width=28)
        faster.configure(height=26)
        faster.pack(side="left", padx=2)

        self.info_lbl = ctk.CTkLabel(status, text="", text_color=FG, anchor="w", font=(FONT, 11))
        self.info_lbl.pack(side="left", padx=10, pady=2)
        ctk.CTkLabel(status, text_color=MUTED, font=(FONT, 10),
                     text="Arrows: pages  |  M: pages/scroll  |  A: animate  P: pause  [ ]: speed  |  Ctrl+wheel: zoom  |  F11: fullscreen"
                     ).pack(side="right", padx=10)
        self._auto_ui()

        # ── canvas ──
        body = tk.Frame(self, bg=BG)
        body.pack(fill="both", expand=True)
        self.vsb = ctk.CTkScrollbar(body, orientation="vertical")
        self.hsb = ctk.CTkScrollbar(body, orientation="horizontal")
        self.canvas = tk.Canvas(body, bg=CANVAS_BG, highlightthickness=0,
                                xscrollincrement=40, yscrollincrement=NORMAL_Y_INCREMENT,
                                xscrollcommand=self.hsb.set, yscrollcommand=self._on_yscroll)
        self.vsb.configure(command=self.canvas.yview)
        self.hsb.configure(command=self.canvas.xview)
        self.hsb.pack(side="bottom", fill="x")
        self.vsb.pack(side="right", fill="y")
        self.canvas.pack(fill="both", expand=True)

        self.canvas.bind("<Configure>", self._on_resize)
        self.canvas.bind("<ButtonPress-1>", self._drag_start)
        self.canvas.bind("<B1-Motion>", self._drag_move)
        self.canvas.bind("<ButtonRelease-1>", lambda e: self.canvas.configure(cursor=""))
        self.after(30, self._poll_loads)
        self.after(30, self._poll_scroll)

    @property
    def scrolling(self):
        return self.read_mode == "scroll"

    def _on_yscroll(self, a, b):
        self.vsb.set(a, b)
        if self.scrolling:
            self._s_update()

    # ── opening / closing ──
    def open(self, comic, start=None):
        self.auto_stop()
        self.comic = comic
        self.all_pages = comic["pages"]
        self.modified = False
        self.build_order(start if start in self.all_pages else None)
        self._enter()

    def _enter(self):
        """Start showing self.order[self.idx] in whichever reading mode is active."""
        self.mode_seg.set("Scroll" if self.scrolling else "Pages")
        if self.scrolling:
            self._to_scroll_view()
        else:
            self._s_clear()
            self.show_page()

    def close(self):
        self.auto_stop()
        self._stop_anim()
        self.load_gen += 1          # invalidate any page-load still finishing in the background
        self._s_clear()
        self.base = None
        self.anim = None
        self.photo = None
        self.frame_cache.clear()
        self.canvas.delete("all")

    def build_order(self, keep):
        if self.shuffle_var.get():
            rest = [p for p in self.all_pages if p != keep]
            random.shuffle(rest)
            self.order = ([keep] if keep else []) + rest
            self.idx = 0
        else:
            self.order = list(self.all_pages)
            self.idx = self.order.index(keep) if keep in self.order else 0

    def on_shuffle(self):
        cur = self.order[self.idx] if self.order else None
        self.build_order(cur)
        if self.scrolling:
            self._s_begin((self.idx, 0.0))
        self._update_info()

    def shuffle_comic(self):
        """Jump to a random comic from the library (never the one you're reading, if there are others)."""
        lib = self.app.library
        comics = list(lib.comics) or [card["comic"] for card in lib.cards]
        cur = self.comic["path"] if self.comic else None
        others = [c for c in comics if c["path"] != cur]
        pool = others or comics
        if not pool:
            messagebox.showinfo("Shuffle comic", "There are no comics to shuffle.", parent=self.app)
            return
        modified = self.modified              # keep "pages were deleted" flag so the library still refreshes later
        self.app.open_comic(random.choice(pool))
        self.modified = modified

    # ── reading mode switch ──
    def set_read_mode(self, value):
        mode = "scroll" if value == "Scroll" else "page"
        self.mode_seg.set("Scroll" if mode == "scroll" else "Pages")
        if mode == self.read_mode:
            return
        self.read_mode = mode
        self.app.cfg["read_mode"] = mode
        self.app.save_config()
        if self.app.view != "reader" or not self.order:
            return
        self._auto_ready = False                 # Animate re-syncs itself in the new mode
        self._auto_last_y = -9999.0
        if mode == "scroll":
            self._to_scroll_view()
        else:
            self._s_clear()
            self.canvas.delete("all")
            self.show_page()

    def _to_scroll_view(self):
        self._stop_anim()
        self.load_gen += 1                  # drop in-flight single-page loads
        self.base = self.anim = self.photo = None
        self.frame_cache.clear()
        self.canvas.delete("all")
        self._s_begin((self.idx, 0.0))

    # ── loading a page (Pages mode) ──
    # Decoding (and, for big pages, resizing) happens in a worker thread so flipping
    # pages never freezes the window; only the final PhotoImage hand-off runs on the
    # main thread, via _poll_loads below, since Tk images can't be built off-thread.
    def show_page(self):
        self._stop_anim()
        self._auto_ready = False                 # Animate waits until the page is on screen
        if not self.order:
            return
        self.load_gen += 1
        gen = self.load_gen
        path = self.order[self.idx]
        self.app.record_recent(self.comic, path)
        self._update_info(loading=True)
        self.load_executor.submit(self._load_job, gen, path)

    def _load_job(self, gen, path):
        try:
            data = open_page_bytes(path)
            im = Image.open(data)
            n = getattr(im, "n_frames", 1)
            if n > 1:
                result = ("anim", im, n)
            else:
                im.load()
                try:
                    im = ImageOps.exif_transpose(im)
                except Exception:
                    pass
                if im.mode not in ("RGB", "RGBA"):
                    im = im.convert("RGBA")
                result = ("static", im, 1)
            self.load_q.put((gen, path, result, None))
        except Exception as ex:
            self.load_q.put((gen, path, None, ex))

    def _poll_loads(self):
        try:
            while True:
                gen, path, result, err = self.load_q.get_nowait()
                if gen != self.load_gen:
                    continue                      # superseded by a later page turn
                if result is None:
                    self._show_error(path, err)
                    continue
                kind, im, n = result
                if kind == "anim":
                    self.anim, self.base, self.n_frames = im, None, n
                else:
                    self.base, self.anim, self.n_frames = im, None, 1
                self.img_size = im.size
                self.frame_i = 0
                self.frame_cache.clear()
                self.render()
                self._reset_view()
                self._update_info()
                self._auto_page_ready()
        except queue.Empty:
            pass
        self.after(30, self._poll_loads)

    def _show_error(self, path, ex):
        self.base = self.anim = None
        self.canvas.delete("all")
        self.canvas.configure(scrollregion=(0, 0, 1, 1))
        self.canvas.create_text(
            max(self.canvas.winfo_width() // 2, 100), max(self.canvas.winfo_height() // 2, 100),
            fill="#e67e7e", justify="center", font=(FONT, 12),
            text=f"Cannot open\n{page_name(path)}\n{ex}")
        self._update_info()
        self._auto_page_ready()

    # ── scale / render (Pages mode) ──
    def effective_scale(self):
        iw, ih = self.img_size
        cw = max(self.canvas.winfo_width(), 50)
        ch = max(self.canvas.winfo_height(), 50)
        if self.fit_mode == "screen":
            s = min(cw / iw, ch / ih)
        elif self.fit_mode == "width":
            s = cw / iw
        else:
            s = self.zoom
        return max(MIN_ZOOM, min(MAX_ZOOM, s))

    def render(self, keep_view=False):
        if self.base is None and self.anim is None:
            return
        iw, ih = self.img_size
        s = self.effective_scale()
        w, h = max(1, int(iw * s)), max(1, int(ih * s))
        if w * h > MAX_PIXELS:
            f = math.sqrt(MAX_PIXELS / (w * h))
            w, h = max(1, int(w * f)), max(1, int(h * f))
        self.scale = w / iw

        center = None
        if keep_view:
            xf, yf = self.canvas.xview(), self.canvas.yview()
            center = ((xf[0] + xf[1]) / 2, (yf[0] + yf[1]) / 2)

        self.disp = (w, h)
        self.frame_cache.clear()
        self.cache_ok = (w * h * 4 * self.n_frames) < FRAME_CACHE_BYTES
        photo, _ = self._get_frame(self.frame_i)
        self._place(photo)

        if center:
            self.update_idletasks()
            xf, yf = self.canvas.xview(), self.canvas.yview()
            self.canvas.xview_moveto(center[0] - (xf[1] - xf[0]) / 2)
            self.canvas.yview_moveto(center[1] - (yf[1] - yf[0]) / 2)

        self._update_zoom_label()
        if self.anim is not None and self.anim_job is None:
            _, dur = self._get_frame(self.frame_i)
            self.anim_job = self.after(dur, self._tick)

    def _get_frame(self, i):
        hit = self.frame_cache.get(i)
        if hit:
            return hit
        w, h = self.disp
        if self.anim is not None:
            self.anim.seek(i)
            dur = self.anim.info.get("duration", 100) or 100
            fr = self.anim.convert("RGBA").resize((w, h), RESAMPLE_FAST)
        else:
            dur = 0
            fr = self.base if self.base.size == (w, h) else self.base.resize((w, h), RESAMPLE)
        res = (ImageTk.PhotoImage(fr), max(20, int(dur)))
        if self.cache_ok:
            self.frame_cache[i] = res
        return res

    def _place(self, photo):
        self.photo = photo
        w, h = self.disp
        cw, ch = self.canvas.winfo_width(), self.canvas.winfo_height()
        sw, sh = max(w, cw), max(h, ch)
        self.canvas.configure(scrollregion=(0, 0, sw, sh))
        items = self.canvas.find_withtag("img")
        if items:
            self.canvas.itemconfigure(items[0], image=photo)
            self.canvas.coords(items[0], sw / 2, sh / 2)
        else:
            self.canvas.delete("all")
            self.canvas.create_image(sw / 2, sh / 2, image=photo, anchor="center", tags="img")

    def _tick(self):
        self.anim_job = None
        if self.anim is None:
            return
        self.frame_i = (self.frame_i + 1) % self.n_frames
        try:
            photo, dur = self._get_frame(self.frame_i)
        except Exception:
            return
        self.photo = photo
        items = self.canvas.find_withtag("img")
        if items:
            self.canvas.itemconfigure(items[0], image=photo)
        self.anim_job = self.after(dur, self._tick)

    def _stop_anim(self):
        if self.anim_job:
            self.after_cancel(self.anim_job)
            self.anim_job = None

    def _reset_view(self):
        self.update_idletasks()
        self.canvas.yview_moveto(0)
        f, l = self.canvas.xview()
        self.canvas.xview_moveto((1 - (l - f)) / 2)

    def _on_resize(self, _e):
        if self._resize_job:
            self.after_cancel(self._resize_job)
        self._resize_job = self.after(80, self._after_resize)

    def _after_resize(self):
        self._resize_job = None
        if self.scrolling:
            if self.order and self.app.view == "reader":
                if self.canvas.winfo_width() != self.s_cw:
                    self._s_relayout_soon()
                else:
                    self._s_update()
            return
        if self.base is None and self.anim is None:
            return
        if self.fit_mode:
            self.render()
        elif self.photo:
            self._place(self.photo)

    # ═════════════════════ Scroll mode (continuous strip) ═════════════════════
    def _s_clear(self):
        """Drop every scroll-mode canvas item and invalidate pending jobs."""
        self.s_gen += 1
        if self._s_job:
            self.after_cancel(self._s_job)
            self._s_job = None
        self.s_items.clear()
        self.s_loading.clear()
        self.s_ys, self.s_dims = [], []

    def _s_anchor(self):
        """(page index, fraction into that page) at the top of the viewport."""
        if not self.s_ys:
            return (self.idx, 0.0)
        top = self.canvas.canvasy(0)
        i = max(0, min(len(self.s_ys) - 1, bisect.bisect_right(self.s_ys, top) - 1))
        h = max(1, self.s_dims[i][1])
        return (i, max(0.0, min(1.0, (top - self.s_ys[i]) / h)))

    def _s_relayout_soon(self):
        """Debounced relayout (zoom / resize) that keeps the reading position."""
        if self._s_job is None:
            self._s_anchor_val = self._s_anchor()
        else:
            self.after_cancel(self._s_job)
        self._s_job = self.after(80, self._s_fire)

    def _s_fire(self):
        self._s_job = None
        self._s_begin(self._s_anchor_val)

    def _s_begin(self, anchor):
        """Make sure every page's size is known, then lay the strip out."""
        self._stop_anim()
        self.s_gen += 1
        gen = self.s_gen
        self.s_items.clear()
        self.s_loading.clear()
        self.canvas.delete("all")
        missing = [p for p in self.order if p not in self.size_cache]
        if missing:
            self._update_info(loading=True)
            self.s_ys, self.s_dims = [], []
            self.s_executor.submit(self._s_sizes_job, gen, missing, anchor)
        else:
            self._s_layout(anchor)

    def _s_sizes_job(self, gen, paths, anchor):
        sizes = {}
        for p in paths:
            if gen != self.s_gen:
                return
            sizes[p] = image_size(p)
        self.s_q.put(("sizes", gen, sizes, anchor))

    def _s_layout(self, anchor):
        if not self.order:
            return
        self.s_gen += 1
        self.s_items.clear()
        self.s_loading.clear()
        self.canvas.delete("all")
        cw = max(self.canvas.winfo_width(), 50)
        self.s_cw = cw
        target_w = max(50, int(cw * self.s_zoom))
        ys, dims, y = [], [], 0
        for p in self.order:
            iw, ih = self.size_cache.get(p, (800, 1200))
            w, h = target_w, max(1, int(round(ih * target_w / iw)))
            if w * h > MAX_PIXELS:                       # absurdly tall page: shrink it
                f = math.sqrt(MAX_PIXELS / (w * h))
                w, h = max(1, int(w * f)), max(1, int(h * f))
            ys.append(y)
            dims.append((w, h))
            y += h + SCROLL_GAP
        self.s_ys, self.s_dims = ys, dims
        self.s_total = max(1, y - SCROLL_GAP)
        self.s_sw = max(target_w, cw)
        self.canvas.configure(scrollregion=(0, 0, self.s_sw, self.s_total))
        self.update_idletasks()

        i, frac = anchor if anchor else (self.idx, 0.0)
        i = max(0, min(len(ys) - 1, i))
        self.idx = i
        self.canvas.yview_moveto((ys[i] + frac * dims[i][1]) / self.s_total)
        f, l = self.canvas.xview()
        self.canvas.xview_moveto((1 - (l - f)) / 2)
        self._update_zoom_label()
        self._update_info()
        self.app.record_recent(self.comic, self.order[self.idx])
        self._s_update()

    def _s_update(self):
        """Load pages near the viewport, unload far ones, and track the current page."""
        if not self.s_ys or not self.scrolling:
            return
        ch = max(self.canvas.winfo_height(), 50)
        top = self.canvas.canvasy(0)
        bot = top + ch
        n = len(self.s_ys)
        i0 = max(0, bisect.bisect_right(self.s_ys, top - ch) - 1)
        i1 = min(n - 1, bisect.bisect_right(self.s_ys, bot + ch) - 1)
        for i in range(i0, i1 + 1):
            if i not in self.s_items and i not in self.s_loading:
                self.s_loading.add(i)
                w, h = self.s_dims[i]
                self.s_executor.submit(self._s_page_job, self.s_gen, i, self.order[i], w, h)
        # free pages that are far away
        far = 3 * ch
        for i in list(self.s_items):
            if self.s_ys[i] + self.s_dims[i][1] < top - far or self.s_ys[i] > bot + far:
                item, _ph = self.s_items.pop(i)
                self.canvas.delete(item)
        # current page = the one a third of the way down the viewport
        mid = top + ch / 3
        cur = max(0, min(n - 1, bisect.bisect_right(self.s_ys, mid) - 1))
        if cur != self.idx:
            self.idx = cur
            self.app.record_recent(self.comic, self.order[cur])
            self._update_info()

    def _s_page_job(self, gen, i, path, w, h):
        if gen != self.s_gen:
            return
        try:
            data = open_page_bytes(path)
            im = Image.open(data)
            try:
                im.draft("RGB", (w, h))
            except Exception:
                pass
            im.load()
            try:
                im = ImageOps.exif_transpose(im)
            except Exception:
                pass
            if im.mode not in ("RGB", "RGBA"):
                im = im.convert("RGBA")
            if im.size != (w, h):
                try:
                    im = im.resize((w, h), RESAMPLE, reducing_gap=3.0)
                except TypeError:
                    im = im.resize((w, h), RESAMPLE)
            self.s_q.put(("page", gen, i, im))
        except Exception as ex:
            self.s_q.put(("fail", gen, i, ex))

    def _poll_scroll(self):
        try:
            for _ in range(6):
                kind, gen, a, b = self.s_q.get_nowait()
                if gen != self.s_gen or not self.scrolling:
                    continue
                if kind == "sizes":
                    self.size_cache.update(a)
                    self._s_layout(b)
                    continue
                i = a
                if i not in self.s_loading or i >= len(self.s_ys):
                    continue
                self.s_loading.discard(i)
                x, y = self.s_sw / 2, self.s_ys[i]
                if kind == "page":
                    ph = ImageTk.PhotoImage(b)
                    item = self.canvas.create_image(x, y, image=ph, anchor="n", tags="pg")
                    self.s_items[i] = (item, ph)
                else:
                    w, h = self.s_dims[i]
                    item = self.canvas.create_text(
                        x, y + min(h, 200) / 2, fill="#e67e7e", justify="center", font=(FONT, 12),
                        text=f"Cannot open\n{page_name(self.order[i])}\n{b}")
                    self.s_items[i] = (item, None)
        except queue.Empty:
            pass
        self.after(20, self._poll_scroll)

    def _s_goto(self, i):
        if not self.s_ys:
            return
        i = max(0, min(len(self.s_ys) - 1, i))
        self.canvas.yview_moveto(self.s_ys[i] / self.s_total)

    # ═════════════════════ Animate (hands-free reading) ═════════════════════
    # One timer (_auto_tick, ~60 fps) drives both reading modes.
    #   Pages  - each page gets `auto_secs`; a page taller than the window glides from its
    #            top to its bottom over that time, then the next page is shown.
    #   Scroll - the strip moves at (current page height / auto_secs) pixels per second.
    # While Animate runs the canvas uses a 1px vertical scroll step, because with the
    # normal 40px step Tk snaps every scroll position to a multiple of 40 and the motion
    # would look choppy.
    def auto_toggle(self):
        if self.auto_on:
            self.auto_stop()
            return
        if self.app.view != "reader" or not self.order:
            return
        v = ask_auto(self.app, self.auto_secs, self.auto_loop)
        if v is None:
            return
        self.auto_secs, self.auto_loop = clamp_secs(v[0]), v[1]
        self.app.cfg["auto_secs"] = self.auto_secs
        self.app.cfg["auto_loop"] = self.auto_loop
        self.app.save_config()
        self.auto_start()

    def auto_start(self):
        if self._auto_job:
            self.after_cancel(self._auto_job)
        self.auto_on = True
        self.auto_paused = False
        self.canvas.configure(yscrollincrement=1)
        self._auto_elapsed = 0.0
        self._auto_ready = (not self.scrolling) and (self.base is not None or self.anim is not None)
        self._auto_last = time.monotonic()
        self._auto_last_y = -9999.0
        self._auto_pos = 0.0
        self._auto_ui()
        self._auto_job = self.after(AUTO_TICK_MS, self._auto_tick)

    def auto_stop(self, finished=False):
        if self._auto_job:
            self.after_cancel(self._auto_job)
            self._auto_job = None
        was_on = self.auto_on
        self.auto_on = False
        self.auto_paused = False
        self._auto_ready = False
        if was_on:
            self.canvas.configure(yscrollincrement=NORMAL_Y_INCREMENT)
        self._auto_ui()
        if finished:
            self.auto_lbl.configure(text="finished")

    def auto_pause_toggle(self):
        if not self.auto_on:
            return
        self.auto_paused = not self.auto_paused
        self._auto_ui()

    def auto_adjust(self, direction):
        """direction +1 = faster (fewer seconds per page), -1 = slower."""
        step = 0.5 if self.auto_secs <= 5 else 1.0
        self.auto_secs = round(clamp_secs(self.auto_secs - direction * step), 1)
        self.app.cfg["auto_secs"] = self.auto_secs
        self.app.save_config()
        self._auto_ui()

    def _auto_ui(self):
        on = self.auto_on
        if on:
            self.auto_btn.configure(text="■ Stop", fg_color=DANGER, hover_color=DANGER_H)
        else:
            self.auto_btn.configure(text="▶ Animate", fg_color=ACCENT, hover_color="#3d74dc")
        self.auto_pause_btn.configure(state="normal" if on else "disabled",
                                      text="Resume" if self.auto_paused else "Pause")
        self.auto_lbl.configure(
            text=f"{self.auto_secs:g}s/page" + ("  ⏸" if self.auto_paused else ""))

    def _auto_page_ready(self):
        """Pages mode: the new page is on screen, so start timing it."""
        self._auto_elapsed = 0.0
        self._auto_ready = True

    def _auto_tick(self):
        self._auto_job = None
        if not self.auto_on:
            return
        if self.app.view != "reader" or not self.order:
            self.auto_stop()
            return
        now = time.monotonic()
        dt = min(now - self._auto_last, 0.25)       # never take a huge step after a stall
        self._auto_last = now
        if not self.auto_paused:
            try:
                if self.scrolling:
                    self._auto_step_scroll(dt)
                else:
                    self._auto_step_page(dt)
            except tk.TclError:
                self.auto_stop()
                return
        if self.auto_on:
            self._auto_job = self.after(AUTO_TICK_MS, self._auto_tick)

    def _auto_step_page(self, dt):
        if not self._auto_ready:
            return
        self._auto_elapsed += dt
        t = max(AUTO_MIN_SECS, self.auto_secs)
        frac = min(1.0, self._auto_elapsed / t)
        y0, y1 = self.canvas.yview()
        span = y1 - y0
        if span < 0.999:                       # page is taller than the window: glide down
            self.canvas.yview_moveto(frac * (1.0 - span))
        if self._auto_elapsed >= t:
            self._auto_next_page()

    def _auto_next_page(self):
        self._auto_ready = False
        if self.idx < len(self.order) - 1:
            self.idx += 1
            self.show_page()
        elif self.auto_loop:
            self.idx = 0
            self.show_page()
        else:
            self.auto_stop(finished=True)

    def _auto_step_scroll(self, dt):
        if not self.s_ys or self.idx >= len(self.s_dims):
            return
        ch = max(self.canvas.winfo_height(), 50)
        top = self.canvas.canvasy(0)
        if abs(top - self._auto_last_y) > 2.5:   # you scrolled / zoomed / jumped: carry on from there
            self._auto_pos = top
        # don't outrun the loader: wait until the page entering the bottom edge is drawn
        ib = max(0, min(len(self.s_ys) - 1, bisect.bisect_right(self.s_ys, top + ch) - 1))
        if ib not in self.s_items:
            self._auto_last_y = top
            return
        page_h = self.s_dims[self.idx][1] + SCROLL_GAP
        pos = self._auto_pos + page_h / max(AUTO_MIN_SECS, self.auto_secs) * dt
        maxpos = self.s_total - ch
        if pos >= maxpos:
            if self.auto_loop and maxpos > 0:
                pos = 0.0
            else:
                self.canvas.yview_moveto(max(0.0, maxpos) / self.s_total)
                self.auto_stop(finished=True)
                return
        self._auto_pos = pos
        self.canvas.yview_moveto(pos / self.s_total)
        self._auto_last_y = self.canvas.canvasy(0)

    # ── zoom / fit ──
    def zoom_by(self, factor):
        if self.scrolling:
            if not self.s_ys:
                return
            self.s_zoom = max(SCROLL_MIN_ZOOM, min(SCROLL_MAX_ZOOM, self.s_zoom * factor))
            self._s_relayout_soon()
            return
        if self.base is None and self.anim is None:
            return
        self.fit_mode = None
        self.zoom = max(MIN_ZOOM, min(MAX_ZOOM, self.scale * factor))
        self.render(keep_view=True)

    def set_fit(self, mode):
        if self.scrolling:
            self.s_zoom = 1.0                    # strip is always fit-to-width at 100 %
            self._s_relayout_soon()
            return
        self.fit_mode = mode
        self.render()
        self._reset_view()

    def set_actual(self):
        if self.scrolling:
            if self.order:
                natural = self.size_cache.get(self.order[self.idx], (800, 1200))[0]
                cw = max(self.canvas.winfo_width(), 50)
                self.s_zoom = max(SCROLL_MIN_ZOOM, min(SCROLL_MAX_ZOOM, natural / cw))
                self._s_relayout_soon()
            return
        self.fit_mode = None
        self.zoom = 1.0
        self.render(keep_view=True)

    def _update_zoom_label(self):
        if self.scrolling:
            self.zoom_lbl.configure(text=f"Scroll  {self.s_zoom * 100:.0f}% width")
            return
        tag = {"screen": "Fit screen ", "width": "Fit width "}.get(self.fit_mode, "")
        self.zoom_lbl.configure(text=f"{tag}{self.scale * 100:.0f}%")

    # ── navigation ──
    def next_page(self):
        if self.idx < len(self.order) - 1:
            if self.scrolling:
                self._s_goto(self.idx + 1)
                return
            self.idx += 1
            self.show_page()

    def prev_page(self):
        if self.idx > 0:
            if self.scrolling:
                self._s_goto(self.idx - 1)
                return
            self.idx -= 1
            self.show_page()

    def first_page(self):
        if self.order:
            if self.scrolling:
                self._s_goto(0)
                return
            self.idx = 0
            self.show_page()

    def last_page(self):
        if self.order:
            if self.scrolling:
                self._s_goto(len(self.order) - 1)
                return
            self.idx = len(self.order) - 1
            self.show_page()

    def space(self, back=False):
        y0, y1 = self.canvas.yview()
        if self.scrolling:
            self.canvas.yview_scroll(-1 if back else 1, "pages")
            return
        if back:
            if y0 <= 0.001:
                if self.idx > 0:
                    self.prev_page()
                    self.canvas.yview_moveto(1.0)
            else:
                self.canvas.yview_scroll(-1, "pages")
        else:
            if y1 >= 0.999:
                self.next_page()
            else:
                self.canvas.yview_scroll(1, "pages")

    def scroll_units(self, dx, dy):
        if dx:
            self.canvas.xview_scroll(dx, "units")
        if dy:
            # during Animate the vertical step is 1px, so scale to the usual feel
            self.canvas.yview_scroll(dy * (NORMAL_Y_INCREMENT if self.auto_on else 1), "units")

    def _drag_start(self, e):
        self.canvas.scan_mark(e.x, e.y)
        self.canvas.configure(cursor="fleur")

    def _drag_move(self, e):
        self.canvas.scan_dragto(e.x, e.y, gain=1)

    # ── delete ──
    def delete_page(self):
        if not self.order:
            return
        path = self.order[self.idx]
        if not messagebox.askyesno(
                "Delete page",
                f"PERMANENTLY delete this page from disk?\n\n{page_name(path)}",
                icon="warning", parent=self.app):
            return
        try:
            if split_cbz_page(path):
                delete_cbz_page(path)
            else:
                delete_path(path)
        except Exception as ex:
            messagebox.showerror("Delete failed", str(ex), parent=self.app)
            return
        self.order.pop(self.idx)
        if path in self.all_pages:
            self.all_pages.remove(path)
        self.size_cache.pop(path, None)
        self.modified = True
        if not self.order:
            messagebox.showinfo("Comic empty", "No pages left in this comic.", parent=self.app)
            self.app.forget_recent(self.comic["path"])
            self.app.show_library()
            return
        self.idx = min(self.idx, len(self.order) - 1)
        if self.scrolling:
            self._s_begin((self.idx, 0.0))
        else:
            self.show_page()

    def delete_comic(self):
        if self.comic and self.app.library.delete_comic(self.comic):
            self.app.show_library()

    def _update_info(self, loading=False):
        if not self.order:
            self.info_lbl.configure(text="")
            return
        name = page_name(self.order[self.idx])
        tail = "  loading..." if loading else ("  [shuffled]" if self.shuffle_var.get() else "")
        self.info_lbl.configure(
            text=f"{self.comic['name']}   -   page {self.idx + 1} / {len(self.order)}   -   {name}{tail}")


# ─────────────────────────────── app ───────────────────────────────
class App(ctk.CTk):
    def __init__(self, extra_dir=None):
        super().__init__()
        self.title("Comic Reader")
        self.geometry("2000x1600")
        self.minsize(760, 440)
        self.configure(fg_color=BG)

        self.cfg = load_config()
        if extra_dir:
            extra_dir = os.path.abspath(os.path.expanduser(extra_dir))
            if extra_dir not in self.cfg["dirs"]:
                self.cfg["dirs"].append(extra_dir)
        self.is_full = False
        self.zone = "casual"            # "casual" | "private"  (always starts casual)
        self.lock_until = 0

        self._build_menu()
        self.view = None
        self.reader = Reader(self)
        self.library = Library(self)
        self.show_library()

        self.bind("<Key>", self.on_key)
        self.bind_all("<MouseWheel>", self.on_wheel)
        self.bind_all("<Button-4>", self.on_wheel)
        self.bind_all("<Button-5>", self.on_wheel)
        self.protocol("WM_DELETE_WINDOW", self.quit_app)

    # ── menu bar ──
    def _build_menu(self):
        kw = dict(tearoff=0, bg=PANEL, fg=FG, activebackground=ACCENT,
                  activeforeground="#ffffff", bd=0, relief="flat")
        self.menubar = tk.Menu(self, **kw)
        self.empty_menu = tk.Menu(self, **kw)

        file_m = tk.Menu(self.menubar, **kw)
        file_m.add_command(label="Add Folder...", accelerator="Ctrl+O", command=self.add_directory)
        file_m.add_command(label="Manage Folders...", command=self.manage_folders)
        self.recent_m = tk.Menu(file_m, postcommand=self._fill_recent, **kw)
        file_m.add_cascade(label="Open Recent", menu=self.recent_m)
        file_m.add_separator()
        file_m.add_command(label="Refresh", accelerator="F5", command=self.refresh_library)
        file_m.add_separator()
        file_m.add_command(label="Quit", accelerator="Ctrl+Q", command=self.quit_app)
        self.menubar.add_cascade(label="File", menu=file_m)

        view_m = tk.Menu(self.menubar, **kw)
        view_m.add_command(label="Library", accelerator="Backspace",
                           command=lambda: self.show_library("Library"))
        view_m.add_command(label="Recent", command=lambda: self.show_library("Recent"))
        view_m.add_command(label="Search", accelerator="Ctrl+F", command=self.focus_search)
        view_m.add_separator()
        view_m.add_command(label="Reading mode: Pages", command=lambda: self.set_read_mode("Pages"))
        view_m.add_command(label="Reading mode: Scroll", command=lambda: self.set_read_mode("Scroll"))
        view_m.add_command(label="Switch Pages / Scroll", accelerator="M",
                           command=self.toggle_read_mode)
        view_m.add_command(label="Animate / Stop", accelerator="A", command=self.toggle_auto)
        view_m.add_separator()
        view_m.add_command(label="Fullscreen", accelerator="F11", command=self.toggle_fullscreen)
        view_m.add_command(label="Toggle Shuffle", accelerator="S", command=self.toggle_shuffle)
        self.menubar.add_cascade(label="View", menu=view_m)

        mode_m = tk.Menu(self.menubar, **kw)
        mode_m.add_command(label="Casual", command=lambda: self.set_zone("casual"))
        mode_m.add_command(label="Private (PIN)...", command=lambda: self.set_zone("private"))
        mode_m.add_separator()
        mode_m.add_command(label="Lock now", accelerator="Ctrl+L",
                           command=lambda: self.set_zone("casual"))
        mode_m.add_command(label="Change PIN...", command=self.change_pin)
        self.menubar.add_cascade(label="Mode", menu=mode_m)
        self.configure(menu=self.menubar)

    def _fill_recent(self):
        m = self.recent_m
        m.delete(0, "end")
        shown = 0
        for ent in self.active_recent()[:15]:
            if not os.path.exists(ent["path"]):
                continue
            label = f"{ent.get('name') or os.path.basename(ent['path'])}"
            m.add_command(label=label, command=lambda e=ent: self.open_recent(e))
            shown += 1
        if not shown:
            m.add_command(label="(empty)", state="disabled")
        else:
            m.add_separator()
            m.add_command(label="Show all recent", command=lambda: self.show_library("Recent"))
            m.add_command(label="Clear recent", command=self.clear_recent)

    # ── modes (casual / private) ──
    def active_dirs(self):
        return self.cfg["dirs"] if self.zone == "casual" else self.cfg["private_dirs"]

    def active_recent(self):
        return self.cfg["recent"] if self.zone == "casual" else self.cfg["private_recent"]

    def on_mode_click(self, value):
        self.set_zone("private" if value == "Private" else "casual")

    def set_zone(self, target):
        if target == self.zone:
            self.library.apply_zone()
            return
        if target == "private" and not self.unlock():
            self.library.apply_zone()            # snap the switch back to Casual
            return
        if target == "casual":                   # leaving private = lock (history stays saved)
            for w in self.winfo_children():      # close folder/PIN windows
                if isinstance(w, ctk.CTkToplevel):
                    w.destroy()
        self.zone = target
        lib = self.library
        lib.thumb_cache.clear()
        lib.comics, lib.by_path, lib.loaded = [], {}, False
        lib.mode = "Library"
        lib.tabs.set("Library")
        lib.reset_search()                       # a private search must not leak into casual
        lib.apply_zone()
        self.show_library()

    def unlock(self):
        left = self.lock_until - time.time()
        if left > 0:
            messagebox.showwarning("Locked", f"Too many wrong PINs. Try again in {int(left) + 1}s.",
                                   parent=self)
            return False
        rec = self.cfg.get("pin")
        if not rec:
            pin = ask_pin(self, "Set PIN", "Create a PIN for private mode", confirm=True)
            if not pin:
                return False
            self.cfg["pin"] = hash_pin(pin)
            self.save_config()
            return True
        prompt = "Enter PIN"
        for _ in range(3):
            pin = ask_pin(self, "Private mode", prompt)
            if pin is None:
                return False
            if check_pin(pin, rec):
                return True
            prompt = "Wrong PIN - try again"
        self.lock_until = time.time() + 30
        return False

    def change_pin(self):
        rec = self.cfg.get("pin")
        if rec:
            old = ask_pin(self, "Change PIN", "Current PIN")
            if old is None:
                return
            if not check_pin(old, rec):
                messagebox.showerror("Change PIN", "Wrong PIN.", parent=self)
                return
        new = ask_pin(self, "Change PIN", "New PIN", confirm=True)
        if new:
            self.cfg["pin"] = hash_pin(new)
            self.save_config()
            messagebox.showinfo("Change PIN", "PIN updated.", parent=self)

    # ── config / recent ──
    def save_config(self):
        save_config(self.cfg)

    def record_recent(self, comic, page_path):
        rec = self.active_recent()
        rec[:] = [r for r in rec if r["path"] != comic["path"]]
        rec.insert(0, {"path": comic["path"], "name": comic["name"],
                       "page": recent_page_value(page_path), "time": int(time.time())})
        del rec[MAX_RECENT:]

    def forget_recent(self, path):
        for rec in (self.cfg["recent"], self.cfg["private_recent"]):
            rec[:] = [r for r in rec if r["path"] != path]

    def clear_recent(self):
        self.active_recent().clear()
        self.save_config()
        if self.view == "library" and self.library.mode == "Recent":
            self.library.rebuild()

    def open_recent(self, ent):
        comic = self.library.by_path.get(ent["path"]) or comic_from_path(ent["path"])
        if not comic:
            messagebox.showerror("Missing", f"Cannot open:\n{ent['path']}", parent=self)
            return
        self.open_comic(comic, page_ref_from_recent(comic, ent.get("page", "")))

    # ── folders ──
    def add_directory(self):
        dirs = self.active_dirs()
        initial = dirs[-1] if dirs else os.path.expanduser("~")
        d = filedialog.askdirectory(parent=self, title="Add a comics folder", initialdir=initial)
        if not d:
            return
        d = os.path.abspath(d)
        if d not in dirs:
            dirs.append(d)
            self.save_config()
        self.refresh_library()

    def manage_folders(self):
        win = ctk.CTkToplevel(self)
        win.title("Library folders")
        win.geometry("640x380")
        win.configure(fg_color=BG)
        win.transient(self)
        win.after(150, lambda: (win.lift(), win.focus_force()))
        changed = {"v": False}

        ctk.CTkLabel(win, text="Library folders", font=(FONT, 16, "bold")).pack(
            anchor="w", padx=16, pady=(14, 6))
        lst = ctk.CTkScrollableFrame(win, fg_color=PANEL)
        lst.pack(fill="both", expand=True, padx=16, pady=6)

        def redraw():
            for w in lst.winfo_children():
                w.destroy()
            if not self.active_dirs():
                ctk.CTkLabel(lst, text="No folders added.", text_color=MUTED).pack(pady=20)
            for d in list(self.active_dirs()):
                row = ctk.CTkFrame(lst, fg_color=CARD)
                row.pack(fill="x", pady=3, padx=2)
                ok = os.path.isdir(d)
                ctk.CTkLabel(row, text=d + ("" if ok else "   (missing)"), anchor="w",
                             text_color=FG if ok else "#e67e7e").pack(
                    side="left", fill="x", expand=True, padx=10, pady=6)
                button(row, "Remove", lambda p=d: remove(p), width=70, kind="danger").pack(
                    side="right", padx=6, pady=4)

        def remove(p):
            if p in self.active_dirs():
                self.active_dirs().remove(p)
                self.save_config()
                changed["v"] = True
                redraw()

        def add():
            d = filedialog.askdirectory(parent=win, title="Add a comics folder")
            if d:
                d = os.path.abspath(d)
                if d not in self.active_dirs():
                    self.active_dirs().append(d)
                    self.save_config()
                    changed["v"] = True
                    redraw()

        def close():
            win.destroy()
            if changed["v"]:
                self.refresh_library()

        bottom = tk.Frame(win, bg=BG)
        bottom.pack(fill="x", padx=16, pady=(4, 14))
        button(bottom, "+ Add folder", add, kind="accent").pack(side="left")
        button(bottom, "Done", close).pack(side="right")
        win.protocol("WM_DELETE_WINDOW", close)
        redraw()

    def refresh_library(self):
        if self.view == "library":
            self.library.refresh()
        else:
            self.library.loaded = False

    # ── views ──
    def show_library(self, mode=None):
        self.reader.close()
        self.reader.pack_forget()
        self.library.pack(fill="both", expand=True)
        self.view = "library"
        self.title("Comic Reader")
        self.save_config()
        if mode and mode != self.library.mode:
            self.library.mode = mode
            self.library.tabs.set(mode)
        if not self.library.loaded or self.reader.modified:
            self.library.refresh()      # full disk rescan: only on startup / after a delete
        else:
            self.library.show_current()  # just reuse the existing grid, no reload

    def open_comic(self, comic, start=None):
        self.focus_set()                 # keep keystrokes out of the (now hidden) search box
        self.library.pack_forget()
        self.reader.pack(fill="both", expand=True)
        self.view = "reader"
        self.title(f"{comic['name']} - Comic Reader" if self.zone == "casual" else "Comic Reader")
        self.update_idletasks()
        self.reader.open(comic, start)

    def focus_search(self):
        if self.view != "library":
            self.show_library()
        self.library.search_entry.focus_set()

    def toggle_fullscreen(self):
        self.is_full = not self.is_full
        self.attributes("-fullscreen", self.is_full)
        self.configure(menu=self.empty_menu if self.is_full else self.menubar)
        self.after(120, self.reader._after_resize)

    def toggle_shuffle(self):
        if self.view == "reader":
            self.reader.shuffle_var.set(not self.reader.shuffle_var.get())
            self.reader.on_shuffle()

    def set_read_mode(self, value):
        self.reader.set_read_mode(value)

    def toggle_read_mode(self):
        self.reader.set_read_mode("Pages" if self.reader.scrolling else "Scroll")

    def toggle_auto(self):
        if self.view == "reader":
            self.reader.auto_toggle()

    def quit_app(self):
        self.save_config()
        self.destroy()

    # ── input ──
    def on_key(self, e):
        if e.widget.winfo_toplevel() is not self:
            return
        k = e.keysym
        ctrl = bool(e.state & 0x4)
        if k == "F11":
            self.toggle_fullscreen()
            return
        if k == "Escape" and self.is_full:
            self.toggle_fullscreen()
            return
        if ctrl and k.lower() == "o":
            self.add_directory()
            return
        if ctrl and k.lower() == "q":
            self.quit_app()
            return
        if ctrl and k.lower() == "l":            # panic key: lock private mode instantly
            self.set_zone("casual")
            return
        if ctrl and k.lower() == "f" and self.view == "library":
            self.focus_search()
            return
        if k == "F5":
            self.refresh_library()
            return
        if self.view != "reader":
            return
        r = self.reader
        shift = bool(e.state & 0x1)
        actions = {
            "Left": r.prev_page, "Prior": r.prev_page,
            "Right": r.next_page, "Next": r.next_page,
            "Home": r.first_page, "End": r.last_page,
            "space": lambda: r.space(back=shift),
            "Up": lambda: r.scroll_units(0, -3), "Down": lambda: r.scroll_units(0, 3),
            "plus": lambda: r.zoom_by(ZOOM_STEP), "equal": lambda: r.zoom_by(ZOOM_STEP),
            "KP_Add": lambda: r.zoom_by(ZOOM_STEP),
            "minus": lambda: r.zoom_by(1 / ZOOM_STEP), "KP_Subtract": lambda: r.zoom_by(1 / ZOOM_STEP),
            "0": lambda: r.set_fit("screen"), "f": lambda: r.set_fit("screen"),
            "w": lambda: r.set_fit("width"), "1": r.set_actual,
            "s": self.toggle_shuffle,
            "m": self.toggle_read_mode,
            "a": r.auto_toggle,
            "p": r.auto_pause_toggle,
            "bracketleft": lambda: r.auto_adjust(-1),      # slower
            "bracketright": lambda: r.auto_adjust(1),      # faster
            "Delete": r.delete_comic if ctrl else r.delete_page,
            "BackSpace": self.show_library, "Escape": self.show_library,
        }
        fn = actions.get(k)
        if fn:
            fn()

    def on_wheel(self, e):
        try:
            if e.widget.winfo_toplevel() is not self:
                return
        except (KeyError, AttributeError):
            return
        steps = wheel_steps(e)
        if not steps:
            return
        if self.view == "library":
            if e.state & 0x4:
                self.library.zoom(steps)
            else:
                self.library.scroll(steps)
            return
        r = self.reader
        n = units(steps)
        if e.state & 0x4:
            r.zoom_by(ZOOM_STEP if steps > 0 else 1 / ZOOM_STEP)
        elif e.state & 0x1:
            r.scroll_units(-n, 0)
        else:
            r.scroll_units(0, -n)


def main():
    App(sys.argv[1] if len(sys.argv) > 1 else None).mainloop()


if __name__ == "__main__":
    main()

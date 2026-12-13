# Comic Reader
**Built with CustomTkinter + Pillow**
<img width="2879" height="1799" alt="image" src="https://github.com/user-attachments/assets/2a7fe662-0fdd-4a8f-a21a-9b75e6957452" />

---

## Installation (Arch Linux)

Install the required system packages:

```bash
sudo pacman -S tk python-pillow
```

Install CustomTkinter using either method:

```bash
pip install customtkinter --break-system-packages
```

Or:

```bash
yay -S python-customtkinter
```

## Running

Run using your previously saved library folders:

```bash
python comic_reader.py
```

Or provide a folder to add to your library:

```bash
python comic_reader.py "/path/to/comics"
```

---

## Modes

### Casual
- Normal comic library.
- Folder list and recent reading history are saved automatically.

### Private
- PIN-protected mode (PIN is set on first use).
- Has its own independent folder list and recent reading history.
- Private comics and history are never displayed or mixed with Casual mode.
- Switch between modes using the Casual/Private toggle in the header or the Mode menu.
- `Ctrl + L` or switching back to Casual locks Private mode instantly.

**Forgot your PIN?** Delete the `pin` entry from the configuration file.

---

## Settings & Configuration

All settings are saved in:

```text
~/.config/comic_reader/config.json
```

Saved settings include:
- Library folders
- Cover size
- PIN hash
- Reading mode
- Animation speed

Image folders and `.cbz` archives inside a library directory are treated as comics.

---

## Menu Bar

| Menu | Options |
|---|---|
| **File** | Add Folder, Manage Folders, Open Recent, Refresh, Quit |
| **View** | Library / Recent, Pages / Scroll mode, Animate, Fullscreen, Shuffle |

---

## Library

- **Library / Recent tabs** – Switch between your comic collection and recently opened comics.
- **Cover size slider** – Adjust comic cover dimensions.
- **Per row** – Set the number of covers displayed in each row.
- **Ctrl + Mouse Wheel** – Resize covers.
- **Search (`Ctrl + F`)** – Search comic titles. Every search word must appear in the title.
- **Esc** – Clear the search.
- **Related titles** – Comics from the same series are grouped together, accounting for volume, chapter, and number differences.
- **Right-click a cover** – Open or delete the comic.

---

## Reading Modes

Switch using the **Pages / Scroll** toolbar toggle or press `M`. Your preferred mode is remembered between runs.

### Pages Mode
- Displays one page at a time.
- Navigate using Prev / Next buttons or keyboard shortcuts.

### Scroll Mode
- Displays all pages stacked vertically in one continuous strip (webtoon style).
- Pages are loaded lazily as you scroll.
- GIFs display their first frame in this mode.
- Left / Right or PageUp / PageDown jumps to the previous / next page.

---

## Animate

Start using the bottom toolbar or press `A`.

Choose how many seconds each page should be displayed. The reader then plays the comic automatically.

### Pages Mode
- Displays each page for the selected duration.
- If a page is taller than the window, it smoothly glides from top to bottom during that time.
- Pages that fit the window simply remain displayed until the next page.

### Scroll Mode
- The entire strip glides continuously.
- The speed is calculated to cover approximately one page height per selected duration.

### Animation Controls

| Key / Control | Action |
|---|---|
| `P` | Pause / Resume |
| `[` or `-` | Decrease speed |
| `]` or `+` | Increase speed |
| `A` or Stop button | Stop animation |

Additional features:
- **Loop when finished** – Optionally restart playback after the last page.
- Manual scrolling and dragging are supported during playback.
- In Scroll mode, animation continues from your manually selected position.

---

## Keyboard Shortcuts

### Reader Controls

| Shortcut | Action |
|---|---|
| `Left` / `Right` | Previous / Next page |
| `PageUp` / `PageDown` | Previous / Next page |
| `Space` | Scroll down |
| `Shift + Space` | Scroll up |
| `Up` / `Down` | Scroll |
| `Mouse Wheel` | Scroll |
| `Shift + Mouse Wheel` | Horizontal scrolling |
| `Ctrl + Mouse Wheel` | Zoom |
| `+` / `-` | Zoom in / out |
| `0` or `F` | Fit to screen (Scroll mode: Fit to width) |
| `W` | Fit to width |
| `1` | 100% zoom |
| `M` | Switch Pages / Scroll mode |
| `S` | Toggle shuffle |
| `A` | Start / Stop Animate |
| `P` | Pause / Resume Animate |
| `[` / `]` | Decrease / Increase animation speed |
| `Delete` | Delete current page from disk |
| `Ctrl + Delete` | Delete the entire comic folder/archive from disk |
| `Esc` / `Backspace` | Return to library (`Esc` exits fullscreen first) |

### Global Shortcuts

| Shortcut | Action |
|---|---|
| `F11` | Toggle fullscreen |
| `Ctrl + O` | Add folder |
| `Ctrl + F` | Search library |
| `F5` | Refresh library |
| `Ctrl + Q` | Quit application |
| `Ctrl + L` | Lock Private mode |

---

**Comic Reader** — A desktop comic library and reader with independent Casual and Private libraries, flexible reading modes, and automated playback.

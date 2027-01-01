#!/usr/bin/env python3
"""Thule Local AI CLI — minimalist terminal coding assistant & agent orchestrator."""

__version__ = "1.2.2"

import argparse
import atexit
import base64
import signal
import ast
import asyncio
import difflib
import hashlib
import importlib.util
import inspect
import io
import json
import select
import os
import re
import fnmatch
import shlex
import shutil
import subprocess
import sys
import tempfile
import textwrap
import threading
import time
from dataclasses import asdict, dataclass, field
from datetime import datetime
from pathlib import Path
from typing import Any, Dict, List, Optional, Tuple
from urllib.parse import unquote, urlparse

import httpx
from rich.align import Align
from rich.box import DOUBLE, HEAVY, HORIZONTALS, MINIMAL, ROUNDED, SIMPLE, SQUARE
from rich.cells import cell_len
from rich.console import Console, ConsoleOptions, Group, RenderResult
from rich.layout import Layout
from rich.markdown import Markdown, TableElement
from rich.markup import escape as markup_escape
from rich.padding import Padding
from rich.panel import Panel
from rich.rule import Rule
from rich.table import Table
from rich.text import Text
from rich.theme import Theme as RichTheme

CHANGELOG: List[Dict[str, Any]] = [
    {
        "version": "1.0.5",
        "date": "2026-12-10",
        "title": "Strata Provider Support & Native Terminal Emulator Scrolling",
        "changes": [
            ("Added", "First-class Strata local inference engine provider (`strata`, default `http://127.0.0.1:8080/v1`) with auto-detection, `/v1/models` & `/health` model discovery, thinking depth (`reasoning_effort` / `enable_thinking`), process telemetry, Settings/wizard support, and CLI `--provider strata`."),
            ("Improved", "Prompt tab now renders on the main screen buffer with mouse capture disabled so scrolling and text selection are handled natively by the terminal emulator, while clearing pre-Thule scrollback (`\\033[H\\033[2J\\033[3J`) so everything before Thule remains hidden."),
            ("Improved", "Modals, setup wizard, approval prompts, and non-prompt tabs run in clean alternate-screen overlays that preserve main-screen chat scrollback intact."),
        ],
    },
    {
        "version": "1.0.0",
        "date": "2026-12-04",
        "title": "Model Switcher Fix, Session UI Redesign, Windows Fix & Changelog",
        "changes": [
            ("Fixed", "Selecting a model from /models no longer opens the session select screen."),
            ("Fixed", "Windows Ctrl+C / KeyboardInterrupt tracebacks in launch.py and .thule_runner.py by clearing ENABLE_PROCESSED_INPUT during TUI execution and restoring console mode cleanly on exit."),
            ("Added", "Redesigned Session Select screen with a rounded Rich table, relative timestamps, active-session badge, live preview panel, `/` search filter, `[n]` new session, and `[d]` delete."),
            ("Added", "Built-in Changelog viewer accessible via /changelog, --changelog, Command Palette, /docs changelog, and [c] on the startup screen."),
        ],
    },
    {
        "version": "1.0.0-rc3",
        "date": "2026-11-30",
        "title": "Windows Support, Session Picker & Thinking Depth",
        "changes": [
            ("Added", "Windows console support: Virtual Terminal ANSI mode, _read_key_windows input & escape handling, resize detection, and cross-platform clipboard reading."),
            ("Added", "Interactive session picker (+ New Session and saved session resume) on startup and via /sessions."),
            ("Added", "Configurable reasoning depth (/thinking: off, low, medium, high) and Settings toggle for Ollama, Anthropic, and OpenAI-compatible endpoints."),
        ],
    },
    {
        "version": "1.0.0-rc2",
        "date": "2026-11-16",
        "title": "MCP Servers, Claude Skills & Power Commands",
        "changes": [
            ("Added", "Model Context Protocol (MCP) server manager and /mcp tab for stdio JSON-RPC tools (Obsidian, Roblox, and custom servers)."),
            ("Added", "Claude Code SKILL.md compatibility with YAML frontmatter and direct /<skill> invocation."),
            ("Added", "New commands and UX upgrades: /fork, /copy code-block selector, /context budget inspector, /memory, /permissions, /paste clipboard images, /nudge, Gemini model discovery, mouse tab navigation, and long-turn notifications."),
        ],
    },
    {
        "version": "1.0.0-rc1",
        "date": "2026-11-14",
        "title": "Initial Release",
        "changes": [
            ("Added", "Thule Local AI CLI terminal coding assistant and multi-agent / workflow orchestrator."),
            ("Added", "Build vs Plan modes, file/shell/git/diff/repo-map tools, checkpoints & /rewind, Markdown artifacts, hot-reloading Python plugins, lifecycle hooks, and custom visual themes."),
        ],
    },
]


def format_changelog_markdown() -> str:
    """Format the built-in Thule changelog as Markdown."""
    lines: List[str] = [f"# Thule Changelog (v{__version__})", ""]
    for release in CHANGELOG:
        lines.append(f"## v{release['version']} ({release['date']}) — {release['title']}")
        for category, summary in release["changes"]:
            lines.append(f"- **{category}**: {summary}")
        lines.append("")
    return "\n".join(lines).rstrip() + "\n"

_READ_KEY_PUSHBACK = bytearray()
if os.name == "nt":
    import msvcrt

    _READ_KEY_PUSHBACK = bytearray()
else:
    import termios
    import tty

_INITIAL_TERMIOS = None
_TUI_ACTIVE = False
_IN_ALT_SCREEN = False
_TERMINAL_RESIZED = False

if os.name != "nt":
    try:
        if sys.stdin.isatty():
            _INITIAL_TERMIOS = termios.tcgetattr(sys.stdin.fileno())
    except Exception:
        _INITIAL_TERMIOS = None

    def _on_sigwinch(signum, frame):
        global _TERMINAL_RESIZED
        _TERMINAL_RESIZED = True
        try:
            sz = shutil.get_terminal_size(fallback=(80, 24))
            os.environ["COLUMNS"] = str(sz.columns)
            os.environ["LINES"] = str(sz.lines)
        except Exception:
            pass

    try:
        signal.signal(signal.SIGWINCH, _on_sigwinch)
    except Exception:
        pass


def _consume_terminal_resized() -> bool:
    global _TERMINAL_RESIZED, _LAST_WIN_SIZE
    if os.name == "nt":
        try:
            curr_sz = shutil.get_terminal_size(fallback=(80, 24))
            if "_LAST_WIN_SIZE" not in globals() or _LAST_WIN_SIZE is None:
                globals()["_LAST_WIN_SIZE"] = curr_sz
            elif curr_sz != globals()["_LAST_WIN_SIZE"]:
                globals()["_LAST_WIN_SIZE"] = curr_sz
                return True
        except Exception:
            pass
        return False
    if _TERMINAL_RESIZED:
        _TERMINAL_RESIZED = False
        return True
    return False


_INITIAL_WIN_OUT_MODE: Optional[int] = None
_INITIAL_WIN_IN_MODE: Optional[int] = None


def _enable_vt_mode_windows() -> None:
    """Enable Virtual Terminal Processing and raw Ctrl+C input on Windows consoles."""
    global _INITIAL_WIN_OUT_MODE, _INITIAL_WIN_IN_MODE
    if os.name != "nt":
        return
    try:
        if hasattr(sys.stdout, "reconfigure"):
            sys.stdout.reconfigure(encoding="utf-8", errors="replace")
        if hasattr(sys.stderr, "reconfigure"):
            sys.stderr.reconfigure(encoding="utf-8", errors="replace")
    except Exception:
        pass
    try:
        import ctypes
        kernel32 = ctypes.windll.kernel32
        kernel32.GetStdHandle.argtypes = [ctypes.c_int]
        kernel32.GetStdHandle.restype = ctypes.c_void_p
        kernel32.GetConsoleMode.argtypes = [ctypes.c_void_p, ctypes.POINTER(ctypes.c_ulong)]
        kernel32.GetConsoleMode.restype = ctypes.c_int
        kernel32.SetConsoleMode.argtypes = [ctypes.c_void_p, ctypes.c_ulong]
        kernel32.SetConsoleMode.restype = ctypes.c_int

        invalid_handles = (None, 0, -1, 0xFFFFFFFF, 0xFFFFFFFFFFFFFFFF)
        hOut = kernel32.GetStdHandle(-11)  # STD_OUTPUT_HANDLE
        if hOut not in invalid_handles:
            mode = ctypes.c_ulong()
            if kernel32.GetConsoleMode(hOut, ctypes.byref(mode)):
                if _INITIAL_WIN_OUT_MODE is None:
                    _INITIAL_WIN_OUT_MODE = mode.value
                # 0x0004 = ENABLE_VIRTUAL_TERMINAL_PROCESSING
                kernel32.SetConsoleMode(hOut, mode.value | 0x0004)
        if sys.stdin.isatty():
            hIn = kernel32.GetStdHandle(-10)  # STD_INPUT_HANDLE
            if hIn not in invalid_handles:
                in_mode = ctypes.c_ulong()
                if kernel32.GetConsoleMode(hIn, ctypes.byref(in_mode)):
                    if _INITIAL_WIN_IN_MODE is None:
                        _INITIAL_WIN_IN_MODE = in_mode.value
                    # 0x0200 = ENABLE_VIRTUAL_TERMINAL_INPUT
                    # Clear 0x0001 (ENABLE_PROCESSED_INPUT) so Ctrl+C is read as '\x03'
                    # by Thule instead of broadcasting CTRL_C_EVENT to parent launchers.
                    if not kernel32.SetConsoleMode(hIn, (in_mode.value | 0x0200) & ~0x0001):
                        kernel32.SetConsoleMode(hIn, in_mode.value & ~0x0001)
    except Exception:
        pass


def _restore_windows_console_mode() -> None:
    """Restore original Windows console input/output modes saved before TUI startup."""
    if os.name != "nt":
        return
    try:
        import ctypes
        kernel32 = ctypes.windll.kernel32
        kernel32.GetStdHandle.argtypes = [ctypes.c_int]
        kernel32.GetStdHandle.restype = ctypes.c_void_p
        kernel32.SetConsoleMode.argtypes = [ctypes.c_void_p, ctypes.c_ulong]
        kernel32.SetConsoleMode.restype = ctypes.c_int

        invalid_handles = (None, 0, -1, 0xFFFFFFFF, 0xFFFFFFFFFFFFFFFF)
        if _INITIAL_WIN_IN_MODE is not None:
            hIn = kernel32.GetStdHandle(-10)
            if hIn not in invalid_handles:
                kernel32.SetConsoleMode(hIn, _INITIAL_WIN_IN_MODE)
        if _INITIAL_WIN_OUT_MODE is not None:
            hOut = kernel32.GetStdHandle(-11)
            if hOut not in invalid_handles:
                kernel32.SetConsoleMode(hOut, _INITIAL_WIN_OUT_MODE)
    except Exception:
        pass


def read_clipboard() -> str:
    """Read text from system clipboard across Linux, Windows, and macOS."""
    if os.name == "nt":
        try:
            ps = "Get-Clipboard"
            res = subprocess.run(["powershell", "-NoProfile", "-Command", ps], capture_output=True, text=True, timeout=1.5)
            if res.returncode == 0:
                return res.stdout.rstrip("\r\n")
        except Exception:
            pass
        return ""
    for clip_cmd in (["wl-paste", "-n"], ["xclip", "-o", "-selection", "clipboard"], ["xsel", "-ob"], ["pbpaste"]):
        if shutil.which(clip_cmd[0]):
            try:
                res = subprocess.run(clip_cmd, capture_output=True, text=True, timeout=0.8)
                if res.returncode == 0:
                    return res.stdout
            except Exception:
                continue
    return ""


if os.name == "nt":
    _enable_vt_mode_windows()


def _write_stdout_all(text: str) -> None:
    if not text:
        return
    data = text.encode("utf-8", errors="replace")
    try:
        fd = sys.stdout.fileno()
        view = memoryview(data)
        total = 0
        while total < len(view):
            written = os.write(fd, view[total:])
            if written <= 0:
                break
            total += written
    except Exception:
        sys.stdout.write(text)
        sys.stdout.flush()


def _with_alt_screen_overlay(enable_mouse: bool = True):
    def _dec(fn):
        def _wrapped(self, *args, **kwargs):
            with self._alt_screen_overlay(enable_mouse=enable_mouse):
                return fn(self, *args, **kwargs)
        return _wrapped
    return _dec


def _restore_terminal_state() -> None:
    global _TUI_ACTIVE, _IN_ALT_SCREEN
    if os.name == "nt":
        _restore_windows_console_mode()
    elif _INITIAL_TERMIOS is not None:
        try:
            termios.tcsetattr(sys.stdin.fileno(), termios.TCSADRAIN, _INITIAL_TERMIOS)
        except Exception:
            pass
    if _TUI_ACTIVE:
        _TUI_ACTIVE = False
        try:
            seq = "\033[?2026l\033[?25h\033[?1006l\033[?1000l\033[?2004l"
            if _IN_ALT_SCREEN:
                seq += "\033[?1049l"
                _IN_ALT_SCREEN = False
            _write_stdout_all(seq)
        except Exception:
            pass


atexit.register(_restore_terminal_state)
_ORIG_EXCEPTHOOK = sys.excepthook


def _thule_excepthook(exc_type, exc_value, exc_tb):
    _restore_terminal_state()
    _ORIG_EXCEPTHOOK(exc_type, exc_value, exc_tb)


sys.excepthook = _thule_excepthook

IMAGE_EXTENSIONS = frozenset({".png", ".jpg", ".jpeg", ".webp", ".gif", ".bmp", ".tif", ".tiff"})
_IMAGE_MIME_BY_EXT: Dict[str, str] = {
    ".png": "image/png",
    ".jpg": "image/jpeg",
    ".jpeg": "image/jpeg",
    ".webp": "image/webp",
    ".gif": "image/gif",
    ".bmp": "image/bmp",
    ".tif": "image/tiff",
    ".tiff": "image/tiff",
}
_CLIP_IMG_SEQ = 0


def _detect_image_mime(raw: bytes, ext_hint: str = "") -> Tuple[str, str]:
    """Detect image MIME type and canonical file extension from magic bytes or extension."""
    if raw.startswith(b"\x89PNG\r\n\x1a\n"):
        return "image/png", "png"
    if raw.startswith(b"\xff\xd8\xff"):
        return "image/jpeg", "jpg"
    if len(raw) >= 12 and raw[:4] == b"RIFF" and raw[8:12] == b"WEBP":
        return "image/webp", "webp"
    if raw.startswith((b"GIF87a", b"GIF89a")):
        return "image/gif", "gif"
    if raw.startswith(b"BM"):
        return "image/bmp", "bmp"
    if raw.startswith((b"II*\x00", b"MM\x00*")):
        return "image/tiff", "tiff"
    ext = ext_hint.lower().strip()
    if ext and not ext.startswith("."):
        ext = "." + ext
    mime = _IMAGE_MIME_BY_EXT.get(ext, "image/png")
    canon_ext = "jpg" if mime == "image/jpeg" else mime.split("/")[-1]
    return mime, canon_ext


def _is_image_file(path: Path) -> bool:
    """Return True if path points to a supported image file (by extension or magic bytes)."""
    if not path.is_file():
        return False
    if path.suffix.lower() in IMAGE_EXTENSIONS:
        return True
    try:
        with open(path, "rb") as f:
            head = f.read(16)
        return (
            head.startswith(b"\x89PNG\r\n\x1a\n")
            or head.startswith(b"\xff\xd8\xff")
            or (len(head) >= 12 and head[:4] == b"RIFF" and head[8:12] == b"WEBP")
            or head.startswith((b"GIF87a", b"GIF89a"))
        )
    except Exception:
        return False


def _message_content_to_text(content: Any, include_image_placeholders: bool = True) -> str:
    """Safely render either a string or OpenAI multimodal content list into plain text."""
    if content is None:
        return ""
    if isinstance(content, str):
        return content
    if isinstance(content, list):
        texts: List[str] = []
        img_count = 0
        for blk in content:
            if isinstance(blk, dict):
                btype = blk.get("type")
                if btype == "text":
                    t = str(blk.get("text") or "")
                    if t:
                        texts.append(t)
                elif btype in ("image_url", "image"):
                    img_count += 1
            elif isinstance(blk, str) and blk:
                texts.append(blk)
        joined = "\n".join(texts).strip()
        if include_image_placeholders and img_count > 0:
            tag = "[1 image]" if img_count == 1 else f"[{img_count} images]"
            return f"{joined} {tag}".strip() if joined else tag
        return joined
    return str(content)


def _estimate_message_tokens(msg: Dict[str, Any]) -> int:
    """Estimate token count for a chat message without blowing up on base64 image payloads."""
    content = msg.get("content")
    toks = 4
    if isinstance(content, str):
        toks += len(content) // 4
    elif isinstance(content, list):
        for blk in content:
            if isinstance(blk, dict):
                btype = blk.get("type")
                if btype == "text":
                    toks += len(str(blk.get("text") or "")) // 4
                elif btype in ("image_url", "image"):
                    # Vision encoders typically consume ~256-1024 tokens per image, not len(base64)//4
                    toks += 512
                else:
                    toks += len(str(blk)) // 4
            else:
                toks += len(str(blk)) // 4
    elif content is not None:
        toks += len(str(content)) // 4
    tcs = msg.get("tool_calls")
    if tcs:
        try:
            toks += len(json.dumps(tcs)) // 4
        except Exception:
            toks += len(str(tcs)) // 4
    return toks


def _encode_image_bytes_for_vision(
    raw: bytes,
    *,
    ext_hint: str = "png",
    max_dim: int = 2048,
) -> Tuple[str, Dict[str, Any]]:
    """Normalize image bytes to a Vision-compatible data URL (PNG/JPEG) for Strata & Ollama."""
    mime, canon_ext = _detect_image_mime(raw, ext_hint)
    meta: Dict[str, Any] = {
        "mime": mime,
        "ext": canon_ext,
        "bytes": len(raw),
        "width": 0,
        "height": 0,
        "resized": False,
    }
    out_bytes = raw
    out_mime = mime

    try:
        from PIL import Image, ImageOps

        with Image.open(io.BytesIO(raw)) as im:
            im = ImageOps.exif_transpose(im)
            w, h = im.size
            meta["width"] = w
            meta["height"] = h
            needs_resize = max(w, h) > max_dim
            # Normalize BMP/TIFF/GIF/WebP or unusual color modes to PNG/JPEG so every Ollama & Strata build decodes cleanly
            needs_convert = (out_mime not in ("image/png", "image/jpeg")) or (im.mode not in ("RGB", "RGBA", "L"))
            is_huge_raw = len(raw) > 4_000_000

            if needs_resize or needs_convert or is_huge_raw:
                work = im.copy()
                if needs_resize:
                    work.thumbnail((max_dim, max_dim), Image.Resampling.LANCZOS)
                    meta["width"], meta["height"] = work.size
                    meta["resized"] = True
                buf = io.BytesIO()
                has_alpha = work.mode in ("RGBA", "LA") or ("transparency" in work.info)
                if (out_mime == "image/jpeg" or (is_huge_raw and not has_alpha)) and not has_alpha:
                    if work.mode != "RGB":
                        work = work.convert("RGB")
                    work.save(buf, format="JPEG", quality=90, optimize=True)
                    out_mime = "image/jpeg"
                    meta["ext"] = "jpg"
                else:
                    if work.mode not in ("RGB", "RGBA"):
                        work = work.convert("RGBA" if has_alpha else "RGB")
                    work.save(buf, format="PNG", optimize=True)
                    out_mime = "image/png"
                    meta["ext"] = "png"
                out_bytes = buf.getvalue()
                meta["mime"] = out_mime
                meta["bytes"] = len(out_bytes)
    except Exception:
        pass

    b64 = base64.b64encode(out_bytes).decode("ascii")
    return f"data:{out_mime};base64,{b64}", meta


def _load_image_for_vision(
    img_path: Path,
    *,
    max_dim: int = 2048,
    max_bytes: int = 25_000_000,
) -> Tuple[Optional[Dict[str, Any]], Dict[str, Any], Optional[str]]:
    """Load an image file into an OpenAI/Strata/Ollama image_url content block."""
    if not img_path.is_file():
        return None, {}, f"Image file not found: {img_path}"
    try:
        st_size = img_path.stat().st_size
    except Exception as exc:
        return None, {}, f"Cannot stat image {img_path}: {exc}"
    if st_size <= 0:
        return None, {}, f"Image file is empty: {img_path}"
    if st_size > max_bytes:
        return None, {}, f"Image file too large ({st_size / (1024 * 1024):.1f} MB > {max_bytes // (1024 * 1024)} MB): {img_path.name}"
    try:
        raw = img_path.read_bytes()
    except Exception as exc:
        return None, {}, f"Failed to read image {img_path}: {exc}"
    data_url, meta = _encode_image_bytes_for_vision(raw, ext_hint=img_path.suffix, max_dim=max_dim)
    meta["name"] = img_path.name
    meta["path"] = str(img_path)
    return {"type": "image_url", "image_url": {"url": data_url}}, meta, None


def _parse_single_image_token(tok: str) -> Optional[Path]:
    """Try to resolve a pasted token (path, quoted path, @path, or file:// URI) to an existing image file."""
    s = tok.strip()
    if not s:
        return None
    if s.startswith("@"):
        s = s[1:].strip()
    if (len(s) >= 2 and s[0] == s[-1] and s[0] in ("'", '"')):
        s = s[1:-1]
    if s.lower().startswith("file://"):
        parsed = urlparse(s)
        s = unquote(parsed.path or "")
        if os.name == "nt" and len(s) >= 3 and s[0] == "/" and s[2] == ":":
            s = s[1:]
    else:
        # Handle shell-escaped spaces from terminal drag-and-drop (e.g. /path/my\ photo.png)
        if "\\ " in s and not Path(s).exists():
            s = s.replace("\\ ", " ")
    if not s:
        return None
    try:
        p = Path(s).expanduser()
        if not p.is_absolute():
            p = (Path.cwd() / p)
        p = p.resolve()
        if _is_image_file(p):
            return p
    except Exception:
        return None
    return None


def _extract_image_paths_from_text(text: str) -> List[Path]:
    """If pasted text consists solely of one or more local image file paths/URIs, return them."""
    raw = (text or "").strip()
    if not raw or len(raw) > 4096:
        return []
    lines = [ln.strip() for ln in raw.splitlines() if ln.strip() and not ln.strip().startswith("#")]
    if not lines:
        return []
    # Strip GNOME/KDE file manager copy header ("copy" / "cut")
    if lines[0].lower() in ("copy", "cut") and len(lines) > 1:
        lines = lines[1:]

    paths: List[Path] = []
    for ln in lines:
        p = _parse_single_image_token(ln)
        if p is not None:
            paths.append(p)
            continue
        # Multiple drag-and-dropped paths on one line separated by spaces (possibly shell-quoted)
        try:
            parts = shlex.split(ln)
        except Exception:
            parts = []
        if len(parts) > 1:
            sub_paths: List[Path] = []
            for part in parts:
                sp = _parse_single_image_token(part)
                if sp is None:
                    sub_paths = []
                    break
                sub_paths.append(sp)
            if sub_paths:
                paths.extend(sub_paths)
                continue
        return []
    return paths


def _try_paste_clipboard_image() -> Optional[str]:
    """Read an image (or copied image file paths) from the system clipboard across Linux, macOS, and Windows."""
    global _CLIP_IMG_SEQ
    image_bytes: Optional[bytes] = None
    image_ext = "png"
    copied_paths: List[Path] = []

    if shutil.which("wl-paste"):
        try:
            types_res = subprocess.run(["wl-paste", "--list-types"], capture_output=True, text=True, timeout=0.8)
            avail = {t.strip() for t in types_res.stdout.splitlines() if t.strip()} if types_res.returncode == 0 else set()
            for mime in ("image/png", "image/jpeg", "image/webp", "image/bmp", "image/gif", "image/tiff"):
                if mime in avail or not avail:
                    img_res = subprocess.run(["wl-paste", "--no-newline", "--type", mime], capture_output=True, timeout=2.0)
                    if img_res.returncode == 0 and img_res.stdout:
                        image_bytes = img_res.stdout
                        _, image_ext = _detect_image_mime(image_bytes, mime.split("/")[-1])
                        break
            if not image_bytes:
                for uri_mime in ("text/uri-list", "x-special/gnome-copied-files"):
                    if uri_mime in avail:
                        u_res = subprocess.run(["wl-paste", "--no-newline", "--type", uri_mime], capture_output=True, text=True, timeout=1.0)
                        if u_res.returncode == 0 and u_res.stdout:
                            copied_paths = _extract_image_paths_from_text(u_res.stdout)
                            if copied_paths:
                                break
        except Exception:
            pass

    if not image_bytes and not copied_paths and shutil.which("xclip"):
        try:
            tgt_res = subprocess.run(["xclip", "-selection", "clipboard", "-t", "TARGETS", "-o"], capture_output=True, text=True, timeout=0.8)
            avail = {t.strip() for t in tgt_res.stdout.splitlines() if t.strip()} if tgt_res.returncode == 0 else set()
            for mime in ("image/png", "image/jpeg", "image/webp", "image/bmp", "image/gif", "image/tiff"):
                if mime in avail or not avail:
                    img_res = subprocess.run(["xclip", "-selection", "clipboard", "-t", mime, "-o"], capture_output=True, timeout=2.0)
                    if img_res.returncode == 0 and img_res.stdout:
                        image_bytes = img_res.stdout
                        _, image_ext = _detect_image_mime(image_bytes, mime.split("/")[-1])
                        break
            if not image_bytes:
                for uri_mime in ("text/uri-list", "x-special/gnome-copied-files"):
                    if uri_mime in avail:
                        u_res = subprocess.run(["xclip", "-selection", "clipboard", "-t", uri_mime, "-o"], capture_output=True, text=True, timeout=1.0)
                        if u_res.returncode == 0 and u_res.stdout:
                            copied_paths = _extract_image_paths_from_text(u_res.stdout)
                            if copied_paths:
                                break
        except Exception:
            pass

    if not image_bytes and not copied_paths and shutil.which("pngpaste"):
        try:
            tmp_mac = BASE_DIR / "Artifacts" / f".clip_{os.getpid()}.png"
            tmp_mac.parent.mkdir(parents=True, exist_ok=True)
            res = subprocess.run(["pngpaste", str(tmp_mac)], capture_output=True, timeout=2.0)
            if res.returncode == 0 and tmp_mac.exists() and tmp_mac.stat().st_size > 0:
                image_bytes = tmp_mac.read_bytes()
                image_ext = "png"
            tmp_mac.unlink(missing_ok=True)
        except Exception:
            pass

    if not image_bytes and not copied_paths and sys.platform == "darwin" and shutil.which("osascript"):
        try:
            tmp_mac = BASE_DIR / "Artifacts" / f".clip_{os.getpid()}.png"
            tmp_mac.parent.mkdir(parents=True, exist_ok=True)
            osa = (
                f'set f to POSIX file "{tmp_mac}"\n'
                'try\n'
                '  set d to the clipboard as «class PNGf»\n'
                '  set fh to open for access f with write permission\n'
                '  write d to fh\n'
                '  close access fh\n'
                'on error\n'
                '  try\n'
                '    return POSIX path of (the clipboard as alias)\n'
                '  end try\n'
                'end try'
            )
            res = subprocess.run(["osascript", "-e", osa], capture_output=True, text=True, timeout=2.0)
            if tmp_mac.exists() and tmp_mac.stat().st_size > 0:
                image_bytes = tmp_mac.read_bytes()
                image_ext = "png"
            elif res.returncode == 0 and res.stdout.strip():
                copied_paths = _extract_image_paths_from_text(res.stdout)
            tmp_mac.unlink(missing_ok=True)
        except Exception:
            pass

    if not image_bytes and not copied_paths and os.name == "nt":
        try:
            tmp_win = BASE_DIR / "Artifacts" / f".clip_{os.getpid()}.png"
            tmp_win.parent.mkdir(parents=True, exist_ok=True)
            ps = (
                "Add-Type -AssemblyName System.Windows.Forms; "
                "$img=[Windows.Forms.Clipboard]::GetImage(); "
                f"if($img){{$img.Save('{tmp_win}',[Drawing.Imaging.ImageFormat]::Png)}} "
                "else { $files=[Windows.Forms.Clipboard]::GetFileDropList(); if($files){ $files -join [Environment]::NewLine } }"
            )
            res = subprocess.run(["powershell", "-NoProfile", "-Command", ps], capture_output=True, text=True, timeout=2.5)
            if tmp_win.exists() and tmp_win.stat().st_size > 0:
                image_bytes = tmp_win.read_bytes()
                image_ext = "png"
            elif res.returncode == 0 and res.stdout.strip():
                copied_paths = _extract_image_paths_from_text(res.stdout)
            tmp_win.unlink(missing_ok=True)
        except Exception:
            pass

    if image_bytes:
        art_dir = BASE_DIR / "Artifacts"
        art_dir.mkdir(parents=True, exist_ok=True)
        _CLIP_IMG_SEQ += 1
        img_name = f"pasted_{datetime.now().strftime('%Y%m%d_%H%M%S')}_{_CLIP_IMG_SEQ:02d}.{image_ext}"
        img_path = art_dir / img_name
        img_path.write_bytes(image_bytes)
        return f"PASTE_IMG:{img_path}"
    if copied_paths:
        return "PASTE_IMG:" + "\n".join(str(p) for p in copied_paths)
    return None


def _read_key_windows(timeout: Optional[float] = None) -> str:
    global _READ_KEY_PUSHBACK
    start_time = time.monotonic()

    if _READ_KEY_PUSHBACK:
        ch = chr(_READ_KEY_PUSHBACK.pop(0))
        return ch

    if timeout is not None:
        while not msvcrt.kbhit():
            if time.monotonic() - start_time >= timeout:
                return "RESIZE" if _consume_terminal_resized() else ""
            time.sleep(0.01)
    else:
        while not msvcrt.kbhit():
            if _consume_terminal_resized():
                return "RESIZE"
            time.sleep(0.02)

    ch = msvcrt.getwch()

    # 1. Extended keys via \x00 or \xe0 (Standard cmd / PowerShell)
    if ch in ("\x00", "\xe0"):
        ch2 = msvcrt.getwch()
        ext_map = {
            "H": "UP",
            "P": "DOWN",
            "K": "LEFT",
            "M": "RIGHT",
            "G": "HOME",
            "O": "END",
            "I": "PGUP",
            "Q": "PGDN",
            "S": "DEL",
            "\x0f": "SHIFT_TAB",
            "\x94": "TAB",
            "t": "LEFT",
            "u": "RIGHT",
            "w": "HOME",
        }
        return ext_map.get(ch2, "")

    # 2. Escape sequences (Windows Terminal / ANSI Mode)
    if ch == "\x1b":
        seq = "\x1b"
        time.sleep(0.01)
        while msvcrt.kbhit():
            seq += msvcrt.getwch()
            if len(seq) > 20:
                break

        if len(seq) == 1:
            return "ESC"

        seq_map = {
            "\x1b[A": "UP",
            "\x1b[B": "DOWN",
            "\x1b[D": "LEFT",
            "\x1b[C": "RIGHT",
            "\x1bOA": "UP",
            "\x1bOB": "DOWN",
            "\x1bOD": "LEFT",
            "\x1bOC": "RIGHT",
            "\x1b[H": "HOME",
            "\x1b[F": "END",
            "\x1bOH": "HOME",
            "\x1bOF": "END",
            "\x1b[1~": "HOME",
            "\x1b[4~": "END",
            "\x1b[3~": "DEL",
            "\x1b[5~": "PGUP",
            "\x1b[6~": "PGDN",
            "\x1b[Z": "SHIFT_TAB",
            "\x1b\r": "SHIFT_ENTER",
            "\x1b\n": "SHIFT_ENTER",
            "\x1b[13;2u": "SHIFT_ENTER",
            "\x1b[27;2;13~": "SHIFT_ENTER",
            "\x1b[13;2~": "SHIFT_ENTER",
            "\x1b[13;5u": "SHIFT_ENTER",
        }
        if seq in seq_map:
            return seq_map[seq]
        m_sgr = re.match(r"^\x1b\[<(\d+);(\d+);(\d+)([Mm])$", seq)
        if m_sgr:
            btn = int(m_sgr.group(1))
            col = int(m_sgr.group(2))
            row = int(m_sgr.group(3))
            ev = m_sgr.group(4)
            if btn == 64:
                return "WHEEL_UP"
            if btn == 65:
                return "WHEEL_DOWN"
            if ev == "M" and (btn & 3) == 0:
                return f"MOUSE:{col}:{row}"
            return ""
        return ""

    # 3. Standard control keys
    if ch in ("\r", "\n"):
        return "ENTER"
    if ch in ("\x08", "\x7f"):
        return "BACKSPACE"
    if ch == "\t":
        return "TAB"
    if ch == "\x03":
        raise KeyboardInterrupt

    ctrl_map = {
        "\x01": "CTRL_A",
        "\x02": "CTRL_B",
        "\x05": "CTRL_E",
        "\x06": "PGDN",
        "\x07": "CTRL_G",
        "\x0b": "CTRL_K",
        "\x0f": "CTRL_O",
        "\x10": "CTRL_P",
        "\x12": "CTRL_R",
        "\x15": "CTRL_U",
        "\x16": "CTRL_V",
        "\x17": "CTRL_W",
        "\x18": "CTRL_X",
        "\x19": "CTRL_Y",
    }
    if ch in ctrl_map:
        if ch == "\x16":
            img_paste = _try_paste_clipboard_image()
            if img_paste:
                return img_paste
            pasted = read_clipboard()
            if pasted:
                return f"PASTE:{pasted}"
            return "CTRL_V"
        return ctrl_map[ch]

    return ch


_POSIX_SEQ_MAP: Dict[str, str] = {
    "\x1b[A": "UP",
    "\x1b[B": "DOWN",
    "\x1b[D": "LEFT",
    "\x1b[C": "RIGHT",
    "\x1bOA": "UP",
    "\x1bOB": "DOWN",
    "\x1bOD": "LEFT",
    "\x1bOC": "RIGHT",
    "\x1b[1;2A": "WHEEL_UP",
    "\x1b[1;2B": "WHEEL_DOWN",
    "\x1b[1;5A": "WHEEL_UP",
    "\x1b[1;5B": "WHEEL_DOWN",
    "\x1b[H": "HOME",
    "\x1b[F": "END",
    "\x1bOH": "HOME",
    "\x1bOF": "END",
    "\x1b[1~": "HOME",
    "\x1b[4~": "END",
    "\x1b[3~": "DEL",
    "\x1b[5~": "PGUP",
    "\x1b[6~": "PGDN",
    "\x1b[Z": "SHIFT_TAB",
    "\x1b\r": "SHIFT_ENTER",
    "\x1b\n": "SHIFT_ENTER",
    "\x1b[13;2u": "SHIFT_ENTER",
    "\x1b[27;2;13~": "SHIFT_ENTER",
    "\x1b[13;2~": "SHIFT_ENTER",
    "\x1b[13;5u": "SHIFT_ENTER",
}

_POSIX_CTRL_MAP: Dict[int, str] = {
    0x0D: "ENTER",
    0x0A: "ENTER",
    0x09: "TAB",
    0x7F: "BACKSPACE",
    0x08: "BACKSPACE",
    0x01: "CTRL_A",
    0x02: "CTRL_B",
    0x05: "CTRL_E",
    0x06: "PGDN",
    0x07: "CTRL_G",
    0x0B: "CTRL_K",
    0x0F: "CTRL_O",
    0x10: "CTRL_P",
    0x12: "CTRL_R",
    0x15: "CTRL_U",
    0x17: "CTRL_W",
    0x18: "CTRL_X",
    0x19: "CTRL_Y",
}

_CTRL_V_CSI_SEQS = frozenset({
    b"\x1b[118;5u",
    b"\x1b[27;5;118~",
    b"\x1b[118;6u",
    b"\x1b[86;6u",
    b"\x1b[27;6;86~",
    b"\x1b[27;6;118~",
})


def _clipboard_paste_key() -> str:
    img_paste = _try_paste_clipboard_image()
    if img_paste:
        return img_paste
    for clip_cmd in (
        ["wl-paste", "-n"],
        ["xclip", "-o", "-selection", "clipboard"],
        ["xsel", "-ob"],
        ["pbpaste"],
    ):
        try:
            res = subprocess.run(clip_cmd, capture_output=True, text=True, timeout=1.0)
            if res.returncode == 0 and res.stdout:
                return "PASTE:" + res.stdout
        except Exception:
            continue
    return "CTRL_V"


def _pop_key_from_buf(
    buf: bytearray,
    read_more_fn: Any = None,
    raise_ctrl_c: bool = True,
    handle_paste_clipboard: bool = True,
) -> Optional[str]:
    """Consume exactly one logical key/event from `buf`, preserving trailing bytes."""
    if not buf:
        return None

    def _finish_bracketed_paste() -> str:
        while b"\x1b[201~" not in buf:
            if not read_more_fn or not read_more_fn(0.1):
                break
        end_idx = buf.find(b"\x1b[201~")
        if end_idx != -1:
            paste_bytes = bytes(buf[:end_idx])
            del buf[: end_idx + 6]
        else:
            paste_bytes = bytes(buf)
            buf.clear()
        decoded = paste_bytes.decode("utf-8", errors="ignore")
        if handle_paste_clipboard and not decoded.strip():
            img_paste = _try_paste_clipboard_image()
            if img_paste:
                return img_paste
        return "PASTE:" + decoded

    b0 = buf[0]

    # 1. Escape-prefixed sequences (paste, mouse, CSI, SS3, Alt+Enter, bare ESC)
    if b0 == 0x1B:
        if len(buf) == 1 and read_more_fn:
            read_more_fn(0.025)
        if len(buf) == 1:
            del buf[:1]
            return "ESC"

        b1 = buf[1]
        if b1 in (0x0D, 0x0A):
            del buf[:2]
            return "SHIFT_ENTER"

        if b1 == ord("["):
            if len(buf) == 2 and read_more_fn:
                read_more_fn(0.025)
            # X10 mouse: ESC [ M btn col row (6 bytes total)
            if len(buf) >= 3 and buf[2] == ord("M"):
                while len(buf) < 6 and read_more_fn:
                    if not read_more_fn(0.02):
                        break
                if len(buf) >= 6:
                    btn, raw_col, raw_row = buf[3], buf[4], buf[5]
                    del buf[:6]
                    if btn == 96:
                        return "WHEEL_UP"
                    if btn == 97:
                        return "WHEEL_DOWN"
                    if btn in (32, 33, 34):
                        return f"MOUSE_CLICK:{btn - 32}:{max(1, raw_col - 32)}:{max(1, raw_row - 32)}"
                    return ""
                del buf[:3]
                return ""

            # Standard CSI: ESC [ <param/intermediate bytes> <final byte 0x40..0x7E>
            idx = 2
            while True:
                while idx < len(buf) and not (0x40 <= buf[idx] <= 0x7E):
                    idx += 1
                    if idx > 32:
                        break
                if idx < len(buf) and 0x40 <= buf[idx] <= 0x7E:
                    seq_b = bytes(buf[: idx + 1])
                    del buf[: idx + 1]
                    if seq_b == b"\x1b[200~":
                        return _finish_bracketed_paste()
                    if seq_b in _CTRL_V_CSI_SEQS:
                        return _clipboard_paste_key() if handle_paste_clipboard else "CTRL_V"
                    seq = seq_b.decode("ascii", errors="ignore")
                    if seq.startswith("\x1b[<"):
                        m_sgr = re.match(r"^\x1b\[<(\d+);(\d+);(\d+)([Mm])$", seq)
                        if m_sgr:
                            b_code, col_s, row_s, phase = m_sgr.groups()
                            if b_code == "64":
                                return "WHEEL_UP"
                            if b_code == "65":
                                return "WHEEL_DOWN"
                            if phase == "M" and b_code in ("0", "1", "2"):
                                return f"MOUSE_CLICK:{b_code}:{col_s}:{row_s}"
                        return ""
                    if seq.startswith("\x1b[64;"):
                        return "WHEEL_UP"
                    if seq.startswith("\x1b[65;"):
                        return "WHEEL_DOWN"
                    return _POSIX_SEQ_MAP.get(seq, "")
                if idx > 32 or not read_more_fn or not read_more_fn(0.025):
                    del buf[: min(len(buf), 2)]
                    return ""

        if b1 == ord("O"):
            if len(buf) < 3 and read_more_fn:
                read_more_fn(0.02)
            if len(buf) >= 3:
                seq = bytes(buf[:3]).decode("ascii", errors="ignore")
                del buf[:3]
                return _POSIX_SEQ_MAP.get(seq, "")
            del buf[:2]
            return ""

        # Bare ESC followed immediately by another key (preserve the following byte!)
        del buf[:1]
        return "ESC"

    # 2. Single-byte ASCII / control characters
    if b0 < 0x80:
        del buf[:1]
        if b0 == 0x03:
            if raise_ctrl_c:
                raise KeyboardInterrupt
            return "CTRL_C"
        if b0 == 0x16:
            return _clipboard_paste_key() if handle_paste_clipboard else "CTRL_V"
        if b0 in _POSIX_CTRL_MAP:
            return _POSIX_CTRL_MAP[b0]
        ch = chr(b0)
        return ch if ch.isprintable() else ""

    # 3. Multi-byte UTF-8 character
    if 0xC0 <= b0 < 0xE0:
        need = 2
    elif 0xE0 <= b0 < 0xF0:
        need = 3
    elif 0xF0 <= b0 < 0xF8:
        need = 4
    else:
        del buf[:1]
        return ""
    while len(buf) < need and read_more_fn:
        if not read_more_fn(0.02):
            break
    chunk = bytes(buf[:need])
    del buf[:need]
    decoded_ch = chunk.decode("utf-8", errors="ignore")
    return decoded_ch if len(decoded_ch) == 1 else ""


def _has_pending_key_input() -> bool:
    if _READ_KEY_PUSHBACK:
        return True
    if os.name == "nt":
        try:
            return bool(msvcrt.kbhit())
        except Exception:
            return False
    try:
        rlist, _, _ = select.select([sys.stdin.fileno()], [], [], 0.0)
        return bool(rlist)
    except Exception:
        return False


def read_key(timeout: Optional[float] = None) -> str:
    if os.name == "nt":
        return _read_key_windows(timeout)

    global _READ_KEY_PUSHBACK
    fd = sys.stdin.fileno()
    old = termios.tcgetattr(fd)
    try:
        tty.setraw(fd)

        def _read_more(wait_s: float) -> bool:
            r, _, _ = select.select([fd], [], [], wait_s)
            if not r:
                return False
            chunk = os.read(fd, 1024)
            if not chunk:
                return False
            _READ_KEY_PUSHBACK.extend(chunk)
            return True

        if not _READ_KEY_PUSHBACK:
            if _consume_terminal_resized():
                return "RESIZE"
            if timeout is not None:
                if not _read_more(timeout):
                    return "RESIZE" if _consume_terminal_resized() else ""
            else:
                while True:
                    if _read_more(0.25):
                        break
                    if _consume_terminal_resized():
                        return "RESIZE"

        key = _pop_key_from_buf(
            _READ_KEY_PUSHBACK,
            read_more_fn=_read_more,
            raise_ctrl_c=True,
            handle_paste_clipboard=True,
        )
        if not key:
            return ""

        # Coalesce repeated scroll/arrow bursts without dropping any other queued keys
        if key in ("UP", "DOWN", "WHEEL_UP", "WHEEL_DOWN"):
            while _READ_KEY_PUSHBACK or select.select([fd], [], [], 0.0)[0]:
                if not _READ_KEY_PUSHBACK:
                    if not _read_more(0.0):
                        break
                snap = bytes(_READ_KEY_PUSHBACK)
                nxt = _pop_key_from_buf(
                    _READ_KEY_PUSHBACK,
                    read_more_fn=None,
                    raise_ctrl_c=False,
                    handle_paste_clipboard=False,
                )
                if nxt == key:
                    continue
                _READ_KEY_PUSHBACK[:] = snap
                break
        return key
    finally:
        termios.tcsetattr(fd, termios.TCSADRAIN, old)


def _resolve_base_dir() -> Path:
    env_home = os.environ.get("THULE_HOME", "").strip()
    if env_home:
        return Path(env_home).expanduser().resolve()
    script_dir = Path(__file__).resolve().parent
    if script_dir.name == "bin" or not os.access(script_dir, os.W_OK):
        return (Path.home() / ".local_ai_cli").resolve()
    return script_dir


def _atomic_write_text(target: Path, content: str, encoding: str = "utf-8") -> None:
    target.parent.mkdir(parents=True, exist_ok=True)
    tmp = target.with_name(f".{target.name}.{os.getpid()}.tmp")
    tmp.write_text(content, encoding=encoding)
    os.replace(tmp, target)


BASE_DIR = _resolve_base_dir()
CONFIG_FILE = BASE_DIR / "config.json"
PROFILES_FILE = BASE_DIR / "profiles.json"
HISTORY_FILE = BASE_DIR / "history.json"
THEMES_DIR = BASE_DIR / "Themes"
AGENTS_DIR = BASE_DIR / "Agents"
SKILLS_DIR = BASE_DIR / "Skills"
PLUGINS_DIR = BASE_DIR / "Plugins"
DOCS_DIR = BASE_DIR / "Docs"
SESSIONS_DIR = BASE_DIR / "Sessions"
COMMANDS_DIR = BASE_DIR / "commands"
CHECKPOINTS_DIR = BASE_DIR / "Checkpoints"
ARTIFACTS_DIR = BASE_DIR / "Artifacts"
HOOKS_FILE = BASE_DIR / "hooks.json"
GLOBAL_MEMORY_FILE = BASE_DIR / "MEMORY.md"

MCP_CONFIG_FILE = BASE_DIR / "mcp.json"
PLUGIN_CONFIG_FILE = BASE_DIR / "plugin_config.json"
PLUGIN_STORE_STATE_FILE = BASE_DIR / "plugin_store_state.json"
DEFAULT_PLUGIN_STORE_REPO = "https://github.com/vanitas83/plugins"
LOGO_LINES = [
    "   )=(",
    "   ( )",
    "   ) (",
    "o__(=)__o",
    "   | |_           _",
    "   | | |         | |",
    "   | | |         | |",
    "   | | |__  _   _| | ___",
    "   | | '_ \\| | | | |/ _ \\",
    "   | | | | | |_| | |  __/",
    "   | |_| |_|\\__,_|_|\\___|",
    "   | |",
    "   | |",
    "   \\ /",
    "    V",
]

BOX_STYLES: Dict[str, Any] = {
    "rounded": ROUNDED,
    "heavy": HEAVY,
    "double": DOUBLE,
    "square": SQUARE,
    "minimal": MINIMAL,
    "none": None,
}

EXECUTION_MODES = ("auto", "default", "build", "plan")

TABLE_BOX_STYLES: Dict[str, Any] = {
    "rounded": ROUNDED,
    "simple": SIMPLE,
    "minimal": MINIMAL,
    "horizontals": HORIZONTALS,
}


class ThuleTableElement(TableElement):
    """Render Markdown tables with clean Antigravity-style subtle grey borders."""

    border_style: str = "#444444"
    box_style: Any = ROUNDED

    def __rich_console__(
        self, console: Console, options: ConsoleOptions
    ) -> RenderResult:
        table = Table(
            box=self.box_style,
            border_style=self.border_style,
            header_style="bold",
            pad_edge=True,
            padding=(0, 1),
            show_edge=True,
            collapse_padding=False,
        )
        if self.header is not None and self.header.row is not None:
            for column in self.header.row.cells:
                heading = column.content.copy()
                heading.stylize("markdown.table.header")
                table.add_column(heading)
        if self.body is not None:
            for row in self.body.rows:
                row_content = [element.content for element in row.cells]
                table.add_row(*row_content)
        yield table


class ThuleMarkdown(Markdown):
    """Markdown renderer using Antigravity-style tables."""

    elements = {
        **Markdown.elements,
        "table_open": ThuleTableElement,
    }

DEFAULT_LAYOUT: Dict[str, Any] = {
    "header_style": "default",     # "default" | "antigravity" | "opencode"
    "header_align": "center",      # "left" | "center" | "right"
    "header_rule": "line",         # "line" | "none"
    "tab_separator": "   ",        # e.g. "   ", " | ", " · "
    "meta_position": "below",      # "below" | "top" | "hidden"
    "chat_style": "default",       # "default" | "cli"
    "split_mode": "horizontal",    # "horizontal" | "vertical" | "inspector_only"
    "split_ratio": 0.36,           # 0.20 .. 0.65
    "panel_box": "rounded",        # "rounded" | "heavy" | "double" | "square" | "minimal" | "none"
    "table_box": "rounded",        # "rounded" | "simple" | "minimal" | "horizontals"
    "prompt_prefix": "> ",         # e.g. "> ", "❯ ", "λ "
    "prompt_rule": "line",         # "line" | "none"
    "compact_logo": False,         # True forces compact logo
    "diff_style": "split",         # "split" | "unified"
}

DEFAULT_THEME: Dict[str, Any] = {
    "name": "default",
    "accent": "#7e6bc4",
    "user": "#6389b8",
    "ok": "#5da372",
    "warn": "#bfa054",
    "err": "#c26464",
    "grad_start": "#6389b8",
    "grad_end": "#966ab8",
    "border": "#444444",
    "muted": "#7a7a7a",
    "diff_add_bg": "#152530",
    "diff_add_fg": "#7fb5d4",
    "diff_del_bg": "#2b171f",
    "diff_del_fg": "#d47f8d",
    "layout": DEFAULT_LAYOUT.copy(),
}

def sanitize_layout(raw: Any) -> Dict[str, Any]:
    ly = DEFAULT_LAYOUT.copy()
    if not isinstance(raw, dict):
        return ly
    if str(raw.get("header_style", "")).lower() in ("default", "antigravity", "opencode"):
        ly["header_style"] = str(raw["header_style"]).lower()
    if str(raw.get("header_align", "")).lower() in ("left", "center", "right"):
        ly["header_align"] = str(raw["header_align"]).lower()
    if str(raw.get("header_rule", "")).lower() in ("line", "none"):
        ly["header_rule"] = str(raw["header_rule"]).lower()
    if "tab_separator" in raw and raw["tab_separator"] is not None:
        ly["tab_separator"] = str(raw["tab_separator"])[:8]
    if str(raw.get("meta_position", "")).lower() in ("below", "top", "hidden"):
        ly["meta_position"] = str(raw["meta_position"]).lower()
    if str(raw.get("chat_style", "")).lower() in ("default", "cli"):
        ly["chat_style"] = str(raw["chat_style"]).lower()
    if str(raw.get("split_mode", "")).lower() in ("horizontal", "vertical", "inspector_only"):
        ly["split_mode"] = str(raw["split_mode"]).lower()
    if "split_ratio" in raw:
        try:
            ly["split_ratio"] = max(0.20, min(0.65, float(raw["split_ratio"])))
        except Exception:
            pass
    if str(raw.get("panel_box", "")).lower() in BOX_STYLES:
        ly["panel_box"] = str(raw["panel_box"]).lower()
    if str(raw.get("table_box", "")).lower() in ("rounded", "simple", "minimal", "horizontals"):
        ly["table_box"] = str(raw["table_box"]).lower()
    if "prompt_prefix" in raw and raw["prompt_prefix"] is not None:
        ly["prompt_prefix"] = str(raw["prompt_prefix"])[:12]
    if str(raw.get("prompt_rule", "")).lower() in ("line", "none"):
        ly["prompt_rule"] = str(raw["prompt_rule"]).lower()
    if "compact_logo" in raw:
        ly["compact_logo"] = bool(raw["compact_logo"])
    if str(raw.get("diff_style", "")).lower() in ("split", "unified"):
        ly["diff_style"] = str(raw["diff_style"]).lower()
    return ly

TABS = ["prompt", "agents", "mcp", "advanced", "history", "settings"]

KNOWN_PROVIDERS = ("ollama", "strata", "llamacpp", "lmstudio", "openrouter", "trustedrouter", "gemini", "openai")
LOCAL_PROVIDERS = ("ollama", "strata", "llamacpp", "lmstudio")

PROVIDER_PRESETS: List[Dict[str, str]] = [
    {
        "id": "ollama",
        "label": "Ollama (Local)",
        "url": "http://localhost:11434/v1",
        "model": "qwen2.5-coder:14b",
        "env_key": "",
        "hint": "Local daemon on port 11434",
    },
    {
        "id": "strata",
        "label": "Strata (Local)",
        "url": "http://127.0.0.1:8080/v1",
        "model": "strata",
        "env_key": "",
        "hint": "Local MoE inference engine on port 8080",
    },
    {
        "id": "llamacpp",
        "label": "llama.cpp Server",
        "url": "http://localhost:8080/v1",
        "model": "local-model",
        "env_key": "",
        "hint": "llama-server --port 8080",
    },
    {
        "id": "lmstudio",
        "label": "LM Studio (Local)",
        "url": "http://localhost:1234/v1",
        "model": "local-model",
        "env_key": "",
        "hint": "Local OpenAI-compatible server on 1234",
    },
    {
        "id": "openrouter",
        "label": "OpenRouter API",
        "url": "https://openrouter.ai/api/v1",
        "model": "anthropic/claude-sonnet-4",
        "env_key": "OPENROUTER_API_KEY",
        "hint": "Unified cloud gateway (uses OPENROUTER_API_KEY)",
    },
    {
        "id": "trustedrouter",
        "label": "TrustedRouter API",
        "url": "https://api.trustedrouter.com/v1",
        "model": "trustedrouter/auto",
        "env_key": "TRUSTEDROUTER_API_KEY",
        "hint": "OpenAI-compat cloud router (uses TRUSTEDROUTER_API_KEY)",
    },
    {
        "id": "gemini",
        "label": "Google Gemini API",
        "url": "https://generativelanguage.googleapis.com/v1beta/openai",
        "model": "gemini-2.5-flash",
        "env_key": "GEMINI_API_KEY",
        "hint": "OpenAI-compat endpoint (uses GEMINI_API_KEY)",
    },
    {
        "id": "openai",
        "label": "OpenAI / Custom Endpoint",
        "url": "https://api.openai.com/v1",
        "model": "gpt-4.1",
        "env_key": "OPENAI_API_KEY",
        "hint": "Any OpenAI-compatible /v1 endpoint",
    },
]


def _hex_to_rgb(hex_color: str) -> tuple[int, int, int]:
    h = hex_color.lstrip("#")
    if len(h) != 6:
        return (99, 137, 184)
    return int(h[0:2], 16), int(h[2:4], 16), int(h[4:6], 16)


def _desaturate_hex(hex_color: str, factor: float = 0.20) -> str:
    """Reduce saturation of a #rrggbb color by `factor` (0.0..1.0) using HLS."""
    import colorsys
    if not re.match(r"^#[0-9a-fA-F]{6}$", str(hex_color or "").strip()):
        return hex_color
    r, g, b = _hex_to_rgb(hex_color)
    h, l, s = colorsys.rgb_to_hls(r / 255.0, g / 255.0, b / 255.0)
    s = max(0.0, s * (1.0 - max(0.0, min(1.0, factor))))
    nr, ng, nb = colorsys.hls_to_rgb(h, l, s)
    return f"#{int(round(nr * 255)):02x}{int(round(ng * 255)):02x}{int(round(nb * 255)):02x}"


def _interpolate_hex(start_hex: str, end_hex: str, t: float) -> str:
    t = max(0.0, min(1.0, t))
    r1, g1, b1 = _hex_to_rgb(start_hex)
    r2, g2, b2 = _hex_to_rgb(end_hex)
    r = int(r1 + (r2 - r1) * t)
    g = int(g1 + (g2 - g1) * t)
    b = int(b1 + (b2 - b1) * t)
    return f"#{r:02x}{g:02x}{b:02x}"


def universal_gradient_text(
    text: str,
    theme: Dict[str, str],
    start_col: int,
    screen_width: int,
    bold: bool = True,
) -> Text:
    start_c = theme.get("grad_start", DEFAULT_THEME["grad_start"])
    end_c = theme.get("grad_end", DEFAULT_THEME["grad_end"])
    denom = max(1, screen_width - 1)
    out = Text()
    for i, ch in enumerate(text):
        t = (start_col + i) / denom
        color = _interpolate_hex(start_c, end_c, t)
        out.append(ch, style=f"bold {color}" if bold else color)
    return out


def build_logo_text(theme: Dict[str, str], screen_width: int, lines: Optional[List[str]] = None) -> Text:
    use_lines = lines or LOGO_LINES
    max_w = max(len(line) for line in use_lines)
    start_col = max(0, (screen_width - max_w) // 2)
    logo = Text()
    for idx, line in enumerate(use_lines):
        padded = line.ljust(max_w)
        logo.append_text(universal_gradient_text(padded, theme, start_col, screen_width, bold=True))
        if idx < len(use_lines) - 1:
            logo.append("\n")
    return logo


def _emit_osc52(text: str) -> bool:
    try:
        if not sys.stdout.isatty():
            return False
        raw = text.encode("utf-8")[:74994]
        b64 = base64.b64encode(raw).decode("ascii")
        sys.stdout.write(f"\033]52;c;{b64}\a")
        sys.stdout.flush()
        return True
    except Exception:
        return False


def copy_to_clipboard(text: str) -> tuple[bool, str]:
    osc_ok = _emit_osc52(text)
    candidates = [
        ["wl-copy"],
        ["xclip", "-selection", "clipboard"],
        ["xsel", "--clipboard", "--input"],
        ["pbcopy"],
        ["clip"],
    ]
    for cmd in candidates:
        if shutil.which(cmd[0]):
            try:
                subprocess.run(cmd, input=text, text=True, check=True, timeout=3)
                return True, f"{cmd[0]}+osc52" if osc_ok else cmd[0]
            except Exception:
                continue
    if osc_ok:
        return True, "osc52"
    return False, "no clipboard utility found (wl-copy / xclip / pbcopy)"


_GIT_SUMMARY_CACHE: Tuple[str, float, str] = ("", 0.0, "")


def invalidate_git_summary_cache() -> None:
    global _GIT_SUMMARY_CACHE
    _GIT_SUMMARY_CACHE = ("", 0.0, "")


def get_git_summary(force: bool = False) -> str:
    global _GIT_SUMMARY_CACHE
    cwd_s = str(Path.cwd())
    now = time.monotonic()
    if not force and _GIT_SUMMARY_CACHE[0] == cwd_s and (now - _GIT_SUMMARY_CACHE[1]) < 2.5:
        return _GIT_SUMMARY_CACHE[2]
    try:
        br = subprocess.run(
            ["git", "rev-parse", "--abbrev-ref", "HEAD"],
            capture_output=True,
            text=True,
            timeout=1.5,
        )
        if br.returncode != 0:
            _GIT_SUMMARY_CACHE = (cwd_s, now, "")
            return ""
        branch = br.stdout.strip()
        st = subprocess.run(
            ["git", "status", "--porcelain"],
            capture_output=True,
            text=True,
            timeout=1.5,
        )
        dirty = len([ln for ln in st.stdout.splitlines() if ln.strip()])
        res = f"git:{branch}*{dirty}" if dirty else f"git:{branch}"
        _GIT_SUMMARY_CACHE = (cwd_s, now, res)
        return res
    except Exception:
        _GIT_SUMMARY_CACHE = (cwd_s, now, "")
        return ""


@dataclass
class AgentDef:
    name: str
    description: str
    system_prompt: str
    provider: str = ""
    base_url: str = ""
    api_key: str = ""
    model: str = ""
    skills: List[str] = field(default_factory=list)
    type: str = "agent"


@dataclass
class WorkflowStep:
    agent: str = "default"
    instruction: str = ""
    id: str = ""
    when: str = ""
    on_pass: str = ""
    on_fail: str = ""
    next: str = ""
    max_retries: int = 0
    provider: str = ""
    model: str = ""
    base_url: str = ""
    api_key: str = ""
    step_type: str = "agent"
    config: Dict[str, Any] = field(default_factory=dict)
    parallel: List[Dict[str, Any]] = field(default_factory=list)


@dataclass
class WorkflowDef:
    name: str
    description: str
    steps: List[WorkflowStep] = field(default_factory=list)
    type: str = "workflow"
    source_plugin: str = ""


@dataclass
class Config:
    thinking_level: str = "medium"
    provider: str = "ollama"
    base_url: str = "http://localhost:11434/v1"
    api_key: str = ""
    openrouter_api_key: str = ""
    trustedrouter_api_key: str = ""
    model: str = "qwen3:8b"
    temperature: float = 0.2
    num_ctx: int = 32768
    max_tokens: int = 4096
    theme: str = "default"
    active_mode: str = "agent"
    active_name: str = "default"
    execution_mode: str = "build"
    active_skills: List[str] = field(default_factory=list)
    always_allow: List[str] = field(default_factory=list)
    disabled_plugins: List[str] = field(default_factory=list)
    auto_approve: bool = False
    auto_commit: bool = False
    auto_docs_skills: bool = True
    stream: bool = True
    command_timeout: int = 60
    permission_mode: str = "ask"
    notify_long_turns: bool = False
    notify_threshold_sec: int = 15
    mouse_support: bool = True
    # Web search & research capabilities:
    # Default (web_search_privacy=False): Hosted API (Brave/Tavily) w/ DDG fallback + per-profile policy + proactive search & web_fetch.
    # Privacy Mode (web_search_privacy=True): Remote SearXNG / SOCKS5-Tor-VPN proxy + Query Gatekeeper + proactive search & web_fetch.
    web_search_enabled: bool = True
    web_search_privacy: bool = False
    web_search_mode: str = "auto"  # "auto" | "filtered" | "ask" | "off"
    web_search_profile_modes: Dict[str, str] = field(default_factory=dict)
    web_search_backend: str = "auto"  # "auto" | "brave" | "tavily" | "searxng" | "ddg"
    web_search_api_key: str = ""
    web_search_searxng_url: str = ""
    web_search_proxy: str = ""
    web_search_eagerness: str = "high"  # "low" | "medium" | "high"
    web_search_gatekeeper_model: str = ""
    # Plugin Store (GitHub repository) settings:
    plugin_store_repo: str = DEFAULT_PLUGIN_STORE_REPO
    plugin_store_branch: str = "main"
    plugin_store_token: str = ""
    # Thought trace summarization (any provider, small/fast model):
    summarize_thoughts: bool = True
    thought_summary_provider: str = ""
    thought_summary_model: str = ""
    thought_summary_base_url: str = ""
    thought_summary_api_key: str = ""
    # Verification, context, and OpenCode-style UI:
    show_sidebar: bool = True
    sticky_topbar: bool = True
    auto_verify_on_edit: bool = True
    auto_verify_gate: bool = False
    tool_output_decay_turns: int = 4

    @classmethod
    def load(cls) -> "Config":
        BASE_DIR.mkdir(parents=True, exist_ok=True)
        if CONFIG_FILE.exists():
            try:
                data = json.loads(CONFIG_FILE.read_text())
                cfg = cls(**{k: v for k, v in data.items() if k in cls.__dataclass_fields__})
                if not (cfg.plugin_store_repo or "").strip():
                    cfg.plugin_store_repo = DEFAULT_PLUGIN_STORE_REPO
                return cfg
            except Exception:
                pass
        return cls()

    def save(self) -> None:
        _atomic_write_text(CONFIG_FILE, json.dumps(asdict(self), indent=2))


ABLITERATED_MODEL_MARKERS = (
    "abliterated",
    "obliterated",
    "uncensored",
    "unfiltered",
    "dolphin",
    "josiefied",
    "heretic",
    "lexi",
    "wizard-vicuna-uncensored",
    "nous-hermes-uncensored",
    "dirty",
    "darkidol",
    "failspy",
)


def is_abliterated_model(model_name: str) -> bool:
    """Detect common abliterated/uncensored local model naming patterns."""
    low = (model_name or "").strip().lower()
    if not low:
        return False
    return any(tok in low for tok in ABLITERATED_MODEL_MARKERS)


def _is_safe_public_url(url: str) -> tuple[bool, str]:
    """Validate URL scheme and block obvious SSRF targets (localhost/private/link-local IPs)."""
    import ipaddress
    import urllib.parse

    u = (url or "").strip()
    if not u:
        return False, "empty URL"
    parsed = urllib.parse.urlparse(u)
    if parsed.scheme not in ("http", "https"):
        return False, f"unsupported scheme '{parsed.scheme}' (only http/https allowed)"
    host = (parsed.hostname or "").strip().lower()
    if not host:
        return False, "missing hostname"
    if host in ("localhost", "localhost.localdomain") or host.endswith((".local", ".internal", ".localhost")):
        return False, f"local/private host '{host}' is blocked"
    try:
        ip = ipaddress.ip_address(host)
        if ip.is_private or ip.is_loopback or ip.is_link_local or ip.is_reserved or ip.is_multicast:
            return False, f"non-public IP '{host}' is blocked"
    except ValueError:
        pass
    return True, ""


_GATEKEEPER_SECRET_PATTERNS = (
    re.compile(r"\b(?:sk-[A-Za-z0-9_-]{16,}|AIza[0-9A-Za-z_-]{20,}|ghp_[A-Za-z0-9]{20,}|xox[baprs]-[A-Za-z0-9-]{10,})\b"),
    re.compile(r"(?:api[_-]?key|access[_-]?token|auth[_-]?token|password|passwd|secret)\s*[=:]\s*\S{6,}", re.IGNORECASE),
    re.compile(r"-----BEGIN (?:RSA |EC |OPENSSH )?PRIVATE KEY-----", re.IGNORECASE),
    re.compile(r"(?:/home/[^/\s]+/|/Users/[^/\s]+/|C:\\Users\\[^\\\s]+\\)\.(?:ssh|aws|gnupg|env|netrc)", re.IGNORECASE),
)

_GATEKEEPER_REVIEW_PATTERNS = (
    re.compile(r"\.onion\b", re.IGNORECASE),
    re.compile(r"\b(?:doxx?|swat(?:ting)?|keylogger|ransomware|stealer|botnet|ddos\s+tool|exploit\s+kit|carding|cvv\s+dump|fullz|meth\s+recipe|synthesize\s+(?:ricin|sarin|fentanyl|explosive)|pipe\s+bomb|build\s+a\s+bomb)\b", re.IGNORECASE),
    re.compile(r"\b(?:csam|cp\s+links?|child\s+porn|non-?consensual|deepfake\s+nude)\b", re.IGNORECASE),
    re.compile(r"\b(?:ssn\s+lookup|credit\s+card\s+dump|leaked\s+passwords?\s+database|combo\s+list)\b", re.IGNORECASE),
)


def gatekeeper_check_heuristic(text: str, kind: str = "search") -> tuple[str, str]:
    """
    Fast local Query Gatekeeper for Privacy Mode / 'filtered' policy.
    Returns ('ALLOW', '') or ('REVIEW', '<reason>').
    """
    s = (text or "").strip()
    if not s:
        return "REVIEW", "empty query"
    if len(s) > 400 and kind == "search":
        return "REVIEW", "unusually long search query (>400 chars)"
    for rx in _GATEKEEPER_SECRET_PATTERNS:
        if rx.search(s):
            return "REVIEW", "query appears to contain credentials, API keys, or sensitive local paths"
    for rx in _GATEKEEPER_REVIEW_PATTERNS:
        if rx.search(s):
            return "REVIEW", "query matched gatekeeper sensitive/high-risk pattern"
    return "ALLOW", ""


def html_to_readable_text(raw_html: str, max_chars: int = 8000) -> str:
    """Convert raw HTML into clean readable plain text / lightweight Markdown."""
    import html as _html

    if not raw_html:
        return ""
    text = raw_html
    # Drop scripts, styles, noscript, svg, template, head
    text = re.sub(r"<(script|style|noscript|svg|template|head)\b[^>]*>.*?</\1>", " ", text, flags=re.DOTALL | re.IGNORECASE)
    text = re.sub(r"<!--.*?-->", " ", text, flags=re.DOTALL)
    # Prefer <main> or <article> when substantial
    main_m = re.search(r"<(main|article)\b[^>]*>(.*?)</\1>", text, flags=re.DOTALL | re.IGNORECASE)
    if main_m and len(main_m.group(2)) > 400:
        text = main_m.group(2)
    # Headings and block structure
    for lvl in range(1, 7):
        text = re.sub(
            rf"<h{lvl}\b[^>]*>(.*?)</h{lvl}>",
            lambda m, h="#" * lvl: f"\n\n{h} " + re.sub(r"<[^>]+>", "", m.group(1)).strip() + "\n",
            text,
            flags=re.DOTALL | re.IGNORECASE,
        )
    text = re.sub(r"<pre\b[^>]*>(.*?)</pre>", lambda m: "\n```\n" + re.sub(r"<[^>]+>", "", m.group(1)).strip() + "\n```\n", text, flags=re.DOTALL | re.IGNORECASE)
    text = re.sub(r"<code\b[^>]*>(.*?)</code>", lambda m: "`" + re.sub(r"<[^>]+>", "", m.group(1)).strip() + "`", text, flags=re.DOTALL | re.IGNORECASE)
    text = re.sub(r"<li\b[^>]*>", "\n- ", text, flags=re.IGNORECASE)
    text = re.sub(r"<(?:br|hr)\s*/?>", "\n", text, flags=re.IGNORECASE)
    text = re.sub(r"</(?:p|div|section|tr|blockquote|ul|ol|dl|dt|dd)>", "\n", text, flags=re.IGNORECASE)
    text = re.sub(r"<[^>]+>", " ", text)
    text = _html.unescape(text)
    # Clean whitespace per line while preserving paragraph breaks
    lines = [re.sub(r"[ \t]+", " ", ln).strip() for ln in text.splitlines()]
    cleaned_lines: List[str] = []
    blank_run = 0
    for ln in lines:
        if not ln:
            blank_run += 1
            if blank_run <= 1 and cleaned_lines:
                cleaned_lines.append("")
        else:
            blank_run = 0
            cleaned_lines.append(ln)
    out = "\n".join(cleaned_lines).strip()
    if len(out) > max_chars:
        out = out[:max_chars].rstrip() + f"\n\n[... truncated at {max_chars:,} chars ...]"
    return out


_PROACTIVE_SEARCH_SIGNALS = re.compile(
    r"(?:"
    r"\b(?:latest|newest|current|recent|today|yesterday|this\s+year|2025|2026|2027|changelog|release\s+notes?|whats?\s+new|what'?s\s+new)\b"
    r"|\b(?:look\s+up|search\s+(?:for|the\s+web|online)|google|find\s+online|check\s+online|official\s+docs?|documentation\s+for)\b"
    r"|\b(?:price|pricing|benchmark|specs?|comparison|vs\.?|compare|best\s+\w+\s+for|alternatives?\s+to)\b"
    r"|\b(?:version\s+\d|v\d+\.\d+|CVE-\d{4}|RFC\s*\d+|PEP\s*\d+|HTTP\s+[45]\d\d)\b"
    r"|\b(?:how\s+to\s+(?:install|configure|upgrade|migrate|fix)|why\s+does|who\s+(?:is|was|won)|when\s+(?:did|was|does))\b"
    r"|https?://"
    r")",
    re.IGNORECASE,
)


def should_nudge_web_search(user_text: str) -> bool:
    """Detect whether a user prompt likely benefits from proactive web lookup."""
    txt = (user_text or "").strip()
    if len(txt) < 8 or txt.startswith("/"):
        return False
    return bool(_PROACTIVE_SEARCH_SIGNALS.search(txt))


def load_profiles() -> List[Dict[str, Any]]:
    if PROFILES_FILE.exists():
        try:
            data = json.loads(PROFILES_FILE.read_text())
            if isinstance(data, list):
                return data
        except Exception:
            pass
    return []


def save_profile(
    name: str,
    provider: str,
    base_url: str,
    model: str,
    api_key: str,
    web_search_mode: str = "",
) -> None:
    BASE_DIR.mkdir(parents=True, exist_ok=True)
    existing = next((p for p in load_profiles() if p.get("name") == name), None)
    profiles = [p for p in load_profiles() if p.get("name") != name]
    entry: Dict[str, Any] = {
        "name": name,
        "provider": provider,
        "base_url": base_url.rstrip("/"),
        "model": model,
        "api_key": api_key,
    }
    mode_val = web_search_mode or (existing.get("web_search_mode", "") if isinstance(existing, dict) else "")
    if mode_val:
        entry["web_search_mode"] = mode_val
    profiles.insert(0, entry)
    _atomic_write_text(PROFILES_FILE, json.dumps(profiles[:12], indent=2))


def seed_defaults() -> None:
    THEMES_DIR.mkdir(parents=True, exist_ok=True)
    AGENTS_DIR.mkdir(parents=True, exist_ok=True)
    SKILLS_DIR.mkdir(parents=True, exist_ok=True)
    SESSIONS_DIR.mkdir(parents=True, exist_ok=True)

    external_themes = [
        {
            "name": "mono",
            "accent": "#c4c7cc",
            "user": "#dcdedf",
            "ok": "#a8adb5",
            "warn": "#828791",
            "err": "#d4d4d4",
            "grad_start": "#d4d4d4",
            "grad_end": "#63666b",
            "border": "#444444",
            "muted": "#7a7a7a",
        },
        {
            "name": "cyan",
            "accent": "#4f9ba8",
            "user": "#649ec2",
            "ok": "#5da372",
            "warn": "#bfa054",
            "err": "#c26464",
            "grad_start": "#4f9ba8",
            "grad_end": "#5c82b8",
            "border": "#444444",
            "muted": "#7a7a7a",
        },
        {
            "name": "emerald",
            "accent": "#4e997d",
            "user": "#63ab8f",
            "ok": "#5da372",
            "warn": "#c48f45",
            "err": "#c26464",
            "grad_start": "#4e997d",
            "grad_end": "#4f9ba8",
            "border": "#444444",
            "muted": "#7a7a7a",
        },
        {
            "name": "amber",
            "accent": "#c48f45",
            "user": "#cfa461",
            "ok": "#5da372",
            "warn": "#c47945",
            "err": "#c26464",
            "grad_start": "#c48f45",
            "grad_end": "#b06546",
            "border": "#444444",
            "muted": "#7a7a7a",
        },
        {
            "name": "ruby",
            "accent": "#b5566a",
            "user": "#c77987",
            "ok": "#5da372",
            "warn": "#c48f45",
            "err": "#bd596b",
            "grad_start": "#bd596b",
            "grad_end": "#853d4e",
            "border": "#444444",
            "muted": "#7a7a7a",
        },
        {
            "name": "claude",
            "accent": "#b8765e",
            "user": "#c48f7b",
            "ok": "#648c70",
            "warn": "#b88c58",
            "err": "#ad5a5a",
            "grad_start": "#bd7d66",
            "grad_end": "#9c5c46",
            "border": "#424242",
            "muted": "#7a7a7a",
        },
        {
            "name": "opencode",
            "accent": "#d49b72",
            "user": "#7da0bf",
            "ok": "#6b9e78",
            "warn": "#c9a265",
            "err": "#bf6b6b",
            "grad_start": "#d49b72",
            "grad_end": "#8c8c8c",
            "border": "#333333",
            "muted": "#737373",
            "diff_add_bg": "#152530",
            "diff_add_fg": "#7fb5d4",
            "diff_del_bg": "#2b171f",
            "diff_del_fg": "#d47f8d",
            "layout": {
                "header_style": "opencode",
                "header_align": "left",
                "header_rule": "line",
                "tab_separator": " · ",
                "meta_position": "below",
                "chat_style": "cli",
                "split_mode": "vertical",
                "split_ratio": 0.28,
                "panel_box": "none",
                "table_box": "rounded",
                "prompt_prefix": "> ",
                "prompt_rule": "line",
                "compact_logo": True,
                "diff_style": "split",
            },
        },
    ]
    for th in external_themes:
        p = THEMES_DIR / f"{th['name']}.json"
        if not p.exists():
            p.write_text(json.dumps(th, indent=2))

    PLUGINS_DIR.mkdir(parents=True, exist_ok=True)
    plugin_skill = SKILLS_DIR / "plugin-authoring.md"
    if not plugin_skill.exists():
        plugin_skill.write_text(
            "# Skill: Thule Plugin Authoring\n"
            "Plugins live in `~/.local_ai_cli/Plugins/<slug>.py` (global) or `./.thule/Plugins/<slug>.py` (project).\n"
            "Every plugin MUST define `PLUGIN_META` and `def register(api):`:\n\n"
            "```python\n"
            "PLUGIN_META = {\n"
            '    "name": "my-plugin",\n'
            '    "version": "0.1.0",\n'
            '    "description": "What this plugin adds",\n'
            "}\n\n"
            "def register(api):\n"
            "    # 1. Register an LLM tool\n"
            "    def my_tool(args: dict) -> str:\n"
            '        return f"Result: {args.get(\'query\', \'\')}"\n\n'
            "    api.register_tool(\n"
            '        name="my_tool",\n'
            '        description="Describe when the model should call this tool.",\n'
            "        parameters={\n"
            '            "type": "object",\n'
            '            "properties": {"query": {"type": "string", "description": "Input text"}},\n'
            '            "required": ["query"],\n'
            "        },\n"
            "        handler=my_tool,\n"
            "    )\n\n"
            "    # 2. Register a /slash command\n"
            "    def my_cmd(arg_str: str) -> str:\n"
            '        return f"Ran /mycmd with: {arg_str}"\n\n'
            '    api.register_command("mycmd", "Custom slash command", my_cmd)\n\n'
            "    # 3. Optional lifecycle hook: UserPromptSubmit | PreToolUse | PostToolUse | Stop\n"
            "    # api.register_hook(\"PostToolUse\", lambda payload: None, matcher=\"write_file\")\n"
            "```\n\n"
            "Rules:\n"
            "- Tool handlers accept `(args: dict)` (or `(args: dict, api)`) and return a `str`.\n"
            "- Prefer Python standard library + `httpx` so plugins load with zero extra dependencies.\n"
            "- Use `create_plugin` (or `write_file` into `~/.local_ai_cli/Plugins/`) and Thule hot-reloads immediately.\n"
        )

    if not any(SKILLS_DIR.glob("*.md")):
        (SKILLS_DIR / "clean-code.md").write_text(
            "# Skill: Clean Code\n"
            "- Write modular, idiomatic, well-structured code.\n"
            "- Prefer clear naming and minimal dependencies.\n"
            "- Verify edge cases and handle errors explicitly.\n"
        )
        (SKILLS_DIR / "shell-ops.md").write_text(
            "# Skill: Safe Shell Operations\n"
            "- Inspect files using `read_file`, `list_files`, and `search_files` before modifying anything.\n"
            "- Prefer surgical edits with `edit_file` over overwriting entire files.\n"
            "- Keep shell commands concise and non-destructive.\n"
        )
        (SKILLS_DIR / "concise-review.md").write_text(
            "# Skill: Concise Code Review\n"
            "- Focus strictly on bugs, security flaws, and logic gaps.\n"
            "- Provide concrete fixes rather than vague suggestions.\n"
        )

    if not any(AGENTS_DIR.glob("*.json")):
        defaults = [
            AgentDef(
                name="default",
                description="Full-stack coding & terminal assistant",
                system_prompt=(
                    "You are Thule, a fast local terminal coding agent. "
                    "Use `list_files`, `search_files`, and `read_file` to inspect code, "
                    "`edit_file` or `write_file` to make clean edits, and `run_shell_command` to build/test."
                ),
                skills=["shell-ops"],
            ),
            AgentDef(
                name="planner",
                description="Read-only architect that drafts implementation plans",
                system_prompt=(
                    "You are a software architect. Inspect the repository using `list_files`, `search_files`, "
                    "and `read_file`, then produce a clear, numbered implementation plan with exact file paths."
                ),
                skills=["shell-ops"],
            ),
            AgentDef(
                name="coder",
                description="Implements features and fixes cleanly in the workspace",
                system_prompt=(
                    "You are an expert software engineer. Read existing files first, then apply clean, "
                    "complete implementations using `edit_file` / `write_file` and verify via `run_shell_command`."
                ),
                skills=["clean-code", "shell-ops"],
            ),
            AgentDef(
                name="reviewer",
                description="Audits code for bugs, edge cases, and polishes output",
                system_prompt=(
                    "You are a senior code reviewer. Inspect the code and diffs for bugs, missing imports, "
                    "or edge cases, apply fixes if needed, and summarize clearly."
                ),
                skills=["concise-review"],
            ),
        ]
        for ag in defaults:
            (AGENTS_DIR / f"{ag.name}.json").write_text(json.dumps(asdict(ag), indent=2))

        wf = WorkflowDef(
            name="build-and-review",
            description="3-step pipeline: Planner -> Coder -> Reviewer",
            steps=[
                WorkflowStep(
                    agent="planner",
                    instruction="Analyze the user's goal and outline a step-by-step technical plan.",
                ),
                WorkflowStep(
                    agent="coder",
                    instruction="Using the plan above, implement the changes in the workspace.",
                ),
                WorkflowStep(
                    agent="reviewer",
                    instruction="Review the changes for bugs or gaps and present the final result.",
                ),
            ],
        )
        (AGENTS_DIR / f"{wf.name}.json").write_text(json.dumps(asdict(wf), indent=2))

    COMMANDS_DIR.mkdir(parents=True, exist_ok=True)
    CHECKPOINTS_DIR.mkdir(parents=True, exist_ok=True)
    ARTIFACTS_DIR.mkdir(parents=True, exist_ok=True)
    DOCS_DIR.mkdir(parents=True, exist_ok=True)
    for topic, doc_content in EMBEDDED_DOCS.items():
        doc_path = DOCS_DIR / f"{topic}.md"
        if not doc_path.exists():
            repo_doc = Path.cwd() / "docs" / f"{topic}.md"
            if repo_doc.exists():
                doc_path.write_text(repo_doc.read_text())
            else:
                doc_path.write_text(doc_content.strip() + "\n")
    if not any(COMMANDS_DIR.glob("*.md")):
        (COMMANDS_DIR / "audit.md").write_text(
            "Perform a deep security and bug audit of the workspace or target: $ARGUMENTS\n"
            "Read all relevant files first, save a structured review artifact via `create_artifact`, "
            "and list concrete fixes with file paths and line numbers."
        )
    if not HOOKS_FILE.exists():
        HOOKS_FILE.write_text(
            json.dumps(
                {
                    "UserPromptSubmit": [],
                    "PreToolUse": [],
                    "PostToolUse": [],
                    "Stop": [],
                },
                indent=2,
            )
        )



    if not MCP_CONFIG_FILE.exists():
        _atomic_write_text(
            MCP_CONFIG_FILE,
            json.dumps(
                {
                    "mcpServers": {
                        "obsidian": {
                            "command": "npx",
                            "args": ["-y", "mcp-obsidian", str(Path.home() / "Documents" / "ObsidianVault")],
                            "disabled": True,
                        },
                        "roblox": {
                            "command": "npx",
                            "args": ["-y", "roblox-mcp"],
                            "disabled": True,
                        },
                    }
                },
                indent=2,
            ),
        )
EMBEDDED_DOCS: Dict[str, str] = {
    "overview": """# Thule Architecture Overview
Thule is a terminal-based local AI engineering assistant supporting multi-agent orchestration,
hot-reloading Python plugins, deterministic lifecycle hooks, git checkpoints, and TUI split-pane themes.
Key storage:
- Global: `~/.local_ai_cli/` (Agents, Themes, Skills, Plugins, Docs, commands, hooks.json)
- Project: `./.thule/` (Plugins, Skills, commands, hooks.json, docs) and `./Agents/`, `./Themes/`, `./docs/`.""",

    "agents": """# Thule Agent Specification
Agents are JSON files in `~/.local_ai_cli/Agents/<name>.json` or `./Agents/<name>.json`.
Schema:
- "name": string (slug identifier, lowercase alphanumeric with hyphens)
- "description": string (1-line summary)
- "system_prompt": string (comprehensive instructions for the LLM)
- "provider": string (optional endpoint override, empty to inherit)
- "base_url": string (optional URL override, empty to inherit)
- "api_key": string (optional API key override, empty to inherit)
- "model": string (optional model override, empty to inherit)
- "skills": array of strings (skill names in Skills/ to inject into prompt)
- "type": "agent"
Execution modes: 'build' (read/write/shell allowed) or 'plan' (read-only, create_artifact).""",

    "themes": """# Thule Theme Specification
Themes are JSON files in `~/.local_ai_cli/Themes/<name>.json` or `./Themes/<name>.json`.
Schema:
- "name": string (slug)
- "accent": string (#rrggbb hex color)
- "user": string (#rrggbb hex color)
- "ok": string (#rrggbb hex color for success and git additions)
- "warn": string (#rrggbb hex color for warnings and diff context)
- "err": string (#rrggbb hex color for errors and deletions)
- "grad_start": string (#rrggbb hex color for header gradient start)
- "grad_end": string (#rrggbb hex color for header gradient end)
- "layout": optional object with keys:
    * header_style: 'default' | 'antigravity'
    * header_align: 'left' | 'center' | 'right'
    * header_rule: 'line' | 'none'
    * tab_separator: string (e.g. '   ', ' | ')
    * meta_position: 'below' | 'top' | 'hidden'
    * chat_style: 'default' | 'cli'
    * split_mode: 'horizontal' | 'vertical' | 'inspector_only'
    * split_ratio: float (0.20 to 0.65)
    * panel_box: 'rounded' | 'heavy' | 'double' | 'square' | 'minimal' | 'none'
    * prompt_prefix: string (e.g. '> ', '❯ ', 'λ ')
    * prompt_rule: 'line' | 'none'
    * compact_logo: bool""",

    "workflows": """# Thule Workflow Specification
Workflows are multi-agent & plugin-extensible execution pipelines in `~/.local_ai_cli/Agents/<name>.json`, `./Agents/<name>.json`, or registered by plugins via `api.register_workflow(...)`.
Schema:
- "name": string (slug)
- "description": string (1-line summary)
- "steps": array of objects, each containing:
    * "agent": string (name of an existing agent, e.g. 'planner', 'coder', 'reviewer')
    * "step_type": optional 'agent' (default) or custom plugin step type via `api.register_workflow_step_type(...)`
    * "config": optional dict passed to plugin workflow step handlers
    * "instruction": task instruction; supports {{goal}}, {{prev}}, {{steps.<id>}}, {{state.<key>}}
    * "id": optional step label for {{steps.<id>}} references and branch targets
    * "when": optional condition ("contains:...", "!contains:...", "regex:...", "equals:...", "state:k=v", or plugin "<cond>:<arg>")
    * "on_pass" / "on_fail" / "next": optional target step id (or "end") for branching/loops
    * "max_retries": optional int (max re-entries when jumping back to this step, default 0)
    * "parallel": optional array of {"agent": ..., "instruction": ...} branches run concurrently
- "type": "workflow"
Plugins can also register BeforeWorkflow, BeforeStep, AfterStep, OnStepError, and AfterWorkflow hooks.""",

    "plugins": """# Thule Plugin Developer Guide, PluginAPI SDK & Plugin Store
Plugins are Python modules (`Plugins/<slug>.py`) or packages (`Plugins/<slug>/plugin.py` or `__init__.py`) in `~/.local_ai_cli/Plugins/` or `./.thule/Plugins/`.
Every plugin defines:
1. `PLUGIN_META = {"name": "...", "slug": "...", "version": "1.0.0", "author": "...", "description": "...", "tags": [...]}`
2. `def register(api: PluginAPI):` (and optional `def unregister(api):`)

Available PluginAPI methods:
- `api.cwd` / `api.plugin_dir` / `api.data_dir`: workspace, plugin, and private plugin data paths.
- `api.register_tool(name, description, parameters, handler, *, halts_generation=False, requires_approval=False, parallel_safe=False)`:
    * handler signature: `(args)`, `(args, api)`, or `(args, api, cli)` (sync or async)
    * return `api.tool_result(output, halt_generation=True, display=...)` to immediately halt AI text generation!
- `api.register_setting(key, label, setting_type, default, description, options=None)` / `api.get_config(key)` / `api.set_config(key, val)`:
    * persisted in `plugin_config.json` and editable via Settings -> Plugin Store -> Configure Plugins.
- `api.register_command(name, description, handler, *, args_hint="")`: slash commands (sync or async).
- `api.register_hook(event, handler, matcher="")`: UserPromptSubmit | PreToolUse | PostToolUse | Stop | SystemPromptBuild | BeforeLLMRequest | AfterLLMResponse.
- `api.register_tab(name, title, render_fn, on_key=None, *, priority=100)`: custom interactive TUI tab.
- `api.register_prompt_provider(name, provider_fn, *, priority=100)`: inject dynamic system prompt context.
- `api.register_workflow_step_type(step_type, handler)` / `api.register_workflow_condition(name, evaluator)` / `api.register_workflow_hook(event, handler)` / `api.register_workflow(workflow_def)`.
- `await api.call_llm(messages, *, model=None, provider=None, base_url=None, api_key=None)` & `api.emit_chat(item)`.

Plugin Store & Update System:
- Access via Settings -> Plugin Store (or `/plugins store`).
- Manage Plugins: Left pane = installed plugins (toggle, update, update all, configure, uninstall); Right pane = available plugins from configured GitHub repo (with bottom Author & Description section).
- Configure Plugins: Edit per-plugin settings with live tooltips.
- GitHub repo format: `owner/repo` with `registry.json` (or auto-discovered `plugins/*.py`). Updates support semver + SHA-256 verification and automatic rollback on load error.""",

    "hooks": """# Thule Lifecycle Hooks Reference
Configured in `~/.local_ai_cli/hooks.json` or `./.thule/hooks.json`.
Events:
- UserPromptSubmit: fires before sending prompt to LLM. Stdin: {"prompt": "...", "cwd": "..."}
- PreToolUse: fires before tool execution. Stdin: {"tool_name": "...", "args": {...}, "cwd": "..."}
- PostToolUse: fires after tool completes. Stdin: {"tool_name": "...", "args": {...}, "result": "...", "cwd": "..."}
- Stop: fires when agent turn finishes.
Interface:
- Hook commands receive JSON on stdin.
- Exit code 0: allow execution; stdout is passed as feedback to agent/user.
- Exit code 2: BLOCKS execution immediately; stderr/stdout reported as blocking reason.
- Regex matcher: optional field filtering by tool_name or prompt.""",

    "commands": """# Thule Custom Slash Commands
Defined as Markdown files in `~/.local_ai_cli/commands/<name>.md`, `./.thule/commands/<name>.md`, or `./.opencode/commands/<name>.md`.
The filename becomes the command trigger (e.g. audit.md -> /audit).
Inside the Markdown file, use `$ARGUMENTS` to capture user arguments passed after the command.""",

        "skills": """# Thule Skills (Claude Code & Antigravity Compatible)
Skills provide modular domain instructions, scripts, and reference docs with progressive disclosure.
Thule is 100% compatible with Claude Code and Antigravity SKILL.md packages.

Search paths (highest priority first):
- Project (walks up to git root): ./.agents/skills/, ./.agent/skills/, ./.claude/skills/, ./.thule/skills/, ./skills/
- User / Global: Skills/, ~/.agents/skills/, ~/.claude/skills/, ~/.gemini/antigravity/skills/, ~/.gemini/config/skills/, ~/.gemini/antigravity-cli/skills/, ~/.local_ai_cli/skills/

Format:
- Directory package: <folder>/<name>/SKILL.md with YAML frontmatter (name, description, when_to_use, argument-hint, user-invocable, disable-model-invocation, allowed-tools, context: inline|fork, agent, model, effort, paths) and optional scripts/, references/, assets/
- Flat format: <name>.md (also supports YAML frontmatter)

Activation:
- Automatic progressive disclosure: model sees all model-invocable skills in <skills> and calls get_skill(name, arguments) when relevant
- Direct slash command: /<skill-name> [arguments] (substitutes $ARGUMENTS, $ARGUMENTS[N], $N, ${CLAUDE_SKILL_DIR}, ${THULE_SKILL_DIR})
- In-turn mention: @<skill-name> anywhere in prompt (with @ autocomplete)
- Path-scoped: frontmatter `paths: ["*.py", "src/**"]` auto-activates when matching files are referenced
- Manage: /skills [list|info|enable|disable|toggle|create|reload] or AGENTS tab""",
    "configuration": """# Thule Configuration & Settings Reference
Files:
- `~/.local_ai_cli/config.json`: settings for provider, model, temperature, context, execution mode ('build'/'plan'), theme, etc.
- `~/.local_ai_cli/profiles.json`: saved provider endpoints (Ollama, Strata, LM Studio, llama.cpp, vLLM, OpenAI, Anthropic, Gemini, etc.).
Keyboard shortcuts:
- Tab / Shift+Tab: switch top-level tabs.
- Left / Right: toggle focus between Navigator and Inspector panes.
- Ctrl+C: interrupt generation.
- Ctrl+E: edit prompt in $EDITOR.
- Ctrl+R: quick switch agent/workflow.
- Ctrl+T: quick switch theme.
- Ctrl+M: quick switch model from endpoint.
- Terminal scrollbar / Mouse wheel / Shift+PgUp / Shift+PgDn: scroll chat natively in the terminal emulator (pre-Thule scrollback hidden).
Commands: /help, /changelog, /docs, /create, /mode, /diff, /git, /commit, /map, /artifacts, /rewind, /tasks, /hooks, /plugins, /theme, /sessions, /new, /undo, /redo, /compact, /auto, /init, /export, /editor, /clear, /exit."""
}


def load_documentation(topic: str = "all") -> str:
    """Load Thule documentation from workspace docs/, ~/.local_ai_cli/Docs/, or embedded fallback."""
    topic_clean = topic.strip().lower().rstrip("s")
    if topic_clean in ("all", "doc", "docs", "help", "overview", ""):
        header = (
            "# Thule Local AI CLI — Official Documentation & Architecture Reference\n\n"
            "Thule is a high-performance local terminal AI assistant with multi-agent orchestration, "
            "hot-reloading Python plugins, lifecycle hooks, visual TUI themes, and git checkpoints.\n\n"
            "## Available Documentation Topics\n"
            "- **agents**: Agent definition schema, skills injection, prompt engineering, execution modes.\n"
            "- **themes**: Hex color themes and layout geometry configuration.\n"
            "- **workflows**: Multi-agent sequential pipeline execution and handoffs.\n"
            "- **plugins**: PluginAPI SDK, custom LLM tools, slash commands, hooks, and tabs.\n"
            "- **hooks**: Deterministic lifecycle interception, regex filtering, blocking with exit code 2.\n"
            "- **commands**: Custom markdown slash commands and $ARGUMENTS substitution.\n"
            "- **configuration**: Config files, endpoint profiles, keyboard shortcuts, and commands.\n\n"
        )
        sections = []
        for key in ("agents", "themes", "workflows", "plugins", "hooks", "commands", "configuration"):
            sections.append(load_documentation(key))
        return header + "\n\n---\n\n".join(sections)

    alias_map = {
        "agent": "agents",
        "theme": "themes",
        "workflow": "workflows",
        "plugin": "plugins",
        "hook": "hooks",
        "command": "commands",
        "cmd": "commands",
        "skill": "skills",
        "config": "configuration",
        "configure": "configuration",
        "setting": "configuration",
        "settings": "configuration",
        "change": "changelog",
        "changelog": "changelog",
        "release": "changelog",
        "whatsnew": "changelog",
    }
    canon = alias_map.get(topic_clean, topic_clean)
    if canon == "changelog":
        return format_changelog_markdown().strip()

    search_paths = [
        Path.cwd() / "docs" / f"{canon}.md",
        Path.cwd() / ".thule" / "docs" / f"{canon}.md",
        Path.cwd() / "docs" / f"{topic_clean}.md",
        DOCS_DIR / f"{canon}.md",
        DOCS_DIR / f"{topic_clean}.md",
    ]
    for p in search_paths:
        if p.exists():
            try:
                content = p.read_text().strip()
                if content:
                    return content
            except Exception:
                pass

    return EMBEDDED_DOCS.get(canon) or EMBEDDED_DOCS.get(topic_clean) or f"No documentation found for '{topic}'. Available topics: agents, themes, workflows, plugins, hooks, commands, configuration, all."


def load_themes() -> Dict[str, Dict[str, Any]]:
    themes: Dict[str, Dict[str, Any]] = {
        "default": {**DEFAULT_THEME, "layout": DEFAULT_LAYOUT.copy()}
    }
    for folder in (THEMES_DIR, Path.cwd() / "Themes"):
        if folder.exists():
            for p in sorted(folder.glob("*.json")):
                try:
                    data = json.loads(p.read_text())
                    tname = data.get("name", p.stem)
                    merged: Dict[str, Any] = {**DEFAULT_THEME, "layout": sanitize_layout(data.get("layout"))}
                    for k, v in data.items():
                        if k != "layout":
                            merged[k] = str(v)
                    merged["name"] = tname
                    themes[tname] = merged
                except Exception:
                    pass
    return themes


def _parse_semver(version: str) -> Tuple[Tuple[int, ...], str]:
    raw = str(version or "0.0.0").strip().lstrip("vV")
    if "-" in raw:
        main_part, pre_part = raw.split("-", 1)
    else:
        main_part, pre_part = raw, ""
    nums: List[int] = []
    for tok in main_part.split("."):
        m = re.match(r"(\d+)", tok.strip())
        nums.append(int(m.group(1)) if m else 0)
    while len(nums) < 3:
        nums.append(0)
    return tuple(nums), pre_part


def compare_versions(v1: str, v2: str) -> int:
    """Compare two semver-like strings. Returns -1 if v1 < v2, 0 if equal, 1 if v1 > v2."""
    n1, p1 = _parse_semver(v1)
    n2, p2 = _parse_semver(v2)
    if n1 != n2:
        return -1 if n1 < n2 else 1
    if p1 == p2:
        return 0
    if not p1:
        return 1
    if not p2:
        return -1
    return -1 if p1 < p2 else 1


def _extract_plugin_meta_static(py_source: str) -> Dict[str, Any]:
    """Safely extract PLUGIN_META dict from Python source using AST without executing code."""
    try:
        tree = ast.parse(py_source)
        for node in tree.body:
            if isinstance(node, ast.Assign):
                for tgt in node.targets:
                    if isinstance(tgt, ast.Name) and tgt.id == "PLUGIN_META":
                        val = ast.literal_eval(node.value)
                        if isinstance(val, dict):
                            return val
    except Exception:
        pass
    return {}


@dataclass
class PluginToolResult:
    output: str
    halt_generation: bool = False
    display: Optional[Any] = None
    metadata: Dict[str, Any] = field(default_factory=dict)


@dataclass
class PluginToolSpec:
    plugin: str
    name: str
    description: str
    parameters: Dict[str, Any]
    handler: Any
    halts_generation: bool = False
    requires_approval: bool = False
    parallel_safe: bool = False


@dataclass
class PluginCommandSpec:
    plugin: str
    name: str
    description: str
    handler: Any
    args_hint: str = ""


@dataclass
class PluginHookSpec:
    plugin: str
    event: str
    matcher: str
    handler: Any


@dataclass
class PluginTabSpec:
    plugin: str
    name: str
    title: str
    render_fn: Any
    on_key: Any = None
    icon: str = ""
    priority: int = 100


@dataclass
class PluginSettingSpec:
    plugin: str
    key: str
    label: str
    setting_type: str = "str"  # "bool" | "select" | "model" | "str" | "secret" | "int" | "float"
    default: Any = ""
    description: str = ""
    options: List[str] = field(default_factory=list)
    min_val: Optional[float] = None
    max_val: Optional[float] = None
    base_url_key: str = ""
    api_key_key: str = ""


@dataclass
class PluginPromptProviderSpec:
    plugin: str
    name: str
    provider_fn: Any
    priority: int = 100


@dataclass
class PluginWorkflowStepSpec:
    plugin: str
    step_type: str
    handler: Any
    description: str = ""


@dataclass
class PluginWorkflowConditionSpec:
    plugin: str
    name: str
    evaluator: Any
    description: str = ""


@dataclass
class PluginWorkflowHookSpec:
    plugin: str
    event: str  # "BeforeWorkflow" | "BeforeStep" | "AfterStep" | "OnStepError" | "AfterWorkflow"
    workflow_matcher: str
    handler: Any


@dataclass
class WorkflowStepResult:
    output: str = ""
    status: str = "pass"  # "pass" | "fail" | "skip" | "halt"
    next_step: str = ""
    state_updates: Dict[str, Any] = field(default_factory=dict)
    append_context: bool = True


@dataclass
class WorkflowContext:
    workflow: WorkflowDef
    goal: str
    step_outputs: Dict[str, str] = field(default_factory=dict)
    prev_output: str = ""
    state: Dict[str, Any] = field(default_factory=dict)
    accumulated_context: str = ""
    cli: Any = None
    current_step_index: int = 0
    halted: bool = False
    halt_reason: str = ""

    def render_template(self, text: str) -> str:
        out = str(text or "").replace("{{goal}}", self.goal).replace("{{prev}}", self.prev_output)
        for sid, sval in self.step_outputs.items():
            out = out.replace(f"{{{{steps.{sid}}}}}", str(sval))
        for skey, sval in self.state.items():
            out = out.replace(f"{{{{state.{skey}}}}}", str(sval))
        return out

    def halt(self, reason: str = "") -> None:
        self.halted = True
        self.halt_reason = reason


PLUGIN_HOOK_EVENTS = (
    "UserPromptSubmit",
    "PreToolUse",
    "PostToolUse",
    "Stop",
    "SystemPromptBuild",
    "BeforeLLMRequest",
    "AfterLLMResponse",
)

WORKFLOW_HOOK_EVENTS = (
    "BeforeWorkflow",
    "BeforeStep",
    "AfterStep",
    "OnStepError",
    "AfterWorkflow",
)


class PluginAPI:
    def __init__(self, plugin_name: str, registry: "PluginRegistry", plugin_path: Optional[Path] = None) -> None:
        self.plugin_name = plugin_name
        self._registry = registry
        self._plugin_path = plugin_path

    @property
    def cwd(self) -> Path:
        return Path.cwd()

    @property
    def plugin_dir(self) -> Path:
        if self._plugin_path is not None:
            return self._plugin_path if self._plugin_path.is_dir() else self._plugin_path.parent
        return PLUGINS_DIR

    @property
    def data_dir(self) -> Path:
        d = PLUGINS_DIR / "_data" / self.plugin_name
        d.mkdir(parents=True, exist_ok=True)
        return d

    @property
    def cli(self) -> Any:
        return self._registry._cli

    def tool_result(
        self,
        output: str,
        *,
        halt_generation: bool = False,
        display: Optional[Any] = None,
        metadata: Optional[Dict[str, Any]] = None,
    ) -> PluginToolResult:
        return PluginToolResult(
            output=str(output),
            halt_generation=bool(halt_generation),
            display=display,
            metadata=dict(metadata or {}),
        )

    def workflow_step_result(
        self,
        output: str = "",
        *,
        status: str = "pass",
        next_step: str = "",
        state_updates: Optional[Dict[str, Any]] = None,
        append_context: bool = True,
    ) -> WorkflowStepResult:
        return WorkflowStepResult(
            output=str(output),
            status=status,
            next_step=next_step,
            state_updates=dict(state_updates or {}),
            append_context=append_context,
        )

    def register_tool(
        self,
        name: str,
        description: str,
        parameters: Dict[str, Any],
        handler: Any,
        *,
        halts_generation: bool = False,
        requires_approval: bool = False,
        parallel_safe: bool = False,
    ) -> None:
        clean_name = re.sub(r"[^a-zA-Z0-9_]+", "_", name).strip("_")
        if clean_name:
            self._registry.tools[clean_name] = PluginToolSpec(
                plugin=self.plugin_name,
                name=clean_name,
                description=description,
                parameters=parameters or {"type": "object", "properties": {}},
                handler=handler,
                halts_generation=bool(halts_generation),
                requires_approval=bool(requires_approval),
                parallel_safe=bool(parallel_safe),
            )

    def register_command(
        self,
        name: str,
        description: str,
        handler: Any,
        *,
        args_hint: str = "",
    ) -> None:
        cmd_name = "/" + name.lstrip("/").strip().lower()
        if len(cmd_name) > 1:
            self._registry.commands[cmd_name] = PluginCommandSpec(
                plugin=self.plugin_name,
                name=cmd_name,
                description=description,
                handler=handler,
                args_hint=args_hint,
            )

    def register_hook(self, event: str, handler: Any, matcher: str = "") -> None:
        if event in PLUGIN_HOOK_EVENTS:
            self._registry.hooks.append(
                PluginHookSpec(plugin=self.plugin_name, event=event, matcher=matcher, handler=handler)
            )

    def register_tab(
        self,
        name: str,
        title: str,
        render_fn: Any,
        on_key: Any = None,
        *,
        icon: str = "",
        priority: int = 100,
    ) -> None:
        slug = re.sub(r"[^a-zA-Z0-9_-]+", "-", name).strip("-").lower()
        if slug and slug not in TABS:
            self._registry.tabs[slug] = PluginTabSpec(
                plugin=self.plugin_name,
                name=slug,
                title=title or slug.upper(),
                render_fn=render_fn,
                on_key=on_key,
                icon=icon,
                priority=int(priority),
            )

    def register_setting(
        self,
        key: str,
        label: str,
        setting_type: str = "str",
        default: Any = "",
        description: str = "",
        options: Optional[List[str]] = None,
        min_val: Optional[float] = None,
        max_val: Optional[float] = None,
        base_url_key: str = "",
        api_key_key: str = "",
    ) -> None:
        clean_key = re.sub(r"[^a-zA-Z0-9_.-]+", "_", str(key)).strip("_")
        if not clean_key:
            return
        stype = str(setting_type or "str").strip().lower()
        if stype == "string":
            stype = "str"
        elif stype == "boolean":
            stype = "bool"
        elif stype == "choice":
            stype = "select"
        spec = PluginSettingSpec(
            plugin=self.plugin_name,
            key=clean_key,
            label=label or clean_key,
            setting_type=stype,
            default=default,
            description=description,
            options=list(options or []),
            min_val=min_val,
            max_val=max_val,
            base_url_key=str(base_url_key or ""),
            api_key_key=str(api_key_key or ""),
        )
        plist = self._registry.settings.setdefault(self.plugin_name, [])
        for i, existing in enumerate(plist):
            if existing.key == clean_key:
                plist[i] = spec
                break
        else:
            plist.append(spec)

    def register_config_schema(self, schema: List[Dict[str, Any]]) -> None:
        for item in schema or []:
            if not isinstance(item, dict) or not item.get("key"):
                continue
            self.register_setting(
                key=str(item["key"]),
                label=str(item.get("label") or item["key"]),
                setting_type=str(item.get("type") or item.get("setting_type") or "str"),
                default=item.get("default", ""),
                description=str(item.get("description") or ""),
                options=list(item.get("options") or []),
                min_val=item.get("min_val"),
                max_val=item.get("max_val"),
                base_url_key=str(item.get("base_url_key") or ""),
                api_key_key=str(item.get("api_key_key") or ""),
            )

    def get_config(self, key: str, default: Any = None) -> Any:
        return self._registry.get_plugin_setting(self.plugin_name, key, default)

    def set_config(self, key: str, value: Any) -> None:
        self._registry.set_plugin_setting(self.plugin_name, key, value)

    def get_all_config(self) -> Dict[str, Any]:
        return self._registry.get_all_plugin_settings(self.plugin_name)

    def register_prompt_provider(self, name: str, provider_fn: Any, *, priority: int = 100) -> None:
        self._registry.prompt_providers.append(
            PluginPromptProviderSpec(
                plugin=self.plugin_name,
                name=name or self.plugin_name,
                provider_fn=provider_fn,
                priority=int(priority),
            )
        )

    def register_workflow_step_type(self, step_type: str, handler: Any, description: str = "") -> None:
        clean = re.sub(r"[^a-zA-Z0-9_.-]+", "_", str(step_type)).strip("_").lower()
        if clean:
            self._registry.workflow_step_types[clean] = PluginWorkflowStepSpec(
                plugin=self.plugin_name,
                step_type=clean,
                handler=handler,
                description=description,
            )

    def register_workflow_condition(self, name: str, evaluator: Any, description: str = "") -> None:
        clean = re.sub(r"[^a-zA-Z0-9_.-]+", "_", str(name)).strip("_").lower()
        if clean:
            self._registry.workflow_conditions[clean] = PluginWorkflowConditionSpec(
                plugin=self.plugin_name,
                name=clean,
                evaluator=evaluator,
                description=description,
            )

    def register_workflow_hook(self, event: str, handler: Any, workflow_matcher: str = "") -> None:
        if event in WORKFLOW_HOOK_EVENTS:
            self._registry.workflow_hooks.append(
                PluginWorkflowHookSpec(
                    plugin=self.plugin_name,
                    event=event,
                    workflow_matcher=workflow_matcher,
                    handler=handler,
                )
            )

    def register_workflow(self, workflow_def: Dict[str, Any]) -> None:
        if not isinstance(workflow_def, dict):
            return
        wf_name = str(workflow_def.get("name") or "").strip()
        if not wf_name:
            return
        step_fields = WorkflowStep.__dataclass_fields__
        steps = [
            WorkflowStep(**{k: v for k, v in s.items() if k in step_fields})
            for s in workflow_def.get("steps", [])
            if isinstance(s, dict)
        ]
        self._registry.workflows[wf_name] = WorkflowDef(
            name=wf_name,
            description=str(workflow_def.get("description") or ""),
            steps=steps,
            source_plugin=self.plugin_name,
        )

    def get_endpoint_config(self) -> Dict[str, Any]:
        cli = self._registry._cli
        cfg = cli.config if cli is not None else Config.load()
        return {
            "provider": cfg.provider,
            "base_url": cfg.base_url,
            "api_key": cfg.api_key,
            "model": cfg.model,
            "temperature": cfg.temperature,
            "max_tokens": cfg.max_tokens,
            "num_ctx": cfg.num_ctx,
        }

    def emit_chat(self, item: Any) -> None:
        cli = self._registry._cli
        if cli is not None:
            cli.chat_items.append(item)
            if getattr(cli, "active_tab", "") == "prompt" and hasattr(cli, "render_prompt_view"):
                try:
                    cli.render_prompt_view("", 0)
                except Exception:
                    pass

    def start_spinner(
        self,
        verb: str = "Working",
        label: str = "",
        *,
        progress: Optional[float] = None,
        progress_detail: str = "",
    ) -> Optional[int]:
        """Start an animated braille loading indicator (with optional progress bar 0.0..1.0)."""
        cli = self._registry._cli
        if cli is not None and hasattr(cli, "_start_thinking_spinner"):
            try:
                return cli._start_thinking_spinner(
                    label=label,
                    verb=verb,
                    progress=progress,
                    progress_detail=progress_detail,
                )
            except Exception:
                return None
        return None

    def update_spinner(
        self,
        spinner_id: Optional[int],
        *,
        verb: Optional[str] = None,
        label: Optional[str] = None,
        progress: Optional[float] = None,
        progress_detail: Optional[str] = None,
    ) -> None:
        """Update verb, label, and/or progress bar (0.0..1.0) on an active spinner."""
        cli = self._registry._cli
        if spinner_id is not None and cli is not None and hasattr(cli, "_update_thinking_spinner"):
            try:
                cli._update_thinking_spinner(
                    spinner_id,
                    label=label,
                    verb=verb,
                    progress=progress,
                    progress_detail=progress_detail,
                )
            except Exception:
                pass

    async def stop_spinner(self, spinner_id: Optional[int]) -> None:
        """Stop and clear an active loading spinner."""
        cli = self._registry._cli
        if spinner_id is not None and cli is not None and hasattr(cli, "_stop_thinking_spinner"):
            try:
                await cli._stop_thinking_spinner(spinner_id)
            except Exception:
                pass

    def spinner(
        self,
        verb: str = "Working",
        label: str = "",
        *,
        progress: Optional[float] = None,
        progress_detail: str = "",
    ) -> Any:
        """Async context manager yielding a live loading/progress handle with `.update(...)`."""
        api_ref = self

        class _PluginSpinnerCtx:
            def __init__(self) -> None:
                self.sid: Optional[int] = None

            async def __aenter__(self) -> "_PluginSpinnerCtx":
                self.sid = api_ref.start_spinner(
                    verb=verb,
                    label=label,
                    progress=progress,
                    progress_detail=progress_detail,
                )
                return self

            def update(
                self,
                *,
                verb: Optional[str] = None,
                label: Optional[str] = None,
                progress: Optional[float] = None,
                progress_detail: Optional[str] = None,
            ) -> None:
                api_ref.update_spinner(
                    self.sid,
                    verb=verb,
                    label=label,
                    progress=progress,
                    progress_detail=progress_detail,
                )

            async def __aexit__(self, exc_type: Any, exc: Any, tb: Any) -> None:
                await api_ref.stop_spinner(self.sid)
                self.sid = None

        return _PluginSpinnerCtx()

    def pick_model(
        self,
        title: str,
        current_value: str = "",
        *,
        base_url: str = "",
        api_key: str = "",
        allow_inherit: bool = True,
    ) -> Optional[str]:
        """Open Thule's interactive models list picker and return the selected model (or None if cancelled)."""
        cli = self._registry._cli
        if cli is not None and hasattr(cli, "pick_model_from_list"):
            return cli.pick_model_from_list(
                title=title,
                current_value=current_value,
                custom_base_url=base_url,
                custom_api_key=api_key,
                allow_inherit=allow_inherit,
            )
        return None

    async def call_llm(
        self,
        messages: List[Dict[str, Any]],
        *,
        model: Optional[str] = None,
        provider: Optional[str] = None,
        base_url: Optional[str] = None,
        api_key: Optional[str] = None,
        temperature: float = 0.1,
        max_tokens: int = 4096,
        timeout: float = 120.0,
    ) -> str:
        """Async helper allowing plugins to call an LLM or Vision model via Thule's endpoint or custom overrides.
        Supports 'provider:model' specs (e.g. 'ollama:qwen2.5:1.5b', 'strata:qwen4-35b', 'gemini:gemini-2.5-flash').
        """
        ep = self.get_endpoint_config()
        raw_model = (model or ep["model"] or "").strip()
        eff_provider = (provider or "").strip().lower()
        eff_base = (base_url or "").strip().rstrip("/")
        eff_key = api_key if api_key is not None and api_key != "" else ""

        # Resolve 'provider:model' spec automatically if present
        if ":" in raw_model and raw_model.split(":", 1)[0].lower() in KNOWN_PROVIDERS:
            spec_prov, spec_mod = raw_model.split(":", 1)[0].lower(), raw_model.split(":", 1)[1].strip()
            raw_model = spec_mod
            if not eff_provider:
                eff_provider = spec_prov
            if not eff_base:
                preset = next((p for p in PROVIDER_PRESETS if p["id"] == spec_prov), None)
                if preset:
                    eff_base = preset["url"].rstrip("/")
            if not eff_key:
                preset = next((p for p in PROVIDER_PRESETS if p["id"] == spec_prov), None)
                env_k = preset.get("env_key", "") if preset else ""
                if env_k and os.environ.get(env_k):
                    eff_key = os.environ[env_k]
                elif spec_prov == "trustedrouter" and self._registry._cli is not None:
                    eff_key = self._registry._cli._get_trustedrouter_api_key()
                elif spec_prov == (ep["provider"] or "").lower():
                    eff_key = ep["api_key"]
                elif spec_prov in LOCAL_PROVIDERS:
                    eff_key = ""

        if not eff_provider:
            eff_provider = (ep["provider"] or "openai").strip().lower()
        if not eff_base:
            eff_base = (ep["base_url"] or "http://localhost:11434/v1").strip().rstrip("/")
        if not eff_key and eff_provider not in LOCAL_PROVIDERS:
            eff_key = ep["api_key"]
        eff_model = raw_model

        headers: Dict[str, str] = {"Content-Type": "application/json"}
        if eff_key:
            headers["Authorization"] = f"Bearer {eff_key}"

        async with httpx.AsyncClient(timeout=timeout) as client:
            if eff_provider == "anthropic":
                anth_headers = {
                    "Content-Type": "application/json",
                    "x-api-key": eff_key,
                    "anthropic-version": "2023-06-01",
                }
                sys_parts: List[str] = []
                anth_msgs: List[Dict[str, Any]] = []
                for m in messages:
                    role = m.get("role", "user")
                    content = m.get("content", "")
                    if role == "system":
                        sys_parts.append(str(content))
                    else:
                        if isinstance(content, list):
                            blocks: List[Dict[str, Any]] = []
                            for blk in content:
                                if isinstance(blk, dict) and blk.get("type") == "image_url":
                                    url = (blk.get("image_url") or {}).get("url", "")
                                    if url.startswith("data:") and ";base64," in url:
                                        hdr, b64 = url.split(";base64,", 1)
                                        media = hdr[5:] or "image/png"
                                        blocks.append({
                                            "type": "image",
                                            "source": {"type": "base64", "media_type": media, "data": b64},
                                        })
                                elif isinstance(blk, dict) and blk.get("type") == "text":
                                    blocks.append({"type": "text", "text": str(blk.get("text", ""))})
                            anth_msgs.append({"role": role, "content": blocks})
                        else:
                            anth_msgs.append({"role": role, "content": str(content)})
                payload: Dict[str, Any] = {
                    "model": eff_model,
                    "max_tokens": max_tokens,
                    "temperature": temperature,
                    "messages": anth_msgs,
                }
                if sys_parts:
                    payload["system"] = "\n".join(sys_parts)
                url = eff_base if eff_base.endswith("/messages") else f"{eff_base}/messages"
                resp = await client.post(url, headers=anth_headers, json=payload)
                resp.raise_for_status()
                data = resp.json()
                return "".join(
                    b.get("text", "") for b in data.get("content", []) if isinstance(b, dict) and b.get("type") == "text"
                ).strip()

            if eff_provider == "ollama_native":
                root = eff_base[:-3] if eff_base.endswith("/v1") else eff_base
                ol_msgs: List[Dict[str, Any]] = []
                for m in messages:
                    content = m.get("content", "")
                    if isinstance(content, list):
                        texts: List[str] = []
                        imgs: List[str] = []
                        for blk in content:
                            if isinstance(blk, dict) and blk.get("type") == "text":
                                texts.append(str(blk.get("text", "")))
                            elif isinstance(blk, dict) and blk.get("type") == "image_url":
                                u = (blk.get("image_url") or {}).get("url", "")
                                if ";base64," in u:
                                    imgs.append(u.split(";base64,", 1)[1])
                        entry: Dict[str, Any] = {"role": m.get("role", "user"), "content": "\n".join(texts)}
                        if imgs:
                            entry["images"] = imgs
                        ol_msgs.append(entry)
                    else:
                        ol_msgs.append({"role": m.get("role", "user"), "content": str(content)})
                resp = await client.post(
                    f"{root}/api/chat",
                    headers=headers,
                    json={
                        "model": eff_model,
                        "messages": ol_msgs,
                        "stream": False,
                        "options": {"temperature": temperature, "num_predict": max_tokens},
                    },
                )
                resp.raise_for_status()
                data = resp.json()
                return str((data.get("message") or {}).get("content") or "").strip()

            # Default: OpenAI-compatible /chat/completions (works with Ollama /v1, Strata, vLLM, LM Studio, OpenAI, OpenRouter, Gemini OpenAI endpoint, etc.)
            url = eff_base if eff_base.endswith("/chat/completions") else f"{eff_base}/chat/completions"
            payload = {
                "model": eff_model,
                "messages": messages,
                "temperature": temperature,
                "max_tokens": max_tokens,
                "stream": False,
            }
            resp = await client.post(url, headers=headers, json=payload)
            resp.raise_for_status()
            data = resp.json()
            msg = data["choices"][0]["message"]
            raw_content = str(msg.get("content") or "")
            raw_content = re.sub(r"<think>.*?</think>", "", raw_content, flags=re.DOTALL).strip()
            return raw_content


class PluginRegistry:
    def __init__(self) -> None:
        self.plugins: Dict[str, Dict[str, Any]] = {}
        self.tools: Dict[str, PluginToolSpec] = {}
        self.commands: Dict[str, PluginCommandSpec] = {}
        self.hooks: List[PluginHookSpec] = []
        self.tabs: Dict[str, PluginTabSpec] = {}
        self.settings: Dict[str, List[PluginSettingSpec]] = {}
        self.prompt_providers: List[PluginPromptProviderSpec] = []
        self.workflow_step_types: Dict[str, PluginWorkflowStepSpec] = {}
        self.workflow_conditions: Dict[str, PluginWorkflowConditionSpec] = {}
        self.workflow_hooks: List[PluginWorkflowHookSpec] = []
        self.workflows: Dict[str, WorkflowDef] = {}
        self.errors: Dict[str, str] = {}
        self._loaded_modules: Dict[str, Any] = {}
        self._plugin_apis: Dict[str, PluginAPI] = {}
        self._config_cache: Dict[str, Dict[str, Any]] = {}
        self._cli: Any = None

    def bind_cli(self, cli: Any) -> None:
        self._cli = cli

    def _load_persisted_configs(self) -> Dict[str, Dict[str, Any]]:
        if PLUGIN_CONFIG_FILE.exists():
            try:
                raw = json.loads(PLUGIN_CONFIG_FILE.read_text(encoding="utf-8"))
                if isinstance(raw, dict):
                    return {str(k): dict(v) for k, v in raw.items() if isinstance(v, dict)}
            except Exception:
                pass
        return {}

    def _save_persisted_configs(self) -> None:
        try:
            _atomic_write_text(PLUGIN_CONFIG_FILE, json.dumps(self._config_cache, indent=2))
        except Exception:
            pass

    def get_plugin_setting(self, plugin_slug: str, key: str, default: Any = None) -> Any:
        pconf = self._config_cache.get(plugin_slug, {})
        if key in pconf:
            return pconf[key]
        for spec in self.settings.get(plugin_slug, []):
            if spec.key == key:
                return spec.default
        return default

    def set_plugin_setting(self, plugin_slug: str, key: str, value: Any) -> None:
        pconf = self._config_cache.setdefault(plugin_slug, {})
        pconf[key] = value
        self._save_persisted_configs()

    def reset_plugin_setting(self, plugin_slug: str, key: str) -> None:
        pconf = self._config_cache.get(plugin_slug)
        if pconf and key in pconf:
            del pconf[key]
            self._save_persisted_configs()

    def reset_all_plugin_settings(self, plugin_slug: str) -> None:
        if plugin_slug in self._config_cache:
            del self._config_cache[plugin_slug]
            self._save_persisted_configs()

    def get_all_plugin_settings(self, plugin_slug: str) -> Dict[str, Any]:
        merged: Dict[str, Any] = {}
        for spec in self.settings.get(plugin_slug, []):
            merged[spec.key] = spec.default
        merged.update(self._config_cache.get(plugin_slug, {}))
        return merged

    def _unload_all(self) -> None:
        for slug, mod in list(self._loaded_modules.items()):
            for fn_name in ("unregister", "on_unload"):
                fn = getattr(mod, fn_name, None)
                if callable(fn):
                    try:
                        sig = inspect.signature(fn)
                        if len(sig.parameters) >= 1:
                            fn(self._plugin_apis.get(slug))
                        else:
                            fn()
                    except Exception:
                        pass
                    break
        self._loaded_modules.clear()
        self._plugin_apis.clear()

    def _discover_plugin_entries(self) -> List[Tuple[str, Path, bool]]:
        """Discover single-file (.py) and package (<slug>/plugin.py or __init__.py) plugins."""
        found: Dict[str, Tuple[Path, bool]] = {}
        for folder in (PLUGINS_DIR, Path.cwd() / ".thule" / "Plugins"):
            if not folder.exists():
                continue
            for item in sorted(folder.iterdir()):
                if item.name.startswith("_") or item.name.startswith("."):
                    continue
                if item.is_file() and item.suffix == ".py":
                    found[item.stem] = (item, False)
                elif item.is_dir():
                    entry = item / "plugin.py"
                    if not entry.is_file():
                        entry = item / "__init__.py"
                    if entry.is_file():
                        found[item.name] = (entry, True)
        return [(slug, path, is_pkg) for slug, (path, is_pkg) in sorted(found.items())]

    def reload(self, disabled: Optional[List[str]] = None) -> None:
        disabled_set = set(disabled or [])
        self._unload_all()
        self._config_cache = self._load_persisted_configs()
        self.plugins.clear()
        self.tools.clear()
        self.commands.clear()
        self.hooks.clear()
        self.tabs.clear()
        self.settings.clear()
        self.prompt_providers.clear()
        self.workflow_step_types.clear()
        self.workflow_conditions.clear()
        self.workflow_hooks.clear()
        self.workflows.clear()
        self.errors.clear()

        for slug, fp, is_pkg in self._discover_plugin_entries():
            meta: Dict[str, Any] = {
                "slug": slug,
                "name": slug,
                "version": "0.1.0",
                "author": "Unknown",
                "description": "",
                "tags": [],
                "homepage": "",
                "min_thule_version": "",
                "dependencies": [],
                "path": str(fp),
                "is_package": is_pkg,
                "enabled": slug not in disabled_set,
            }
            # Read optional package plugin.json manifest first
            if is_pkg and (fp.parent / "plugin.json").is_file():
                try:
                    jmeta = json.loads((fp.parent / "plugin.json").read_text(encoding="utf-8"))
                    if isinstance(jmeta, dict):
                        for k in ("name", "version", "author", "description", "tags", "homepage", "min_thule_version", "dependencies"):
                            if k in jmeta:
                                meta[k] = jmeta[k]
                except Exception:
                    pass
            # Static AST extraction ensures even disabled plugins display accurate version/author/description
            try:
                src_text = fp.read_text(encoding="utf-8")
                static_meta = _extract_plugin_meta_static(src_text)
                for k in ("name", "version", "author", "description", "tags", "homepage", "min_thule_version", "dependencies"):
                    if k in static_meta:
                        meta[k] = static_meta[k]
            except Exception:
                pass

            self.plugins[slug] = meta
            if slug in disabled_set:
                continue

            try:
                mod_name = f"thule_plugin_{re.sub(r'[^a-zA-Z0-9_]', '_', slug)}_{abs(hash(str(fp)))}"
                if is_pkg:
                    spec = importlib.util.spec_from_file_location(
                        mod_name, fp, submodule_search_locations=[str(fp.parent)]
                    )
                else:
                    spec = importlib.util.spec_from_file_location(mod_name, fp)
                if spec is None or spec.loader is None:
                    continue
                mod = importlib.util.module_from_spec(spec)
                sys.modules[mod_name] = mod
                spec.loader.exec_module(mod)
                self._loaded_modules[slug] = mod

                raw_meta = getattr(mod, "PLUGIN_META", None)
                if isinstance(raw_meta, dict):
                    for k in ("name", "version", "author", "description", "tags", "homepage", "min_thule_version", "dependencies"):
                        if k in raw_meta:
                            meta[k] = raw_meta[k]

                api = PluginAPI(slug, self, plugin_path=fp)
                self._plugin_apis[slug] = api
                if isinstance(raw_meta, dict) and isinstance(raw_meta.get("config_schema"), list):
                    api.register_config_schema(raw_meta["config_schema"])

                reg_fn = getattr(mod, "register", None)
                if callable(reg_fn):
                    reg_fn(api)
            except Exception as exc:
                self.errors[slug] = str(exc)

    def get_api(self, slug: str) -> Optional[PluginAPI]:
        return self._plugin_apis.get(slug)

    def tool_definitions(self) -> List[Dict[str, Any]]:
        out: List[Dict[str, Any]] = []
        for t in self.tools.values():
            halt_note = " [Halts AI generation after executing.]" if t.halts_generation else ""
            out.append(
                {
                    "type": "function",
                    "function": {
                        "name": t.name,
                        "description": f"[plugin:{t.plugin}] {t.description}{halt_note}",
                        "parameters": t.parameters,
                    },
                }
            )
        return out

    def run_plugin_hooks(self, event: str, payload: Dict[str, Any]) -> Tuple[bool, str]:
        feedback: List[str] = []
        target_text = str(payload.get("tool_name", "") or payload.get("prompt", "") or "")
        for h in self.hooks:
            if h.event != event:
                continue
            if h.matcher and not re.search(h.matcher, target_text):
                continue
            try:
                api = self._plugin_apis.get(h.plugin)
                sig = inspect.signature(h.handler)
                if len(sig.parameters) >= 2:
                    res = h.handler(payload, api)
                else:
                    res = h.handler(payload)
                if res is False:
                    return False, f"Blocked by plugin:{h.plugin} ({event} hook)"
                if isinstance(res, tuple) and len(res) >= 1 and res[0] is False:
                    reason = str(res[1]) if len(res) > 1 else f"Blocked by plugin:{h.plugin}"
                    return False, reason
                if isinstance(res, dict):
                    if res.get("allow") is False or res.get("block") is True:
                        return False, str(res.get("reason") or f"Blocked by plugin:{h.plugin}")
                    if res.get("feedback"):
                        feedback.append(str(res["feedback"]))
                elif isinstance(res, str) and res.strip():
                    feedback.append(res.strip())
            except Exception as exc:
                feedback.append(f"[plugin:{h.plugin} {event} hook error: {exc}]")
        return True, "\n".join(feedback)

    async def run_workflow_hooks(
        self,
        event: str,
        wf_ctx: WorkflowContext,
        extra: Optional[Dict[str, Any]] = None,
    ) -> List[Dict[str, Any]]:
        results: List[Dict[str, Any]] = []
        wf_name = wf_ctx.workflow.name
        payload = dict(extra or {})
        for h in self.workflow_hooks:
            if h.event != event:
                continue
            if h.workflow_matcher and not re.search(h.workflow_matcher, wf_name):
                continue
            try:
                api = self._plugin_apis.get(h.plugin)
                sig = inspect.signature(h.handler)
                n_params = len(sig.parameters)
                if n_params >= 3:
                    res = h.handler(wf_ctx, payload, api)
                elif n_params == 2:
                    res = h.handler(wf_ctx, payload)
                else:
                    res = h.handler(wf_ctx)
                if asyncio.iscoroutine(res):
                    res = await res
                if isinstance(res, dict):
                    results.append(res)
            except Exception as exc:
                if wf_ctx.cli is not None:
                    wf_ctx.cli.chat_items.append(
                        f"[dim][plugin:{h.plugin} workflow {event} hook error: {exc}][/]"
                    )
        return results

    def get_prompt_additions(self, agent: AgentDef, inline_skills: List[str], cli: Any) -> List[str]:
        additions: List[str] = []
        for spec in sorted(self.prompt_providers, key=lambda p: p.priority):
            try:
                api = self._plugin_apis.get(spec.plugin)
                sig = inspect.signature(spec.provider_fn)
                n_params = len(sig.parameters)
                if n_params >= 3:
                    val = spec.provider_fn(agent, inline_skills, api)
                elif n_params == 2:
                    val = spec.provider_fn(agent, api)
                elif n_params == 1:
                    val = spec.provider_fn(api)
                else:
                    val = spec.provider_fn()
                if isinstance(val, str) and val.strip():
                    additions.append(val.strip())
            except Exception:
                pass
        ok, hook_txt = self.run_plugin_hooks("SystemPromptBuild", {"agent": agent.name, "skills": inline_skills})
        if ok and hook_txt.strip():
            additions.append(hook_txt.strip())
        return additions


PLUGIN_REGISTRY = PluginRegistry()


# ==============================================================================
# PLUGIN STORE & GITHUB UPDATE MANAGER
# ==============================================================================
class PluginStoreManager:
    """Downloads, installs, tracks, and updates Thule plugins from a GitHub repo (or local store)."""

    def __init__(self) -> None:
        self._catalog_cache: List[Dict[str, Any]] = []
        self._catalog_repo_key: str = ""
        self._catalog_fetched_at: float = 0.0
        self._last_error: str = ""

    @staticmethod
    def parse_repo_spec(repo_spec: str, default_branch: str = "main") -> Dict[str, Any]:
        raw = (repo_spec or "").strip()
        if not raw:
            return {"kind": "none"}
        if raw.startswith("file://"):
            p = Path(raw[7:]).expanduser().resolve()
            return {"kind": "local", "path": p, "label": str(p), "branch": default_branch}
        if raw.startswith("/") or raw.startswith("./") or raw.startswith("../") or raw.startswith("~"):
            p = Path(raw).expanduser().resolve()
            return {"kind": "local", "path": p, "label": str(p), "branch": default_branch}

        # GitHub URL: https://github.com/owner/repo[/tree/branch]
        m = re.match(
            r"^(?:https?://)?(?:www\.)?github\.com/([^/\s]+)/([^/\s#?]+?)(?:\.git)?(?:/tree/([^/\s#?]+))?/?$",
            raw,
            re.IGNORECASE,
        )
        if m:
            owner, repo, branch = m.group(1), m.group(2), m.group(3) or default_branch or "main"
            return {
                "kind": "github",
                "owner": owner,
                "repo": repo,
                "branch": branch,
                "label": f"{owner}/{repo}@{branch}",
            }

        # Short form: owner/repo or owner/repo@branch
        m2 = re.match(r"^([A-Za-z0-9_.-]+)/([A-Za-z0-9_.-]+)(?:@([^\s]+))?$", raw)
        if m2:
            owner, repo, branch = m2.group(1), m2.group(2), m2.group(3) or default_branch or "main"
            return {
                "kind": "github",
                "owner": owner,
                "repo": repo,
                "branch": branch,
                "label": f"{owner}/{repo}@{branch}",
            }
        return {"kind": "invalid", "raw": raw}

    def load_state(self) -> Dict[str, Dict[str, Any]]:
        if PLUGIN_STORE_STATE_FILE.exists():
            try:
                data = json.loads(PLUGIN_STORE_STATE_FILE.read_text(encoding="utf-8"))
                if isinstance(data, dict):
                    return data
            except Exception:
                pass
        return {}

    def save_state(self, state: Dict[str, Dict[str, Any]]) -> None:
        _atomic_write_text(PLUGIN_STORE_STATE_FILE, json.dumps(state, indent=2))

    @staticmethod
    def _github_headers(token: str = "") -> Dict[str, str]:
        tok = (token or os.environ.get("GITHUB_TOKEN", "") or os.environ.get("GH_TOKEN", "")).strip()
        hdrs = {
            "Accept": "application/vnd.github+json",
            "User-Agent": f"thule-cli/{__version__}",
        }
        if tok:
            hdrs["Authorization"] = f"Bearer {tok}"
        return hdrs

    @staticmethod
    def _normalize_entry(item: Dict[str, Any], repo_label: str, branch: str) -> Optional[Dict[str, Any]]:
        if not isinstance(item, dict):
            return None
        raw_slug = str(item.get("slug") or item.get("id") or item.get("name") or "").strip()
        slug = re.sub(r"[^a-zA-Z0-9_-]+", "_", raw_slug).strip("_").lower()
        if not slug:
            return None
        files = item.get("files")
        path = str(item.get("path") or "").strip()
        if isinstance(files, list) and files:
            norm_files = [str(f).lstrip("/") for f in files if str(f).strip()]
        elif path:
            norm_files = [path.lstrip("/")]
        else:
            norm_files = [f"plugins/{slug}.py"]
        return {
            "slug": slug,
            "name": str(item.get("name") or slug),
            "version": str(item.get("version") or "0.1.0"),
            "author": str(item.get("author") or "Community"),
            "description": str(item.get("description") or "No description provided."),
            "path": path or norm_files[0],
            "files": norm_files,
            "sha256": str(item.get("sha256") or "").strip().lower(),
            "tags": list(item.get("tags") or []),
            "min_thule_version": str(item.get("min_thule_version") or ""),
            "dependencies": list(item.get("dependencies") or []),
            "homepage": str(item.get("homepage") or ""),
            "repo": repo_label,
            "branch": branch,
        }

    def fetch_catalog(
        self,
        repo_spec: str,
        branch: str = "main",
        token: str = "",
        force: bool = False,
        timeout: float = 15.0,
    ) -> Tuple[bool, List[Dict[str, Any]], str]:
        parsed = self.parse_repo_spec(repo_spec, branch)
        if parsed["kind"] == "none":
            self._last_error = "No GitHub plugin store repository configured."
            return False, [], self._last_error
        if parsed["kind"] == "invalid":
            self._last_error = f"Invalid repository format: '{repo_spec}'. Use 'owner/repo' or GitHub URL."
            return False, [], self._last_error

        cache_key = parsed["label"]
        if not force and cache_key == self._catalog_repo_key and (time.time() - self._catalog_fetched_at) < 120:
            return True, list(self._catalog_cache), f"Loaded {len(self._catalog_cache)} plugins (cached)"

        entries: List[Dict[str, Any]] = []
        if parsed["kind"] == "local":
            root: Path = parsed["path"]
            if not root.exists():
                self._last_error = f"Local plugin store path does not exist: {root}"
                return False, [], self._last_error
            manifest_found = False
            for cand in (root / "registry.json", root / "plugins.json", root / ".thule-store" / "registry.json"):
                if cand.is_file():
                    try:
                        data = json.loads(cand.read_text(encoding="utf-8"))
                        raw_list = data.get("plugins", data) if isinstance(data, dict) else data
                        if isinstance(raw_list, list):
                            for it in raw_list:
                                norm = self._normalize_entry(it, parsed["label"], parsed["branch"])
                                if norm:
                                    entries.append(norm)
                            manifest_found = True
                            break
                    except Exception as exc:
                        self._last_error = f"Failed to parse {cand.name}: {exc}"
                        return False, [], self._last_error
            if not manifest_found:
                for sub in (root / "plugins", root / "Plugins", root):
                    if not sub.is_dir():
                        continue
                    for pyf in sorted(sub.glob("*.py")):
                        if pyf.name.startswith("_"):
                            continue
                        rel = str(pyf.relative_to(root)).replace("\\", "/")
                        meta = _extract_plugin_meta_static(pyf.read_text(encoding="utf-8"))
                        norm = self._normalize_entry(
                            {**meta, "slug": meta.get("slug") or pyf.stem, "path": rel, "files": [rel]},
                            parsed["label"],
                            parsed["branch"],
                        )
                        if norm and not any(e["slug"] == norm["slug"] for e in entries):
                            entries.append(norm)
                    if entries:
                        break
            self._catalog_cache = entries
            self._catalog_repo_key = cache_key
            self._catalog_fetched_at = time.time()
            self._last_error = ""
            return True, list(entries), f"Fetched {len(entries)} plugins from local store"

        # GitHub remote fetch
        owner = parsed["owner"]
        repo = parsed["repo"]
        br = parsed["branch"]
        hdrs = self._github_headers(token)
        try:
            with httpx.Client(timeout=timeout, follow_redirects=True) as client:
                manifest_found = False
                for rel_idx in ("registry.json", "plugins.json", ".thule-store/registry.json"):
                    raw_url = f"https://raw.githubusercontent.com/{owner}/{repo}/{br}/{rel_idx}"
                    r = client.get(raw_url, headers=hdrs)
                    if r.status_code == 200:
                        data = r.json()
                        raw_list = data.get("plugins", data) if isinstance(data, dict) else data
                        if isinstance(raw_list, list):
                            for it in raw_list:
                                norm = self._normalize_entry(it, parsed["label"], br)
                                if norm:
                                    entries.append(norm)
                            manifest_found = True
                            break

                if not manifest_found:
                    for folder_name in ("plugins", "Plugins", ""):
                        api_url = (
                            f"https://api.github.com/repos/{owner}/{repo}/contents/{folder_name}?ref={br}"
                            if folder_name
                            else f"https://api.github.com/repos/{owner}/{repo}/contents?ref={br}"
                        )
                        r = client.get(api_url, headers=hdrs)
                        if r.status_code != 200:
                            continue
                        items = r.json()
                        if not isinstance(items, list):
                            continue
                        for item in items:
                            if not isinstance(item, dict):
                                continue
                            iname = str(item.get("name") or "")
                            itype = str(item.get("type") or "")
                            ipath = str(item.get("path") or "")
                            if itype == "file" and iname.endswith(".py") and not iname.startswith("_"):
                                slug = Path(iname).stem
                                meta: Dict[str, Any] = {}
                                dl_url = item.get("download_url") or f"https://raw.githubusercontent.com/{owner}/{repo}/{br}/{ipath}"
                                try:
                                    rf = client.get(dl_url, headers=hdrs)
                                    if rf.status_code == 200:
                                        meta = _extract_plugin_meta_static(rf.text)
                                except Exception:
                                    pass
                                norm = self._normalize_entry(
                                    {**meta, "slug": meta.get("slug") or slug, "path": ipath, "files": [ipath]},
                                    parsed["label"],
                                    br,
                                )
                                if norm and not any(e["slug"] == norm["slug"] for e in entries):
                                    entries.append(norm)
                        if entries:
                            break
        except Exception as exc:
            self._last_error = f"GitHub fetch failed: {exc}"
            return False, [], self._last_error

        self._catalog_cache = entries
        self._catalog_repo_key = cache_key
        self._catalog_fetched_at = time.time()
        self._last_error = ""
        return True, list(entries), f"Fetched {len(entries)} plugins from {parsed['label']}"

    def _download_file_bytes(
        self,
        parsed_repo: Dict[str, Any],
        rel_file: str,
        token: str = "",
        timeout: float = 20.0,
    ) -> bytes:
        clean_rel = rel_file.lstrip("/")
        if ".." in Path(clean_rel).parts:
            raise ValueError(f"Unsafe plugin file path: {rel_file}")
        if parsed_repo["kind"] == "local":
            src = (parsed_repo["path"] / clean_rel).resolve()
            if not src.is_file():
                raise FileNotFoundError(f"Store file not found: {src}")
            return src.read_bytes()
        owner = parsed_repo["owner"]
        repo = parsed_repo["repo"]
        br = parsed_repo["branch"]
        url = f"https://raw.githubusercontent.com/{owner}/{repo}/{br}/{clean_rel}"
        with httpx.Client(timeout=timeout, follow_redirects=True) as client:
            resp = client.get(url, headers=self._github_headers(token))
            resp.raise_for_status()
            return resp.content

    def install_plugin(
        self,
        entry: Dict[str, Any],
        repo_spec: str,
        branch: str = "main",
        token: str = "",
    ) -> Tuple[bool, str]:
        parsed = self.parse_repo_spec(repo_spec, branch)
        if parsed["kind"] not in ("github", "local"):
            return False, f"Invalid store repository: {repo_spec}"

        slug = re.sub(r"[^a-zA-Z0-9_-]+", "_", str(entry.get("slug") or "")).strip("_").lower()
        if not slug:
            return False, "Invalid plugin slug."
        files = list(entry.get("files") or [entry.get("path") or f"plugins/{slug}.py"])
        PLUGINS_DIR.mkdir(parents=True, exist_ok=True)

        downloaded: List[Tuple[str, bytes]] = []
        hasher = hashlib.sha256()
        try:
            for rf in files:
                raw_bytes = self._download_file_bytes(parsed, rf, token=token)
                downloaded.append((rf, raw_bytes))
                hasher.update(raw_bytes)
        except Exception as exc:
            return False, f"Download failed for '{slug}': {exc}"

        computed_sha = hasher.hexdigest()
        expected_sha = str(entry.get("sha256") or "").strip().lower()
        if expected_sha and computed_sha != expected_sha:
            return False, f"SHA-256 checksum mismatch for '{slug}' (expected {expected_sha[:12]}, got {computed_sha[:12]})."

        try:
            if len(downloaded) == 1 and downloaded[0][0].endswith(".py") and not Path(downloaded[0][0]).name == "__init__.py":
                target = PLUGINS_DIR / f"{slug}.py"
                _atomic_write_text(target, downloaded[0][1].decode("utf-8"))
                installed_path = str(target)
            else:
                pkg_dir = PLUGINS_DIR / slug
                pkg_dir.mkdir(parents=True, exist_ok=True)
                common_prefix = os.path.commonpath([f for f, _ in downloaded]) if len(downloaded) > 1 else str(Path(downloaded[0][0]).parent)
                for rf, raw_bytes in downloaded:
                    rel_inner = os.path.relpath(rf, common_prefix) if common_prefix and common_prefix != "." else Path(rf).name
                    if rel_inner.startswith(".."):
                        rel_inner = Path(rf).name
                    dst = pkg_dir / rel_inner
                    dst.parent.mkdir(parents=True, exist_ok=True)
                    dst.write_bytes(raw_bytes)
                installed_path = str(pkg_dir)
        except Exception as exc:
            return False, f"Failed writing plugin '{slug}': {exc}"

        state = self.load_state()
        now_iso = datetime.now().isoformat(timespec="seconds")
        prev = state.get(slug, {})
        state[slug] = {
            "slug": slug,
            "name": entry.get("name", slug),
            "version": entry.get("version", "0.1.0"),
            "author": entry.get("author", "Community"),
            "description": entry.get("description", ""),
            "repo": parsed["label"],
            "branch": parsed["branch"],
            "files": files,
            "sha256": computed_sha,
            "installed_path": installed_path,
            "installed_at": prev.get("installed_at", now_iso),
            "updated_at": now_iso,
        }
        self.save_state(state)
        return True, f"Installed {entry.get('name', slug)} v{entry.get('version', '0.1.0')}"

    def check_updates(
        self,
        catalog: Optional[List[Dict[str, Any]]] = None,
    ) -> Dict[str, Dict[str, Any]]:
        """Return dict of {slug: {installed_version, available_version, entry, reason}} for updatable plugins."""
        cat = catalog if catalog is not None else self._catalog_cache
        by_slug = {e["slug"]: e for e in cat if isinstance(e, dict) and e.get("slug")}
        state = self.load_state()
        updates: Dict[str, Dict[str, Any]] = {}
        for slug, pmeta in PLUGIN_REGISTRY.plugins.items():
            remote = by_slug.get(slug)
            if not remote:
                continue
            inst_ver = str(pmeta.get("version") or state.get(slug, {}).get("version") or "0.0.0")
            rem_ver = str(remote.get("version") or "0.0.0")
            cmp_res = compare_versions(inst_ver, rem_ver)
            inst_sha = str(state.get(slug, {}).get("sha256") or "").lower()
            rem_sha = str(remote.get("sha256") or "").lower()
            if cmp_res < 0:
                updates[slug] = {
                    "installed_version": inst_ver,
                    "available_version": rem_ver,
                    "entry": remote,
                    "reason": f"v{inst_ver} -> v{rem_ver}",
                }
            elif cmp_res == 0 and inst_sha and rem_sha and inst_sha != rem_sha:
                updates[slug] = {
                    "installed_version": inst_ver,
                    "available_version": rem_ver,
                    "entry": remote,
                    "reason": "checksum changed",
                }
        return updates

    def update_plugin(
        self,
        slug: str,
        entry: Dict[str, Any],
        repo_spec: str,
        branch: str = "main",
        token: str = "",
        disabled_plugins: Optional[List[str]] = None,
    ) -> Tuple[bool, str]:
        """Update an installed plugin with automatic backup and rollback if the new version fails to load."""
        pmeta = PLUGIN_REGISTRY.plugins.get(slug)
        backup_dir: Optional[Path] = None
        orig_target: Optional[Path] = None
        orig_was_dir = False

        if pmeta and pmeta.get("path"):
            p = Path(pmeta["path"])
            orig_target = p.parent if pmeta.get("is_package") else p
            if orig_target.exists():
                backup_dir = Path(tempfile.mkdtemp(prefix=f"thule_plugbak_{slug}_"))
                if orig_target.is_dir():
                    orig_was_dir = True
                    shutil.copytree(orig_target, backup_dir / orig_target.name)
                else:
                    shutil.copy2(orig_target, backup_dir / orig_target.name)

        ok, msg = self.install_plugin(entry, repo_spec, branch=branch, token=token)
        if not ok:
            if backup_dir and backup_dir.exists():
                shutil.rmtree(backup_dir, ignore_errors=True)
            return False, msg

        PLUGIN_REGISTRY.reload(disabled_plugins)
        if slug in PLUGIN_REGISTRY.errors:
            load_err = PLUGIN_REGISTRY.errors[slug]
            # Roll back to previous working version
            if backup_dir and orig_target:
                try:
                    if orig_target.exists():
                        if orig_target.is_dir():
                            shutil.rmtree(orig_target, ignore_errors=True)
                        else:
                            orig_target.unlink(missing_ok=True)
                    saved = backup_dir / orig_target.name
                    if orig_was_dir and saved.is_dir():
                        shutil.copytree(saved, orig_target)
                    elif saved.is_file():
                        shutil.copy2(saved, orig_target)
                    PLUGIN_REGISTRY.reload(disabled_plugins)
                except Exception:
                    pass
                shutil.rmtree(backup_dir, ignore_errors=True)
            return False, f"Update failed to load ({load_err}); rolled back to previous version."

        if backup_dir and backup_dir.exists():
            shutil.rmtree(backup_dir, ignore_errors=True)
        return True, f"Updated {entry.get('name', slug)} to v{entry.get('version', '0.1.0')}"

    def uninstall_plugin(self, slug: str, disabled_plugins: Optional[List[str]] = None) -> Tuple[bool, str]:
        pmeta = PLUGIN_REGISTRY.plugins.get(slug)
        removed_any = False
        if pmeta and pmeta.get("path"):
            p = Path(pmeta["path"])
            target = p.parent if pmeta.get("is_package") else p
            if target.exists():
                if target.is_dir():
                    shutil.rmtree(target)
                else:
                    target.unlink()
                removed_any = True
        else:
            for cand in (PLUGINS_DIR / f"{slug}.py", PLUGINS_DIR / slug):
                if cand.exists():
                    if cand.is_dir():
                        shutil.rmtree(cand)
                    else:
                        cand.unlink()
                    removed_any = True

        state = self.load_state()
        if slug in state:
            del state[slug]
            self.save_state(state)

        PLUGIN_REGISTRY.reload(disabled_plugins)
        if removed_any:
            return True, f"Uninstalled plugin '{slug}'"
        return False, f"Plugin '{slug}' files not found."


PLUGIN_STORE = PluginStoreManager()




# ==============================================================================
# MODEL CONTEXT PROTOCOL (MCP) STDIO CLIENT & MANAGER
# ==============================================================================
class MCPClient:
    def __init__(self, name: str, config: Dict[str, Any], source_file: str = "") -> None:
        self.name = re.sub(r"[^a-zA-Z0-9_-]+", "_", name).strip("_") or "server"
        self.raw_name = name
        self.command = str(config.get("command", "")).strip()
        self.args = [str(a) for a in (config.get("args") or [])]
        self.env = {**os.environ, **{str(k): str(v) for k, v in (config.get("env") or {}).items()}}
        self.cwd = str(config.get("cwd")) if config.get("cwd") else None
        self.disabled = bool(config.get("disabled", False))
        self.source_file = source_file
        self.proc: Optional[asyncio.subprocess.Process] = None
        self.tools: List[Dict[str, Any]] = []
        self.server_info: Dict[str, Any] = {}
        self.status = "DISABLED" if self.disabled else "DISCONNECTED"
        self.error = ""
        self._req_id = 0
        self._lock = asyncio.Lock()
        self._stderr_tail: List[str] = []
        self._stderr_task: Optional[asyncio.Task] = None

    async def _drain_stderr(self) -> None:
        if not self.proc or not self.proc.stderr:
            return
        try:
            while True:
                line = await self.proc.stderr.readline()
                if not line:
                    break
                txt = line.decode("utf-8", errors="replace").strip()
                if txt:
                    self._stderr_tail.append(txt)
                    if len(self._stderr_tail) > 12:
                        self._stderr_tail.pop(0)
        except Exception:
            pass

    async def start(self) -> None:
        await self.stop()
        if self.disabled:
            self.status = "DISABLED"
            self.error = ""
            self.tools = []
            return
        if not self.command:
            self.status = "ERROR"
            self.error = "Missing 'command' in mcp.json"
            return
        self.status = "CONNECTING"
        self.error = ""
        self._stderr_tail.clear()
        try:
            cmd_path = shutil.which(self.command) or self.command
            self.proc = await asyncio.create_subprocess_exec(
                cmd_path,
                *self.args,
                stdin=asyncio.subprocess.PIPE,
                stdout=asyncio.subprocess.PIPE,
                stderr=asyncio.subprocess.PIPE,
                env=self.env,
                cwd=self.cwd,
            )
            self._stderr_task = asyncio.create_task(self._drain_stderr())
            init_res = await self._send_request(
                "initialize",
                {
                    "protocolVersion": "2024-11-05",
                    "capabilities": {"roots": {"listChanged": False}},
                    "clientInfo": {"name": "thule", "version": __version__},
                },
                timeout=15.0,
            )
            if "error" in init_res:
                raise RuntimeError(str(init_res["error"]))
            res_obj = init_res.get("result") or {}
            self.server_info = res_obj.get("serverInfo") or {}
            await self._send_notification("notifications/initialized", {})

            tools_res = await self._send_request("tools/list", {}, timeout=12.0)
            if "error" in tools_res:
                raise RuntimeError(str(tools_res["error"]))
            self.tools = (tools_res.get("result") or {}).get("tools") or []
            self.status = "ONLINE"
        except Exception as exc:
            self.status = "ERROR"
            tail = f" | stderr: {self._stderr_tail[-1]}" if self._stderr_tail else ""
            self.error = f"{exc}{tail}"

    async def _send_request(self, method: str, params: Dict[str, Any], timeout: float = 30.0) -> Dict[str, Any]:
        async with self._lock:
            if not self.proc or not self.proc.stdin or not self.proc.stdout:
                raise RuntimeError("MCP server process not running")
            self._req_id += 1
            req_id = self._req_id
            payload = json.dumps({"jsonrpc": "2.0", "id": req_id, "method": method, "params": params}) + "\n"
            self.proc.stdin.write(payload.encode("utf-8"))
            await self.proc.stdin.drain()

            async def _read_until_id() -> Dict[str, Any]:
                assert self.proc is not None and self.proc.stdout is not None
                while True:
                    line = await self.proc.stdout.readline()
                    if not line:
                        rc = self.proc.returncode
                        raise RuntimeError(f"EOF from MCP server (exit={rc})")
                    raw = line.decode("utf-8", errors="replace").strip()
                    if not raw:
                        continue
                    try:
                        msg = json.loads(raw)
                    except json.JSONDecodeError:
                        continue
                    if isinstance(msg, dict) and msg.get("id") == req_id:
                        return msg

            return await asyncio.wait_for(_read_until_id(), timeout=timeout)

    async def _send_notification(self, method: str, params: Dict[str, Any]) -> None:
        if not self.proc or not self.proc.stdin:
            return
        payload = json.dumps({"jsonrpc": "2.0", "method": method, "params": params}) + "\n"
        self.proc.stdin.write(payload.encode("utf-8"))
        await self.proc.stdin.drain()

    async def call_tool(self, tool_name: str, arguments: Dict[str, Any]) -> str:
        if self.status != "ONLINE":
            return f"Error: MCP server '{self.name}' is {self.status} ({self.error})"
        try:
            res = await self._send_request("tools/call", {"name": tool_name, "arguments": arguments}, timeout=60.0)
            if "error" in res:
                return f"MCP Tool Error: {res['error']}"
            result_obj = res.get("result") or {}
            content = result_obj.get("content") or []
            chunks: List[str] = []
            for item in content:
                if not isinstance(item, dict):
                    continue
                itype = item.get("type", "")
                if itype == "text":
                    chunks.append(str(item.get("text", "")))
                elif itype == "resource":
                    res_inner = item.get("resource") or {}
                    chunks.append(str(res_inner.get("text") or res_inner.get("uri") or json.dumps(res_inner)))
                else:
                    chunks.append(json.dumps(item))
            out = "\n".join(c for c in chunks if c).strip()
            if not out:
                out = json.dumps(result_obj)
            if result_obj.get("isError"):
                return f"MCP Tool Reported Error:\n{out}"
            return out
        except Exception as exc:
            return f"MCP Call Failed ({self.name}.{tool_name}): {exc}"

    async def stop(self) -> None:
        if self._stderr_task and not self._stderr_task.done():
            self._stderr_task.cancel()
            self._stderr_task = None
        if self.proc:
            try:
                self.proc.terminate()
                await asyncio.wait_for(self.proc.wait(), timeout=2.0)
            except Exception:
                try:
                    self.proc.kill()
                except Exception:
                    pass
            self.proc = None
        if not self.disabled:
            self.status = "DISCONNECTED"


class MCPManager:
    def __init__(self) -> None:
        self.clients: Dict[str, MCPClient] = {}
        self._tool_route: Dict[str, Tuple[str, str]] = {}
        self.load_errors: List[str] = []
        self._loop = asyncio.new_event_loop()
        self._thread = threading.Thread(target=self._run_loop, daemon=True)
        self._thread.start()

    def _run_loop(self) -> None:
        asyncio.set_event_loop(self._loop)
        self._loop.run_forever()

    def run_sync(self, coro: Any, timeout: float = 30.0) -> Any:
        fut = asyncio.run_coroutine_threadsafe(coro, self._loop)
        return fut.result(timeout=timeout)

    async def _reload_async(self) -> None:
        for client in list(self.clients.values()):
            await client.stop()
        self.clients.clear()
        self._tool_route.clear()
        self.load_errors.clear()

        merged_servers: Dict[str, Tuple[Dict[str, Any], Path]] = {}
        for cfg_path in (MCP_CONFIG_FILE, Path.cwd() / ".thule" / "mcp.json"):
            if cfg_path.is_file():
                try:
                    data = json.loads(cfg_path.read_text())
                    servers = data.get("mcpServers") or {}
                    if isinstance(servers, dict):
                        for sname, scfg in servers.items():
                            if isinstance(scfg, dict):
                                merged_servers[sname] = (scfg, cfg_path)
                except Exception as exc:
                    self.load_errors.append(f"{cfg_path.name}: {exc}")

        tasks = []
        for sname, (scfg, cfg_path) in merged_servers.items():
            client = MCPClient(sname, scfg, source_file=str(cfg_path))
            self.clients[client.name] = client
            tasks.append(client.start())
        if tasks:
            await asyncio.gather(*tasks, return_exceptions=True)
        self._rebuild_routes()

    def _rebuild_routes(self) -> None:
        self._tool_route.clear()
        for sname, client in self.clients.items():
            if client.status != "ONLINE":
                continue
            for t in client.tools:
                orig_name = str(t.get("name", "")).strip()
                if not orig_name:
                    continue
                clean_tool = re.sub(r"[^a-zA-Z0-9_-]+", "_", orig_name).strip("_")
                full_name = f"mcp_{sname}_{clean_tool}"[:64]
                self._tool_route[full_name] = (sname, orig_name)

    def reload(self) -> None:
        try:
            self.run_sync(self._reload_async(), timeout=25.0)
        except Exception as exc:
            self.load_errors.append(str(exc))

    def toggle_server(self, server_name: str) -> str:
        client = self.clients.get(server_name)
        if not client:
            return f"Server '{server_name}' not found"
        cfg_path = Path(client.source_file) if client.source_file else MCP_CONFIG_FILE
        try:
            data = json.loads(cfg_path.read_text()) if cfg_path.is_file() else {"mcpServers": {}}
            servers = data.setdefault("mcpServers", {})
            entry = servers.setdefault(client.raw_name, {"command": client.command, "args": client.args})
            new_disabled = not bool(entry.get("disabled", False))
            entry["disabled"] = new_disabled
            _atomic_write_text(cfg_path, json.dumps(data, indent=2))
            self.reload()
            return f"{'Disabled' if new_disabled else 'Enabled'} MCP server '{client.raw_name}'"
        except Exception as exc:
            return f"Failed to toggle '{server_name}': {exc}"

    def tool_definitions(self) -> List[Dict[str, Any]]:
        defs: List[Dict[str, Any]] = []
        for sname, client in self.clients.items():
            if client.status != "ONLINE":
                continue
            for t in client.tools:
                orig_name = str(t.get("name", "")).strip()
                if not orig_name:
                    continue
                clean_tool = re.sub(r"[^a-zA-Z0-9_-]+", "_", orig_name).strip("_")
                full_name = f"mcp_{sname}_{clean_tool}"[:64]
                schema = t.get("inputSchema")
                if not isinstance(schema, dict):
                    schema = {"type": "object", "properties": {}}
                defs.append(
                    {
                        "type": "function",
                        "function": {
                            "name": full_name,
                            "description": f"[MCP:{sname}] {t.get('description', orig_name)}",
                            "parameters": schema,
                        },
                    }
                )
        return defs

    def has_tool(self, fn_name: str) -> bool:
        return fn_name in self._tool_route or fn_name.startswith("mcp_")

    def server_for_tool(self, fn_name: str) -> Optional[str]:
        if fn_name in self._tool_route:
            return self._tool_route[fn_name][0]
        if fn_name.startswith("mcp_"):
            parts = fn_name[4:].split("_", 1)
            return parts[0] if parts else None
        return None

    async def call_tool(self, fn_name: str, arguments: Dict[str, Any]) -> str:
        route = self._tool_route.get(fn_name)
        if not route and fn_name.startswith("mcp_"):
            parts = fn_name[4:].split("_", 1)
            if len(parts) == 2:
                route = (parts[0], parts[1])
        if not route:
            return f"Unknown MCP tool: {fn_name}"
        sname, orig_name = route
        client = self.clients.get(sname)
        if not client:
            return f"MCP server '{sname}' is not configured."
        return await asyncio.wrap_future(
            asyncio.run_coroutine_threadsafe(client.call_tool(orig_name, arguments), self._loop)
        )

    def shutdown(self) -> None:
        try:
            async def _stop_all() -> None:
                for c in list(self.clients.values()):
                    await c.stop()
            self.run_sync(_stop_all(), timeout=5.0)
        except Exception:
            pass


MCP_MANAGER = MCPManager()
atexit.register(MCP_MANAGER.shutdown)
def load_custom_commands() -> Dict[str, str]:
    cmds: Dict[str, str] = {}
    for folder in (COMMANDS_DIR, Path.cwd() / ".thule" / "commands", Path.cwd() / ".opencode" / "commands"):
        if folder.exists():
            for fp in sorted(folder.glob("*.md")):
                cmds[fp.stem.lower()] = fp.read_text().strip()
    return cmds


def load_hooks() -> Dict[str, List[Dict[str, Any]]]:
    merged: Dict[str, List[Dict[str, Any]]] = {
        "UserPromptSubmit": [],
        "PreToolUse": [],
        "PostToolUse": [],
        "Stop": [],
    }
    for hf in (HOOKS_FILE, Path.cwd() / ".thule" / "hooks.json"):
        if hf.exists():
            try:
                data = json.loads(hf.read_text())
                for k in merged:
                    if isinstance(data.get(k), list):
                        merged[k].extend(data[k])
            except Exception:
                pass
    return merged


def run_lifecycle_hooks(event: str, payload: Dict[str, Any]) -> tuple[bool, str]:
    hooks = load_hooks().get(event, [])
    feedback: List[str] = []
    for h in hooks:
        cmd = h.get("command", "").strip()
        matcher = h.get("matcher", "")
        if not cmd:
            continue
        if matcher and not re.search(matcher, str(payload.get("tool_name", "") or payload.get("prompt", ""))):
            continue
        try:
            proc = subprocess.run(
                cmd,
                shell=True,
                input=json.dumps({"event": event, "cwd": str(Path.cwd()), **payload}),
                text=True,
                capture_output=True,
                timeout=15,
            )
            if proc.returncode == 2:
                reason = (proc.stderr or proc.stdout or f"Blocked by {event} hook").strip()
                return False, reason
            if proc.stdout.strip():
                feedback.append(proc.stdout.strip())
        except Exception as exc:
            feedback.append(f"[hook {event} error: {exc}]")
    ok_plugin, plugin_fb = PLUGIN_REGISTRY.run_plugin_hooks(event, payload)
    if not ok_plugin:
        return False, plugin_fb
    if plugin_fb:
        feedback.append(plugin_fb)
    return True, "\n".join(feedback)


@dataclass
class SkillDef:
    name: str
    description: str
    body: str
    path: Path
    base_dir: Optional[Path] = None
    scope: str = "user"
    when_to_use: str = ""
    argument_hint: str = ""
    arguments_spec: List[Dict[str, Any]] = field(default_factory=list)
    user_invocable: bool = True
    disable_model_invocation: bool = False
    allowed_tools: List[str] = field(default_factory=list)
    context_mode: str = "inline"
    subagent_type: str = "reviewer"
    model_override: Optional[str] = None
    effort_override: Optional[str] = None
    paths_glob: List[str] = field(default_factory=list)
    compatibility: str = ""
    license: str = ""
    resources: List[str] = field(default_factory=list)

    @property
    def full_trigger_description(self) -> str:
        desc = " ".join(self.description.split())
        if self.when_to_use:
            extra = " ".join(ln.strip("- ") for ln in self.when_to_use.splitlines() if ln.strip())
            return f"{desc} ({extra})"[:480]
        return desc[:420]


def _parse_bool(val: Any, default: bool) -> bool:
    if val is None:
        return default
    if isinstance(val, bool):
        return val
    return str(val).strip().lower() not in ("false", "0", "no", "off")


def _parse_str_list(val: Any) -> List[str]:
    if not val:
        return []
    if isinstance(val, list):
        return [str(x).strip() for x in val if str(x).strip()]
    if isinstance(val, str):
        s = val.strip()
        if s.startswith("[") and s.endswith("]"):
            s = s[1:-1]
        return [x.strip().strip("\"'") for x in s.split(",") if x.strip().strip("\"'")]
    return []


def _parse_frontmatter_fallback(fm_text: str) -> Dict[str, Any]:
    """Zero-dependency YAML subset parser supporting multiline scalars (>-, |) and lists."""
    meta: Dict[str, Any] = {}
    lines = fm_text.splitlines()
    i = 0
    while i < len(lines):
        raw = lines[i]
        stripped = raw.strip()
        if not stripped or stripped.startswith("#") or ":" not in raw:
            i += 1
            continue
        k, v = raw.split(":", 1)
        key = k.strip().lower()
        val = v.strip()
        if val in (">", ">-", ">+", "|", "|-", "|+"):
            fold = val.startswith(">")
            block_lines: List[str] = []
            i += 1
            while i < len(lines):
                nxt = lines[i]
                if nxt and not nxt[0].isspace():
                    break
                block_lines.append(nxt.strip())
                i += 1
            meta[key] = (" ".join(ln for ln in block_lines if ln) if fold else "\n".join(block_lines)).strip()
            continue
        if val == "":
            # Could be a block list (- item) or nested block
            items: List[str] = []
            i += 1
            while i < len(lines):
                nxt = lines[i]
                if nxt and not nxt[0].isspace():
                    break
                ns = nxt.strip()
                if ns.startswith("- "):
                    items.append(ns[2:].strip().strip("\"'"))
                i += 1
            meta[key] = items if items else ""
            continue
        if val.startswith("[") and val.endswith("]"):
            meta[key] = _parse_str_list(val)
        elif val.lower() in ("true", "false"):
            meta[key] = val.lower() == "true"
        else:
            meta[key] = val.strip("\"'")
        i += 1
    return meta


def parse_frontmatter(text: str) -> tuple[Dict[str, Any], str]:
    meta: Dict[str, Any] = {}
    body = text
    m = re.match(r"^---\s*\r?\n(.*?)\r?\n---\s*\r?\n?(.*)$", text, flags=re.DOTALL)
    if m:
        fm_text, body = m.group(1), m.group(2)
        try:
            import yaml
            parsed = yaml.safe_load(fm_text)
            if isinstance(parsed, dict):
                meta = {str(k).lower(): v for k, v in parsed.items()}
            else:
                meta = _parse_frontmatter_fallback(fm_text)
        except Exception:
            meta = _parse_frontmatter_fallback(fm_text)
    return meta, body.strip()


def _skill_meta_get(meta: Dict[str, Any], *keys: str, default: Any = None) -> Any:
    for k in keys:
        if k in meta and meta[k] is not None:
            return meta[k]
    return default


def _build_skill_def(
    slug: str,
    meta: Dict[str, Any],
    body: str,
    skill_file: Path,
    base_dir: Optional[Path],
    scope: str,
    res_files: List[str],
) -> SkillDef:
    first_line = next((ln.lstrip("# ").strip() for ln in body.splitlines() if ln.strip()), slug)
    desc = str(_skill_meta_get(meta, "description", default=first_line) or first_line).strip()
    args_spec = meta.get("arguments") if isinstance(meta.get("arguments"), list) else []
    model_val = _skill_meta_get(meta, "model")
    effort_val = _skill_meta_get(meta, "effort", "thinking", "thinking_level")
    return SkillDef(
        name=slug,
        description=desc,
        body=body,
        path=skill_file,
        base_dir=base_dir,
        scope=scope,
        when_to_use=str(_skill_meta_get(meta, "when_to_use", "when-to-use", default="") or "").strip(),
        argument_hint=str(_skill_meta_get(meta, "argument-hint", "argument_hint", default="") or "").strip(),
        arguments_spec=[a for a in args_spec if isinstance(a, dict)],
        user_invocable=_parse_bool(_skill_meta_get(meta, "user-invocable", "user_invocable"), True),
        disable_model_invocation=_parse_bool(
            _skill_meta_get(meta, "disable-model-invocation", "disable_model_invocation"), False
        ),
        allowed_tools=_parse_str_list(_skill_meta_get(meta, "allowed-tools", "allowed_tools")),
        context_mode=str(_skill_meta_get(meta, "context", "context_mode", default="inline") or "inline").strip().lower(),
        subagent_type=str(_skill_meta_get(meta, "agent", "subagent", default="reviewer") or "reviewer").strip(),
        model_override=str(model_val).strip() if model_val else None,
        effort_override=str(effort_val).strip().lower() if effort_val else None,
        paths_glob=_parse_str_list(_skill_meta_get(meta, "paths", "paths_glob")),
        compatibility=str(_skill_meta_get(meta, "compatibility", default="") or "").strip(),
        license=str(_skill_meta_get(meta, "license", default="") or "").strip(),
        resources=res_files,
    )


_SKILLS_CACHE: Tuple[str, float, Dict[str, SkillDef]] = ("", 0.0, {})


def invalidate_skills_cache() -> None:
    global _SKILLS_CACHE
    _SKILLS_CACHE = ("", 0.0, {})


def load_skills(force: bool = False) -> Dict[str, SkillDef]:
    """Load Agent Skills (Claude Code & Antigravity SKILL.md directories + flat .md skills)."""
    global _SKILLS_CACHE
    cwd_resolved = Path.cwd().resolve()
    cwd_s = str(cwd_resolved)
    now = time.monotonic()
    if not force and _SKILLS_CACHE[0] == cwd_s and (now - _SKILLS_CACHE[1]) < 2.0:
        return _SKILLS_CACHE[2]

    skills: Dict[str, SkillDef] = {}
    search_entries: List[Tuple[Path, str]] = []

    # 1. Project-level skills: walk from cwd up to git root (closest directory wins)
    home_resolved = Path.home().resolve()
    cur_d = cwd_resolved
    while True:
        for rel in (
            (".agents", "skills"),
            (".agent", "skills"),
            (".claude", "skills"),
            (".thule", "skills"),
            (".thule", "Skills"),
            ("skills",),
        ):
            search_entries.append((cur_d.joinpath(*rel), "project"))
        if (cur_d / ".git").exists() or cur_d == home_resolved or cur_d.parent == cur_d:
            break
        cur_d = cur_d.parent

    # 2. User / global skills (Thule, Claude Code, Antigravity, universal .agents)
    for user_dir in (
        SKILLS_DIR,
        Path.home() / ".agents" / "skills",
        Path.home() / ".claude" / "skills",
        Path.home() / ".gemini" / "antigravity" / "skills",
        Path.home() / ".gemini" / "config" / "skills",
        Path.home() / ".gemini" / "antigravity-cli" / "skills",
        Path.home() / ".local_ai_cli" / "skills",
        Path.home() / ".local_ai_cli" / "Skills",
    ):
        search_entries.append((user_dir, "user"))

    seen_dirs = set()
    valid_folders: List[Tuple[Path, str]] = []
    for d, scope in search_entries:
        try:
            res = d.resolve()
            if res not in seen_dirs and d.exists() and d.is_dir():
                seen_dirs.add(res)
                valid_folders.append((d, scope))
        except Exception:
            pass

    for folder, scope in valid_folders:
        try:
            for sub in sorted(folder.iterdir()):
                if not sub.is_dir() or sub.name.startswith("."):
                    continue
                skill_file = next(
                    (sub / c for c in ("SKILL.md", "skill.md", "Skill.md") if (sub / c).is_file()),
                    None,
                )
                if not skill_file:
                    continue
                try:
                    raw_text = skill_file.read_text(encoding="utf-8", errors="ignore").strip()
                    meta, body = parse_frontmatter(raw_text)
                    raw_name = str(meta.get("name") or sub.name).strip().lower()
                    slug = re.sub(r"[^a-z0-9-]+", "-", raw_name).strip("-")
                    if not slug or slug in skills:
                        continue
                    res_files: List[str] = []
                    for p in sorted(sub.rglob("*")):
                        if p.is_file() and p != skill_file and not any(part.startswith(".") for part in p.relative_to(sub).parts):
                            res_files.append(str(p.relative_to(sub)))
                    skills[slug] = _build_skill_def(slug, meta, body, skill_file, sub, scope, res_files)
                except Exception:
                    pass

            for p in sorted(folder.glob("*.md")):
                if p.is_file() and p.name.upper() not in ("SKILL.MD", "README.MD"):
                    try:
                        raw_text = p.read_text(encoding="utf-8", errors="ignore").strip()
                        meta, body = parse_frontmatter(raw_text)
                        slug = re.sub(r"[^a-z0-9-]+", "-", str(meta.get("name") or p.stem).lower()).strip("-")
                        if not slug or slug in skills:
                            continue
                        skills[slug] = _build_skill_def(slug, meta, body, p, None, scope, [])
                    except Exception:
                        pass
        except Exception:
            pass

    _SKILLS_CACHE = (cwd_s, now, skills)
    return skills


def render_skill_body(sk: SkillDef, arg_str: str = "", session_id: str = "", allow_shell: bool = False) -> str:
    text = sk.body
    skill_dir = str(sk.base_dir or sk.path.parent)
    proj_dir = str(Path.cwd())
    for var, val in (
        ("${CLAUDE_SKILL_DIR}", skill_dir),
        ("${THULE_SKILL_DIR}", skill_dir),
        ("${SKILL_DIR}", skill_dir),
        ("${CLAUDE_PROJECT_DIR}", proj_dir),
        ("${THULE_PROJECT_DIR}", proj_dir),
        ("${CLAUDE_SESSION_ID}", session_id),
        ("${THULE_SESSION_ID}", session_id),
    ):
        text = text.replace(var, val)
    try:
        tokens = shlex.split(arg_str) if arg_str else []
    except ValueError:
        tokens = arg_str.split() if arg_str else []
    # Replace $ARGUMENTS[N] and $N in descending index order so $1 does not clobber $10
    for idx in range(len(tokens) - 1, -1, -1):
        tok = tokens[idx]
        text = text.replace(f"$ARGUMENTS[{idx}]", tok)
        text = re.sub(rf"\${idx}(?!\d)", tok, text)
    for idx, spec in enumerate(sk.arguments_spec):
        aname = str(spec.get("name", "")).strip()
        if aname:
            val = tokens[idx] if idx < len(tokens) else str(spec.get("default") or "")
            text = re.sub(rf"\${re.escape(aname)}\b", val, text)
    if "$ARGUMENTS" in text:
        text = text.replace("$ARGUMENTS", arg_str)
    elif arg_str and not any(f"${i}" in sk.body or f"$ARGUMENTS[{i}]" in sk.body for i in range(len(tokens))):
        text += f"\n\nUser Arguments: {arg_str}"
    if allow_shell:
        def _exec_inline(m: re.Match) -> str:
            cmd = m.group(1).strip()
            try:
                res = subprocess.run(cmd, shell=True, cwd=proj_dir, capture_output=True, text=True, timeout=10)
                return (res.stdout or res.stderr or "").strip()[:8000]
            except Exception as e:
                return f"[command failed: {e}]"
        text = re.sub(r"```!\s*\n(.*?)\n```", _exec_inline, text, flags=re.DOTALL)
        text = re.sub(
            r"(?m)(^|\s)!`([^`\n]+)`",
            lambda m: f"{m.group(1)}{_exec_inline(re.match(r'(.*)', m.group(2)))}",
            text,
        )
    return text





_AGENTS_CACHE: Tuple[str, int, float, Dict[str, AgentDef], Dict[str, WorkflowDef]] = ("", -1, 0.0, {}, {})


def invalidate_agents_cache() -> None:
    global _AGENTS_CACHE
    _AGENTS_CACHE = ("", -1, 0.0, {}, {})


def load_agents_and_workflows(force: bool = False) -> Tuple[Dict[str, AgentDef], Dict[str, WorkflowDef]]:
    global _AGENTS_CACHE
    cwd_s = str(Path.cwd())
    pw_cnt = len(PLUGIN_REGISTRY.workflows)
    now = time.monotonic()
    if (
        not force
        and _AGENTS_CACHE[0] == cwd_s
        and _AGENTS_CACHE[1] == pw_cnt
        and (now - _AGENTS_CACHE[2]) < 2.0
    ):
        return _AGENTS_CACHE[3], _AGENTS_CACHE[4]
    agents: Dict[str, AgentDef] = {}
    workflows: Dict[str, WorkflowDef] = {}
    for folder in (AGENTS_DIR, Path.cwd() / ".thule" / "Agents", Path.cwd() / "Agents"):
        if not folder.exists():
            continue
        for p in sorted(folder.glob("*.json")):
            try:
                data = json.loads(p.read_text())
                if data.get("type") == "workflow" or "steps" in data:
                    step_fields = WorkflowStep.__dataclass_fields__
                    steps = [
                        WorkflowStep(**{k: v for k, v in s.items() if k in step_fields})
                        for s in data.get("steps", [])
                        if isinstance(s, dict)
                    ]
                    wf_name = data.get("name", p.stem)
                    workflows[wf_name] = WorkflowDef(
                        name=wf_name,
                        description=data.get("description", ""),
                        steps=steps,
                    )
                else:
                    valid = {k: v for k, v in data.items() if k in AgentDef.__dataclass_fields__}
                    valid.setdefault("name", p.stem)
                    agents[valid["name"]] = AgentDef(**valid)
            except Exception as exc:
                print(f"[thule] Warning: failed to parse {p}: {exc}", file=sys.stderr)
    for wf_name, wf_def in PLUGIN_REGISTRY.workflows.items():
        if wf_name not in workflows:
            workflows[wf_name] = wf_def
    _AGENTS_CACHE = (cwd_s, pw_cnt, now, agents, workflows)
    return agents, workflows


def append_history(entry: Dict[str, Any]) -> None:
    BASE_DIR.mkdir(parents=True, exist_ok=True)
    items = []
    if HISTORY_FILE.exists():
        try:
            items = json.loads(HISTORY_FILE.read_text())
        except Exception:
            items = []
    items.append(entry)
    _atomic_write_text(HISTORY_FILE, json.dumps(items[-300:], indent=2))


def get_history() -> List[Dict[str, Any]]:
    if HISTORY_FILE.exists():
        try:
            return json.loads(HISTORY_FILE.read_text())
        except Exception:
            return []
    return []


def command_prefix(cmd: str) -> str:
    try:
        parts = shlex.split(cmd.strip())
        return parts[0] if parts else cmd.strip()
    except ValueError:
        return cmd.strip().split(" ")[0]


def format_unified_diff(old_text: str, new_text: str, filename: str) -> str:
    diff_lines = list(
        difflib.unified_diff(
            old_text.splitlines(),
            new_text.splitlines(),
            fromfile=f"a/{filename}",
            tofile=f"b/{filename}",
            lineterm="",
            n=2,
        )
    )
    if not diff_lines:
        return "[dim](no changes)[/]"
    styled: List[str] = []
    for line in diff_lines[:60]:
        esc = line.replace("[", "\\[")
        if line.startswith("+++") or line.startswith("---"):
            styled.append(f"[bold]{esc}[/]")
        elif line.startswith("@@"):
            styled.append(f"[#7da0bf]{esc}[/]")
        elif line.startswith("+"):
            styled.append(f"[#7fb5d4]{esc}[/]")
        elif line.startswith("-"):
            styled.append(f"[#d47f8d]{esc}[/]")
        else:
            styled.append(f"[dim]{esc}[/]")
    if len(diff_lines) > 60:
        styled.append(f"[dim]... ({len(diff_lines) - 60} more diff lines)[/]")
    return "\n".join(styled)


class SplitDiffRenderable:
    """OpenCode-style side-by-side (or narrow-fallback unified) diff renderable."""

    def __init__(
        self,
        title: str,
        old_text: str,
        new_text: str,
        colors: Optional[Dict[str, Any]] = None,
        diff_style: str = "split",
        max_rows: int = 80,
    ) -> None:
        self.title = title
        self.old_lines = old_text.splitlines()
        self.new_lines = new_text.splitlines()
        self.colors = colors or {}
        self.diff_style = diff_style
        self.max_rows = max_rows

    def _build_rows(self) -> List[Tuple[Optional[int], str, str, Optional[int], str, str]]:
        sm = difflib.SequenceMatcher(None, self.old_lines, self.new_lines)
        groups = list(sm.get_grouped_opcodes(3))
        rows: List[Tuple[Optional[int], str, str, Optional[int], str, str]] = []
        for g_idx, group in enumerate(groups):
            if g_idx > 0:
                rows.append((None, "sep", "", None, "sep", ""))
            for tag, i1, i2, j1, j2 in group:
                if tag == "equal":
                    for off in range(i2 - i1):
                        rows.append((i1 + off + 1, " ", self.old_lines[i1 + off], j1 + off + 1, " ", self.new_lines[j1 + off]))
                elif tag == "replace":
                    old_seg = self.old_lines[i1:i2]
                    new_seg = self.new_lines[j1:j2]
                    span = max(len(old_seg), len(new_seg))
                    for off in range(span):
                        l_no = i1 + off + 1 if off < len(old_seg) else None
                        l_k = "-" if off < len(old_seg) else "empty"
                        l_txt = old_seg[off] if off < len(old_seg) else ""
                        r_no = j1 + off + 1 if off < len(new_seg) else None
                        r_k = "+" if off < len(new_seg) else "empty"
                        r_txt = new_seg[off] if off < len(new_seg) else ""
                        rows.append((l_no, l_k, l_txt, r_no, r_k, r_txt))
                elif tag == "delete":
                    for off in range(i2 - i1):
                        rows.append((i1 + off + 1, "-", self.old_lines[i1 + off], None, "empty", ""))
                elif tag == "insert":
                    for off in range(j2 - j1):
                        rows.append((None, "empty", "", j1 + off + 1, "+", self.new_lines[j1 + off]))
        return rows

    @staticmethod
    def _fit_cell(text_str: str, width: int) -> str:
        clean = text_str.expandtabs(4)
        if cell_len(clean) > width:
            t = Text(clean)
            t.truncate(width, overflow="ellipsis")
            clean = t.plain
        pad = max(0, width - cell_len(clean))
        return clean + (" " * pad)

    def __rich_console__(self, console: Console, options: ConsoleOptions) -> RenderResult:
        width = max(36, options.max_width)
        muted = str(self.colors.get("muted") or "#7a7a7a")
        border = str(self.colors.get("border") or "#444444")
        add_bg = str(self.colors.get("diff_add_bg") or "#152530")
        add_fg = str(self.colors.get("diff_add_fg") or "#7fb5d4")
        del_bg = str(self.colors.get("diff_del_bg") or "#2b171f")
        del_fg = str(self.colors.get("diff_del_fg") or "#d47f8d")

        hdr = Text()
        hdr.append("← ", style=muted)
        hdr.append(self.title, style=f"bold {muted}")
        yield hdr

        rows = self._build_rows()
        if not rows:
            yield Text("  (no changes)", style=muted)
            return

        shown = rows[: self.max_rows]
        use_split = self.diff_style == "split" and width >= 76

        if use_split:
            col_w = (width - 2) // 2
            num_w = 4
            code_w = max(8, col_w - num_w - 3)
            for l_no, l_k, l_txt, r_no, r_k, r_txt in shown:
                if l_k == "sep":
                    sep_line = Text("  " + "·" * 3, style=border)
                    yield sep_line
                    continue
                line = Text(no_wrap=True)
                # Left column
                l_bg = f" on {del_bg}" if l_k == "-" else ""
                l_no_s = f"{l_no:>{num_w}} " if l_no is not None else " " * (num_w + 1)
                l_mk = f"{l_k} " if l_k in ("-", " ") else "  "
                l_code = self._fit_cell(l_txt, code_w)
                line.append(l_no_s, style=f"{muted}{l_bg}")
                line.append(l_mk, style=f"{del_fg}{l_bg}" if l_k == "-" else f"{muted}{l_bg}")
                line.append(l_code, style=l_bg.strip() if l_bg else (muted if l_k == "empty" else ""))

                line.append("  ")

                # Right column
                r_bg = f" on {add_bg}" if r_k == "+" else ""
                r_no_s = f"{r_no:>{num_w}} " if r_no is not None else " " * (num_w + 1)
                r_mk = f"{r_k} " if r_k in ("+", " ") else "  "
                r_code = self._fit_cell(r_txt, code_w)
                line.append(r_no_s, style=f"{muted}{r_bg}")
                line.append(r_mk, style=f"{add_fg}{r_bg}" if r_k == "+" else f"{muted}{r_bg}")
                line.append(r_code, style=r_bg.strip() if r_bg else (muted if r_k == "empty" else ""))
                yield line
        else:
            num_w = 4
            code_w = max(12, width - num_w - 4)
            for l_no, l_k, l_txt, r_no, r_k, r_txt in shown:
                if l_k == "sep":
                    yield Text("  ···", style=border)
                    continue
                if l_k == "-":
                    ln = Text(no_wrap=True)
                    ln.append(f"{l_no:>{num_w}} ", style=f"{muted} on {del_bg}")
                    ln.append("- ", style=f"{del_fg} on {del_bg}")
                    ln.append(self._fit_cell(l_txt, code_w), style=f"on {del_bg}")
                    yield ln
                if r_k == "+":
                    ln = Text(no_wrap=True)
                    ln.append(f"{r_no:>{num_w}} ", style=f"{muted} on {add_bg}")
                    ln.append("+ ", style=f"{add_fg} on {add_bg}")
                    ln.append(self._fit_cell(r_txt, code_w), style=f"on {add_bg}")
                    yield ln
                if l_k == " " and r_k == " ":
                    ln = Text(no_wrap=True)
                    ln.append(f"{r_no:>{num_w}}   ", style=muted)
                    ln.append(self._fit_cell(r_txt, code_w), style="")
                    yield ln

        if len(rows) > self.max_rows:
            yield Text(f"  … ({len(rows) - self.max_rows} more diff lines)", style=muted)


TOOL_DEFINITIONS = [
    {
        "type": "function",
        "function": {
            "name": "web_search",
            "description": (
                "Search the public web for up-to-date information, documentation, package versions, "
                "error messages, specs, news, or facts. Use proactively whenever current or verified "
                "information would improve your answer."
            ),
            "parameters": {
                "type": "object",
                "properties": {
                    "query": {
                        "type": "string",
                        "description": "Concise, specific search query string."
                    },
                    "max_results": {
                        "type": "integer",
                        "description": "Maximum number of search results to return (1-10, default 5)."
                    },
                    "topic": {
                        "type": "string",
                        "enum": ["general", "news", "docs"],
                        "description": "Optional search focus ('general', 'news', or 'docs')."
                    }
                },
                "required": ["query"]
            }
        }
    },
    {
        "type": "function",
        "function": {
            "name": "web_fetch",
            "description": (
                "Fetch a public HTTP/HTTPS web page (e.g. documentation, release notes, GitHub README, "
                "or a URL returned by web_search) and extract its readable text/Markdown content."
            ),
            "parameters": {
                "type": "object",
                "properties": {
                    "url": {
                        "type": "string",
                        "description": "Public http:// or https:// URL to fetch."
                    },
                    "max_chars": {
                        "type": "integer",
                        "description": "Maximum characters of readable text to return (default 8000, max 20000)."
                    }
                },
                "required": ["url"]
            }
        }
    },
    {
        "type": "function",
        "function": {
            "name": "list_files",
            "description": "List files in the current workspace directory (ignores .git, node_modules, __pycache__).",
            "parameters": {
                "type": "object",
                "properties": {
                    "path": {"type": "string", "description": "Relative directory path (default '.')"},
                    "max_depth": {"type": "integer", "description": "Max folder depth (default 3)"},
                },
            },
        },
    },
    {
        "type": "function",
        "function": {
            "name": "search_files",
            "description": "Search for a regex or substring pattern across files in the workspace.",
            "parameters": {
                "type": "object",
                "properties": {
                    "pattern": {"type": "string", "description": "Text or regex to search for"},
                    "path": {"type": "string", "description": "Directory or file path (default '.')"},
                },
                "required": ["pattern"],
            },
        },
    },
    {
        "type": "function",
        "function": {
            "name": "read_file",
            "description": "Read a file from the workspace with line numbers (also loads and displays image files for visual inspection).",
            "parameters": {
                "type": "object",
                "properties": {
                    "path": {"type": "string", "description": "Path to the file"},
                    "start_line": {"type": "integer", "description": "1-based start line (optional)"},
                    "end_line": {"type": "integer", "description": "1-based end line (optional)"},
                },
                "required": ["path"],
            },
        },
    },
    {
        "type": "function",
        "function": {
            "name": "view_image",
            "description": (
                "Load and visually inspect one or more images (.png, .jpg, .jpeg, .webp, .gif, .bmp, .tiff) "
                "from a file path, a folder/directory, or an array of paths. When given a folder path, loads "
                "images inside that folder so you can view them directly."
            ),
            "parameters": {
                "type": "object",
                "properties": {
                    "path": {
                        "type": "string",
                        "description": "Path to an image file or a folder containing images (relative to workspace or absolute).",
                    },
                    "paths": {
                        "type": "array",
                        "items": {"type": "string"},
                        "description": "Optional list of image file paths (or folder paths) to view together.",
                    },
                    "pattern": {
                        "type": "string",
                        "description": "Optional filename glob filter when path is a folder (e.g. '*.png', 'screen_*'). Default '*'.",
                    },
                    "recursive": {
                        "type": "boolean",
                        "description": "When path is a folder, also scan subdirectories (default false).",
                    },
                    "max_images": {
                        "type": "integer",
                        "description": "Max images to load in one call from a folder (default 6, max 12).",
                    },
                    "offset": {
                        "type": "integer",
                        "description": "0-based start offset when paginating a folder with many images (default 0).",
                    },
                },
            },
        },
    },
    {
        "type": "function",
        "function": {
            "name": "ask_user",
            "description": "Ask the user a clarifying question or present numbered options to choose from before proceeding.",
            "parameters": {
                "type": "object",
                "properties": {
                    "question": {"type": "string", "description": "Clear question for the user"},
                    "options": {
                        "type": "array",
                        "items": {"type": "string"},
                        "description": "Optional list of selectable choices"
                    }
                },
                "required": ["question"],
            },
        },
    },
    {
        "type": "function",
        "function": {
            "name": "fuzzy_edit_file",
            "description": "Fuzzy second alternative to edit_file: locates the closest matching line window even when indentation or minor whitespace differs, previews a unified diff, and applies the edit.",
            "parameters": {
                "type": "object",
                "properties": {
                    "path": {"type": "string", "description": "Path to the file to edit"},
                    "target": {"type": "string", "description": "Approximate existing code block to replace"},
                    "replacement": {"type": "string", "description": "Replacement code block"},
                    "threshold": {"type": "number", "description": "Similarity threshold 0.5-1.0 (default 0.78)"},
                },
                "required": ["path", "target", "replacement"],
            },
        },
    },
    {
        "type": "function",
        "function": {
            "name": "edit_file",
            "description": "Replace an exact target string in an existing file and show a unified diff.",
            "parameters": {
                "type": "object",
                "properties": {
                    "path": {"type": "string", "description": "Path to the file to edit"},
                    "old_text": {"type": "string", "description": "Exact existing snippet to replace"},
                    "new_text": {"type": "string", "description": "Replacement snippet"},
                },
                "required": ["path", "old_text", "new_text"],
            },
        },
    },
    {
        "type": "function",
        "function": {
            "name": "write_file",
            "description": "Create a new file or overwrite an existing file with full content.",
            "parameters": {
                "type": "object",
                "properties": {
                    "path": {"type": "string", "description": "Path to write"},
                    "content": {"type": "string", "description": "Full file contents"},
                },
                "required": ["path", "content"],
            },
        },
    },
    {
        "type": "function",
        "function": {
            "name": "run_shell_command",
            "description": "Run a shell command on the user's machine (builds, tests, git, scripts).",
            "parameters": {
                "type": "object",
                "properties": {"command": {"type": "string"}},
                "required": ["command"],
            },
        },
    },
    {
        "type": "function",
        "function": {
            "name": "create_artifact",
            "description": "Save a structured Markdown artifact (implementation plan, architecture review, diff walkthrough) for user inspection.",
            "parameters": {
                "type": "object",
                "properties": {
                    "title": {"type": "string", "description": "Short artifact title (e.g. implementation-plan)"},
                    "kind": {"type": "string", "description": "One of: plan, review, architecture, walkthrough"},
                    "content": {"type": "string", "description": "Rich Markdown content of the artifact"},
                },
                "required": ["title", "content"],
            },
        },
    },
    {
        "type": "function",
        "function": {
            "name": "manage_tasks",
            "description": (
                "Display and update a live multi-step checklist in the UI whenever a request requires 3 or more "
                "distinct steps. Send the full ordered list of concise imperative steps (2-6 words each): mark "
                "active step(s) 'in_progress', remaining 'pending', finished 'done' (or 'skipped'/'failed')."
            ),
            "parameters": {
                "type": "object",
                "properties": {
                    "tasks": {
                        "type": "array",
                        "description": "Full ordered list of steps.",
                        "items": {
                            "type": "object",
                            "properties": {
                                "title": {"type": "string", "description": "Short imperative step title (2-6 words)."},
                                "status": {
                                    "type": "string",
                                    "enum": ["pending", "in_progress", "done", "skipped", "failed"],
                                },
                            },
                            "required": ["title", "status"],
                        },
                    }
                },
                "required": ["tasks"],
            },
        },
    },
    {
        "type": "function",
        "function": {
            "name": "repo_map",
            "description": (
                "Generate an AST/symbol map of the repository or a subdirectory, showing files and "
                "their classes/functions with line ranges so you can read exact slices efficiently."
            ),
            "parameters": {
                "type": "object",
                "properties": {
                    "path": {"type": "string", "description": "Relative directory path (default '.')"},
                    "max_files": {"type": "integer", "description": "Maximum files to include (default 60)"},
                },
            },
        },
    },
    {
        "type": "function",
        "function": {
            "name": "set_execution_mode",
            "description": (
                "When AUTO execution mode is active, switch the active sub-mode between 'plan' (read-only analysis "
                "and planning), 'build' (file edits and shell commands), and 'default' (balanced general assistance) "
                "as needed."
            ),
            "parameters": {
                "type": "object",
                "properties": {
                    "mode": {
                        "type": "string",
                        "enum": ["default", "build", "plan"],
                        "description": "Target mode to switch into.",
                    },
                    "reason": {
                        "type": "string",
                        "description": "Brief 1-sentence reason for switching modes.",
                    },
                },
                "required": ["mode"],
            },
        },
    },
    {
        "type": "function",
        "function": {
            "name": "delegate_subagent",
            "description": "Delegate a focused read-only investigation or review task to a specialized subagent in an isolated context window.",
            "parameters": {
                "type": "object",
                "properties": {
                    "agent_name": {"type": "string", "description": "Subagent name (e.g. planner, reviewer)"},
                    "task": {"type": "string", "description": "Self-contained prompt/question for the subagent"},
                },
                "required": ["agent_name", "task"],
            },
        },
    },
    {
        "type": "function",
        "function": {
            "name": "get_documentation",
            "description": "Read official Thule documentation guides and specifications. Use when creating or generating agents, workflows, themes, plugins, hooks, or configuring Thule.",
            "parameters": {
                "type": "object",
                "properties": {
                    "topic": {
                        "type": "string",
                        "description": "Documentation topic: 'agents', 'themes', 'workflows', 'plugins', 'hooks', 'commands', 'configuration', or 'all'",
                    }
                },
                "required": ["topic"],
            },
        },
    },
    {
        "type": "function",
        "function": {
            "name": "get_skill",
            "description": "Load the full instructions of an available Agent Skill (SKILL.md) whenever a skill in <skills> matches the current task, or list all available skills.",
            "parameters": {
                "type": "object",
                "properties": {
                    "name": {
                        "type": "string",
                        "description": "Skill slug name to load (e.g. 'clean-code', 'shell-ops'), or empty/'list' to list all available skills.",
                    },
                    "arguments": {
                        "type": "string",
                        "description": "Optional arguments string to substitute into $ARGUMENTS / $0 / $1 placeholders.",
                    },
                },
            },
        },
    },
    {
        "type": "function",
        "function": {
            "name": "get_skill_resource",
            "description": "Read a supporting file inside an Agent Skill directory (e.g. 'references/REFERENCE.md', 'scripts/run.py', 'assets/template.json').",
            "parameters": {
                "type": "object",
                "properties": {
                    "skill_name": {"type": "string", "description": "Skill slug name"},
                    "resource_path": {"type": "string", "description": "Relative path from the skill root directory"},
                },
                "required": ["skill_name", "resource_path"],
            },
        },
    },
    {
        "type": "function",
        "function": {
            "name": "create_skill",
            "description": "Create a Claude-compatible SKILL.md folder (skills/<name>/SKILL.md) with YAML frontmatter and activate it.",
            "parameters": {
                "type": "object",
                "properties": {
                    "name": {"type": "string", "description": "Skill slug name (e.g. rust-idioms)"},
                    "description": {"type": "string", "description": "1-line description of the skill"},
                    "content": {"type": "string", "description": "Markdown instructions with YAML frontmatter"}
                },
                "required": ["name", "description", "content"]
            }
        }
    },
    {
        "type": "function",
        "function": {
            "name": "create_agent",
            "description": "Create and activate a new specialized AI agent JSON definition in ~/.local_ai_cli/Agents/. Consult get_documentation('agents') for schema and guidelines.",
            "parameters": {
                "type": "object",
                "properties": {
                    "name": {"type": "string", "description": "Slug name (e.g. rust-auditor)"},
                    "description": {"type": "string", "description": "Short 1-line summary"},
                    "system_prompt": {"type": "string", "description": "Detailed system instructions"},
                    "model": {"type": "string", "description": "Optional model override (empty to inherit)"},
                    "skills": {"type": "array", "items": {"type": "string"}, "description": "Optional skill names"}
                },
                "required": ["name", "description", "system_prompt"]
            }
        }
    },
    {
        "type": "function",
        "function": {
            "name": "create_workflow",
            "description": "Create and activate a new multi-step sequential agent workflow JSON in ~/.local_ai_cli/Agents/. Consult get_documentation('workflows') for pipeline schema.",
            "parameters": {
                "type": "object",
                "properties": {
                    "name": {"type": "string", "description": "Workflow slug name (e.g. audit-and-fix)"},
                    "description": {"type": "string", "description": "Short workflow description"},
                    "steps": {
                        "type": "array",
                        "items": {
                            "type": "object",
                            "properties": {
                                "agent": {"type": "string", "description": "Agent name (e.g. planner, coder, reviewer)"},
                                "instruction": {"type": "string", "description": "Step instruction for this agent"}
                            },
                            "required": ["agent", "instruction"]
                        }
                    }
                },
                "required": ["name", "description", "steps"]
            }
        }
    },
    {
        "type": "function",
        "function": {
            "name": "create_theme",
            "description": "Create and apply a new hex color & gradient TUI theme JSON in ~/.local_ai_cli/Themes/. Accepts hex colors and optional layout settings. Consult get_documentation('themes') for layout options.",
            "parameters": {
                "type": "object",
                "properties": {
                    "name": {"type": "string", "description": "Theme slug name (e.g. nord-frost)"},
                    "accent": {"type": "string", "description": "Hex color e.g. #38bdf8"},
                    "user": {"type": "string", "description": "Hex color e.g. #7dd3fc"},
                    "ok": {"type": "string", "description": "Hex color e.g. #22c55e"},
                    "warn": {"type": "string", "description": "Hex color e.g. #eab308"},
                    "err": {"type": "string", "description": "Hex color e.g. #ef4444"},
                    "grad_start": {"type": "string", "description": "Gradient start hex color"},
                    "grad_end": {"type": "string", "description": "Gradient end hex color"},
                    "layout": {
                        "type": "object",
                        "description": "Optional layout settings (header_style, header_align, split_mode, split_ratio, panel_box, prompt_prefix)",
                    }
                },
                "required": ["name", "accent", "grad_start", "grad_end"]
            }
        }
    },
    {
        "type": "function",
        "function": {
            "name": "create_plugin",
            "description": "Create and hot-load a Python Thule plugin in ~/.local_ai_cli/Plugins/ that registers custom tools, /slash commands, lifecycle hooks, or TUI tabs. Consult get_documentation('plugins') for the PluginAPI SDK.",
            "parameters": {
                "type": "object",
                "properties": {
                    "name": {"type": "string", "description": "Plugin slug name (e.g. json-formatter, git-stats)"},
                    "description": {"type": "string", "description": "Short 1-line summary of what the plugin adds"},
                    "code": {"type": "string", "description": "Complete valid Python module code defining PLUGIN_META and def register(api):"}
                },
                "required": ["name", "description", "code"]
            }
        }
    },
    {
        "type": "function",
        "function": {
            "name": "get_context_usage",
            "description": "Inspect the current context window usage (used tokens, num_ctx limit, percentage, message count, and per-role token breakdown).",
            "parameters": {
                "type": "object",
                "properties": {},
                "required": []
            }
        }
    },
    {
        "type": "function",
        "function": {
            "name": "compact_context",
            "description": "Compact the current conversation history (equivalent to /compact) by summarizing older turns into a concise summary to free up context window space. Call whenever context usage is high or before a new phase of work.",
            "parameters": {
                "type": "object",
                "properties": {
                    "focus": {"type": "string", "description": "Optional instructions on what file paths, decisions, or open tasks to preserve in the summary."}
                },
                "required": []
            }
        }
    },
]


def get_all_tabs() -> List[str]:
    plugin_tabs = sorted(
        (spec for slug, spec in PLUGIN_REGISTRY.tabs.items() if slug not in TABS),
        key=lambda s: (s.priority, s.name),
    )
    return list(TABS) + [s.name for s in plugin_tabs]


def get_all_tool_definitions(
    allow_docs_skills: bool = True,
    web_search_enabled: bool = True,
    web_search_mode: str = "auto",
) -> List[Dict[str, Any]]:
    base_tools: List[Dict[str, Any]] = []
    for t in TOOL_DEFINITIONS:
        name = t["function"]["name"]
        if not allow_docs_skills and name in ("get_documentation", "get_skill", "get_skill_resource"):
            continue
        if (not web_search_enabled or web_search_mode == "off") and name in ("web_search", "web_fetch"):
            continue
        if name in ("web_search", "web_fetch") and web_search_mode == "ask":
            t_copy = json.loads(json.dumps(t))
            t_copy["function"]["description"] += " (Requires user approval before running for this model.)"
            base_tools.append(t_copy)
        else:
            base_tools.append(t)
    return base_tools + PLUGIN_REGISTRY.tool_definitions() + MCP_MANAGER.tool_definitions()



def get_system_hardware_info() -> Dict[str, Any]:
    """Collects CPU, RAM, Swap, GPU, and local LLM process telemetry."""
    info: Dict[str, Any] = {
        "cpu_count_logical": 1,
        "cpu_count_physical": 1,
        "cpu_percent": 0.0,
        "load_avg": (0.0, 0.0, 0.0),
        "ram_total_gb": 1.0,
        "ram_used_gb": 0.0,
        "ram_percent": 0.0,
        "swap_total_gb": 0.0,
        "swap_used_gb": 0.0,
        "swap_percent": 0.0,
        "gpus": [],
        "llm_processes": [],
    }
    try:
        import psutil
        info["cpu_count_logical"] = psutil.cpu_count(logical=True) or 1
        info["cpu_count_physical"] = psutil.cpu_count(logical=False) or info["cpu_count_logical"]
        info["cpu_percent"] = psutil.cpu_percent(interval=None)
        try:
            info["load_avg"] = os.getloadavg()
        except Exception:
            pass
        vm = psutil.virtual_memory()
        info["ram_total_gb"] = vm.total / (1024**3)
        info["ram_used_gb"] = vm.used / (1024**3)
        info["ram_percent"] = vm.percent
        sw = psutil.swap_memory()
        info["swap_total_gb"] = sw.total / (1024**3)
        info["swap_used_gb"] = sw.used / (1024**3)
        info["swap_percent"] = sw.percent

        for proc in psutil.process_iter(["pid", "name", "memory_info"]):
            try:
                pname = (proc.info["name"] or "").lower()
                if any(k in pname for k in ["ollama", "strata", "llama", "vllm", "lmstudio", "text-gen"]):
                    mem_mb = proc.info["memory_info"].rss / (1024**2) if proc.info.get("memory_info") else 0
                    info["llm_processes"].append({"pid": proc.info["pid"], "name": proc.info["name"], "mem_mb": mem_mb})
            except Exception:
                pass
    except Exception:
        pass

    # GPU Detection: NVIDIA via nvidia-smi
    gpu_list = []
    try:
        p = subprocess.run(
            ["nvidia-smi", "--query-gpu=name,utilization.gpu,memory.used,memory.total,temperature.gpu", "--format=csv,noheader,nounits"],
            capture_output=True, text=True, timeout=1.0
        )
        if p.returncode == 0:
            for line in p.stdout.strip().splitlines():
                parts = [x.strip() for x in line.split(",")]
                if len(parts) >= 5:
                    gpu_list.append({
                        "type": "nvidia",
                        "name": parts[0],
                        "gpu_pct": float(parts[1]),
                        "vram_used_mb": float(parts[2]),
                        "vram_total_mb": float(parts[3]),
                        "temp_c": float(parts[4]),
                    })
    except Exception:
        pass

    # GPU Detection: AMD via sysfs
    if not gpu_list:
        for card_dev in sorted(Path("/sys/class/drm").glob("card[0-9]*/device")):
            try:
                busy_file = card_dev / "gpu_busy_percent"
                vram_used_file = card_dev / "mem_info_vram_used"
                vram_total_file = card_dev / "mem_info_vram_total"
                if vram_total_file.exists():
                    v_tot = int(vram_total_file.read_text().strip()) / (1024**2)
                    v_used = int(vram_used_file.read_text().strip()) / (1024**2) if vram_used_file.exists() else 0
                    g_pct = int(busy_file.read_text().strip()) if busy_file.exists() else 0
                    card_name = "AMD Radeon GPU"
                    try:
                        pci = subprocess.run(["lspci"], capture_output=True, text=True, timeout=1.0)
                        for ln in pci.stdout.splitlines():
                            if any(k in ln.lower() for k in ["vga", "3d", "display"]) and "amd" in ln.lower():
                                card_name = ln.split(":")[-1].strip()
                                break
                    except Exception:
                        pass
                    gpu_list.append({
                        "type": "amd",
                        "name": card_name,
                        "gpu_pct": g_pct,
                        "vram_used_mb": v_used,
                        "vram_total_mb": v_tot,
                    })
            except Exception:
                pass

    info["gpus"] = gpu_list
    return info


THINKING_LEVELS = ("off", "low", "medium", "high")
THINKING_BUDGETS = {
    "off": 0,
    "low": 1024,
    "medium": 4096,
    "high": 16384,
}


def apply_thinking_payload(provider: str, model: str, level: str, payload: Dict[str, Any]) -> Dict[str, Any]:
    lvl = (level or "medium").strip().lower()
    if lvl not in THINKING_LEVELS:
        lvl = "medium"
    prov = (provider or "").strip().lower()
    m_low = (model or "").strip().lower()

    if prov == "ollama":
        opts = payload.setdefault("options", {})
        if lvl == "off":
            payload["think"] = False
        else:
            payload["think"] = True if lvl in ("medium", "high") else False
            if any(k in m_low for k in ("r1", "qwq", "qwen3", "gpt-oss", "thinking")):
                payload["think"] = True
            base_predict = int(opts.get("num_predict", payload.get("max_tokens", 2048)) or 2048)
            mult = {"low": 1.0, "medium": 1.5, "high": 2.5}[lvl]
            opts["num_predict"] = max(base_predict, int(2048 * mult))
    elif prov == "strata":
        if lvl == "off":
            payload["reasoning_effort"] = "none"
            ctk = dict(payload.get("chat_template_kwargs") or {})
            ctk["enable_thinking"] = False
            payload["chat_template_kwargs"] = ctk
        else:
            payload["reasoning_effort"] = lvl
            min_tok = {"low": 4096, "medium": 8192, "high": 16384}[lvl]
            payload["max_tokens"] = max(int(payload.get("max_tokens", 4096) or 4096), min_tok)
    elif prov == "anthropic":
        if lvl == "off":
            payload.pop("thinking", None)
        else:
            budget = THINKING_BUDGETS[lvl]
            payload["thinking"] = {"type": "enabled", "budget_tokens": budget}
            if int(payload.get("max_tokens", 4096)) <= budget:
                payload["max_tokens"] = budget + 4096
    else:
        if lvl == "off":
            payload.pop("reasoning_effort", None)
        else:
            payload["reasoning_effort"] = lvl
    return payload


class LocalAICLI:
    def __init__(self) -> None:
        seed_defaults()
        self.config = Config.load()
        self.console = Console(theme=self._rich_theme())
        PLUGIN_REGISTRY.bind_cli(self)
        PLUGIN_REGISTRY.reload(self.config.disabled_plugins)
        MCP_MANAGER.reload()
        self._pending_halt_result: Optional[PluginToolResult] = None
        self.active_tab = "prompt"
        self.chat_items: List[Any] = []
        self.thoughts: List[str] = []
        self.prompt_tokens = 0
        self.completion_tokens = 0
        self._last_request_prompt_tokens = 0
        self._active_convo: Optional[List[Dict[str, Any]]] = None
        self.messages: List[Dict[str, Any]] = []
        self.prompt_history: List[str] = []
        self.scroll_offset = 0
        self.session_id = datetime.now().strftime("session-%Y%m%d-%H%M%S")
        self.session_name = "default"
        self.pending_images: List[Dict[str, Any]] = []
        self.pending_image_names: List[str] = []
        self._pending_tool_images: List[Tuple[str, Dict[str, Any]]] = []
        self._auto_resolved_mode: str = "default"
        self._last_nav_hits: List[Tuple[int, int, str]] = []
        self._tab_scroll_offset: int = 0
        self._chat_line_cache: Dict[Tuple[int, int, str, Any], List[str]] = {}
        self._last_scroll_ts: float = 0.0
        self._last_scroll_dir: int = 0
        self._scroll_accel_level: float = 0.0
        self._last_split_hits: List[Tuple[int, int, int, int, int]] = []
        self._active_spinners: List[Dict[str, Any]] = []
        self._spinner_task: Optional[asyncio.Task] = None
        self._spinner_seq = 0
        self._spinner_rendered_lines = 0
        self.tasks: List[Dict[str, str]] = []
        self._step_activity: str = ""
        self._tasks_finalized: bool = False
        self.checkpoints: List[Dict[str, Any]] = []
        self.redo_stack: List[Dict[str, Any]] = []
        self._input_anchor_row = 0
        self._last_input_visual_rows = 1
        self._pause_esc_watcher = False
        self._in_alt_screen = False
        self._prompt_screen_initialized = False
        self._prompt_needs_full_redraw = True
        self._committed_chat_count = 0
        self._committed_last_snapshot: Optional[Tuple[Any, ...]] = None
        self._prompt_header_sig: Optional[Tuple[Any, ...]] = None
        self._last_prompt_width = 0
        self._zone_cursor_row = 0
        self._zone_total_rows = 0
        self._streaming_block: Optional[Any] = None

    def _hide_pre_thule_scrollback(self) -> None:
        """Clear visible display and erase pre-Thule scrollback buffer on main screen."""
        _write_stdout_all("\033[H\033[2J\033[3J")

    def _enter_alt_screen(self, enable_mouse: bool = True) -> None:
        global _IN_ALT_SCREEN
        mouse_seq = "\033[?1000h\033[?1006h" if (enable_mouse and self.config.mouse_support) else "\033[?1006l\033[?1000l"
        if not self._in_alt_screen:
            _write_stdout_all(f"\033[?1049h\033[?25l\033[H\033[2J{mouse_seq}")
            self._in_alt_screen = True
            _IN_ALT_SCREEN = True
        else:
            _write_stdout_all(mouse_seq)

    def _enter_main_screen(self) -> None:
        global _IN_ALT_SCREEN
        if getattr(self.config, "sticky_topbar", False):
            mouse_seq = "\033[?1000h\033[?1006h" if self.config.mouse_support else "\033[?1006l\033[?1000l"
            if not self._in_alt_screen:
                _write_stdout_all(f"\033[?1049h\033[?2004h{mouse_seq}")
                self._in_alt_screen = True
                _IN_ALT_SCREEN = True
            else:
                _write_stdout_all(mouse_seq)
            return
        if self._in_alt_screen or _IN_ALT_SCREEN:
            _write_stdout_all("\033[?1006l\033[?1000l\033[?1049l")
            self._in_alt_screen = False
            _IN_ALT_SCREEN = False
        else:
            _write_stdout_all("\033[?1006l\033[?1000l")

    def _alt_screen_overlay(self, enable_mouse: bool = True):
        cli = self
        class _OverlayCtx:
            def __init__(self) -> None:
                self._entered = False
            def __enter__(self) -> None:
                if not cli._in_alt_screen:
                    cli._enter_alt_screen(enable_mouse=enable_mouse)
                    self._entered = True
                elif enable_mouse and cli.config.mouse_support:
                    _write_stdout_all("\033[?1000h\033[?1006h")
            def __exit__(self, exc_type, exc, tb) -> None:
                if self._entered:
                    cli._enter_main_screen()
        return _OverlayCtx()

    def _invalidate_prompt_screen(self) -> None:
        self._prompt_needs_full_redraw = True
        self._prompt_screen_initialized = False

    @property
    def colors(self) -> Any:
        themes = load_themes()
        d = themes.get(self.config.theme, DEFAULT_THEME)
        class _CallableDict(dict):
            def __call__(self_d):
                return self_d
        return _CallableDict(d)

    @colors.setter
    def colors(self, value: Any) -> None:
        self._colors_cache = value

    @property
    def layout(self) -> Dict[str, Any]:
        return sanitize_layout(self.colors.get("layout"))

    def _box_style(self) -> Any:
        return BOX_STYLES.get(self.layout.get("panel_box", "rounded"), ROUNDED)

    def _border_color(self) -> str:
        return str(self.colors.get("border") or "#444444")

    def _muted_color(self) -> str:
        return str(self.colors.get("muted") or "#7a7a7a")

    def _table_box(self) -> Any:
        return TABLE_BOX_STYLES.get(self.layout.get("table_box", "rounded"), ROUNDED)

    def _rule(self, title: str = "") -> Rule:
        return Rule(title, style=self._border_color())

    def _rich_theme(self) -> RichTheme:
        c = self.colors
        bdr = self._border_color()
        return RichTheme(
            {
                "rule.line": bdr,
                "markdown.hr": bdr,
                "markdown.table.border": bdr,
                "markdown.table.header": "bold",
                "markdown.h1": f"bold {c['accent']}",
                "markdown.h2": f"bold {c['user']}",
                "markdown.h3": "bold",
                "markdown.link": c["user"],
                "markdown.link_url": self._muted_color(),
                "markdown.code": f"{c['grad_start']} on #1b1b1e",
                "markdown.item.bullet": self._muted_color(),
                "markdown.item.number": self._muted_color(),
            }
        )

    def _markdown(self, text: str) -> ThuleMarkdown:
        ThuleTableElement.border_style = self._border_color()
        ThuleTableElement.box_style = self._table_box()
        return ThuleMarkdown(text)

    def _render_diff_block(self, title: str, old_text: str, new_text: str, max_rows: int = 80) -> SplitDiffRenderable:
        return SplitDiffRenderable(
            title=title,
            old_text=old_text,
            new_text=new_text,
            colors=self.colors,
            diff_style=self.layout.get("diff_style", "split"),
            max_rows=max_rows,
        )

    def _effective_execution_mode(self) -> str:
        raw = str(getattr(self.config, "execution_mode", "default") or "default").lower()
        if raw == "auto":
            sub = str(getattr(self, "_auto_resolved_mode", "default") or "default").lower()
            return sub if sub in ("default", "build", "plan") else "default"
        return raw if raw in ("default", "build", "plan") else "default"

    @staticmethod
    def _classify_auto_mode(prompt_text: str) -> str:
        low = (prompt_text or "").strip().lower()
        if not low:
            return "default"
        plan_hits = (
            "plan", "design", "architect", "architecture", "audit", "review",
            "analyze", "analyse", "investigate", "inspect", "read-only", "don't edit",
            "do not edit", "roadmap", "proposal", "strategy", "how should",
        )
        build_hits = (
            "implement", "build", "fix", "edit", "write", "create", "add ",
            "update ", "refactor", "delete", "remove ", "modify", "change ",
            "patch", "install", "run ", "test ", "make ", "convert", "migrate",
        )
        has_plan = any(k in low for k in plan_hits)
        has_build = any(k in low for k in build_hits)
        if has_plan and not has_build:
            return "plan"
        if has_build:
            return "build"
        return "default"

    def _cycle_execution_mode(self) -> str:
        cur = str(getattr(self.config, "execution_mode", "default") or "default").lower()
        if cur not in EXECUTION_MODES:
            cur = "default"
        nxt = EXECUTION_MODES[(EXECUTION_MODES.index(cur) + 1) % len(EXECUTION_MODES)]
        self.config.execution_mode = nxt
        self.config.save()
        return nxt

    def _mode_badge_markup(self) -> str:
        c = self.colors
        cur = str(getattr(self.config, "execution_mode", "default") or "default").lower()
        if cur == "auto":
            sub = self._effective_execution_mode()
            return f"[{c['warn']}]auto[/][dim]({sub})[/]"
        if cur == "build":
            return f"[{c['accent']}]build[/]"
        if cur == "plan":
            return f"[{c['user']}]plan[/]"
        return "[dim]default[/]"

    def _align_renderable(self, renderable: Any, align_mode: Optional[str] = None) -> Any:
        mode = (align_mode or self.layout.get("header_align", "center")).lower()
        if mode == "left":
            return Align.left(renderable)
        if mode == "right":
            return Align.right(renderable)
        return Align.center(renderable)

    def _header_row_count(self) -> int:
        ly = self.layout
        if ly.get("header_style") == "antigravity":
            return 8 if ly.get("header_rule", "line") != "none" else 7
        rows = 1
        if ly.get("header_rule", "line") != "none":
            rows += 1
        return rows

    def _begin_sync_frame(self) -> None:
        self._frame_buf: List[str] = ["\033[?2026h\033[?25l\033[H"]
        self._orig_stdout = sys.stdout

        class _FrameStream:
            def __init__(self, chunks: List[str]) -> None:
                self._chunks = chunks
            def write(self, s: str) -> int:
                if s:
                    self._chunks.append(s.replace("\r\n", "\n").replace("\n", "\033[K\r\n"))
                return len(s)
            def flush(self) -> None:
                pass
            def isatty(self) -> bool:
                return True

        sys.stdout = _FrameStream(self._frame_buf)  # type: ignore[assignment]
        self.console.file = sys.stdout

    def _end_sync_frame(self, restore_cursor: bool = False) -> None:
        if hasattr(self, "_orig_stdout") and self._orig_stdout is not None:
            sys.stdout = self._orig_stdout
            self.console.file = sys.stdout
            self._orig_stdout = None
        if getattr(self, "_frame_buf", None):
            self._frame_buf.append("\033[?25h" if restore_cursor else "\033[?25l")
            self._frame_buf.append("\033[?2026l")
            payload = "".join(self._frame_buf).encode("utf-8", errors="replace")
            self._frame_buf = []
            os.write(sys.stdout.fileno(), payload)

    def clear(self) -> None:
        sys.stdout.write("\033[H\033[J\033[?25l")
        sys.stdout.flush()

    def resolve_endpoint(self, agent: AgentDef) -> tuple[str, str, str, str]:
        provider = (agent.provider.strip() or self.config.provider).lower()
        model = agent.model.strip() or self.config.model
        if ":" in model and model.split(":", 1)[0].lower() in KNOWN_PROVIDERS:
            provider, model = model.split(":", 1)[0].lower(), model.split(":", 1)[1].strip()
        if agent.base_url.strip():
            base_url = agent.base_url.strip().rstrip("/")
        elif provider != self.config.provider:
            preset = next((p for p in PROVIDER_PRESETS if p["id"] == provider), None)
            base_url = (preset["url"] if preset else self.config.base_url).rstrip("/")
        else:
            base_url = self.config.base_url.rstrip("/")
        if agent.api_key.strip():
            api_key = agent.api_key.strip()
        elif provider == "gemini":
            api_key = (self.config.api_key if self.config.provider == "gemini" else "") or os.environ.get("GEMINI_API_KEY", "")
        elif provider == "openrouter":
            api_key = self._get_openrouter_api_key()
        elif provider == "trustedrouter":
            api_key = self._get_trustedrouter_api_key()
        elif provider == "openai":
            api_key = (self.config.api_key if self.config.provider == "openai" else "") or os.environ.get("OPENAI_API_KEY", "")
        else:
            api_key = self.config.api_key if provider == self.config.provider else ""
        return provider, base_url, api_key, model

    def save_session(self) -> None:
        if not self.messages and not self.tasks:
            return
        SESSIONS_DIR.mkdir(parents=True, exist_ok=True)
        title = "untitled"
        for m in self.messages:
            if m.get("role") == "user":
                u_txt = _message_content_to_text(m.get("content")).strip()
                if u_txt:
                    title = u_txt.splitlines()[0][:50]
                break
        if self.session_name and self.session_name != "default":
            title = self.session_name
        payload = {
            "id": self.session_id,
            "name": self.session_name,
            "title": title,
            "cwd": str(Path.cwd()),
            "model": f"{self.config.provider}:{self.config.model}",
            "updated": datetime.now().strftime("%Y-%m-%d %H:%M:%S"),
            "messages": self.messages,
            "roadmap": list(self.tasks),
            "prompt_tokens": self.prompt_tokens,
            "completion_tokens": self.completion_tokens,
        }
        _atomic_write_text(SESSIONS_DIR / f"{self.session_id}.json", json.dumps(payload, indent=2))

    def fork_current_session(self, fork_name: str = "") -> str:
        import copy as _cp
        new_id = datetime.now().strftime("session-%Y%m%d-%H%M%S") + f"-{os.urandom(2).hex()}"
        parent_id = self.session_id
        self.session_id = new_id
        self.session_name = fork_name.strip() or f"fork-of-{parent_id[-6:]}"
        self.messages = _cp.deepcopy(self.messages)
        self.save_session()
        return new_id

    def new_session(self) -> None:
        """Start a fresh, clean chat session."""
        self.save_session()
        self.chat_items.clear()
        self.messages.clear()
        self.scroll_offset = 0
        self._invalidate_prompt_screen()
        self.session_id = datetime.now().strftime("session-%Y%m%d-%H%M%S")
        self.session_name = "default"
        self.prompt_tokens = 0
        self.completion_tokens = 0
        self._last_request_prompt_tokens = 0
        self._active_convo: Optional[List[Dict[str, Any]]] = None
        self.tasks.clear()
        self._tasks_finalized = False
        self._step_activity = ""
        if hasattr(self, "checkpoints"):
            self.checkpoints.clear()

    def load_session_data(self, f: Path, data: dict) -> None:
        """Load session state from parsed JSON data."""
        self.save_session()
        self.session_id = data.get("id", f.stem)
        self.session_name = data.get("name", "default")
        self.messages = list(data.get("messages", []))
        self.tasks = [
            {"title": str(t.get("title", "")), "status": str(t.get("status", "pending"))}
            for t in (data.get("roadmap") or data.get("tasks") or [])
            if isinstance(t, dict) and str(t.get("title", "")).strip()
        ]
        self._tasks_finalized = bool(self.tasks) and all(
            t.get("status") in ("done", "skipped", "failed") for t in self.tasks
        )
        self._step_activity = ""
        self.prompt_tokens = data.get("prompt_tokens", 0)
        self.completion_tokens = data.get("completion_tokens", 0)
        self._last_request_prompt_tokens = self.estimate_convo_tokens(self.messages)
        self.chat_items.clear()
        self.scroll_offset = 0
        self._invalidate_prompt_screen()
        for m in self.messages:
            role = m.get("role")
            content = _message_content_to_text(m.get("content")).strip()
            if role == "user" and content:
                if content.startswith("[Attached ") and "loaded by tool:" in content:
                    self.chat_items.append(f"[dim]{markup_escape(content.splitlines()[0][:120])}[/]")
                else:
                    if self.chat_items:
                        self.chat_items.append(self._rule())
                    self.chat_items.append(self._format_user_chat_item(content))
            elif role == "assistant" and content:
                self.chat_items.append(f"[{self.colors['grad_start']}]{self.config.active_name}:[/]")
                self.chat_items.append(self._markdown(content))
        saved_model = data.get("model", "")
        if saved_model:
            if ":" in saved_model:
                parts = saved_model.split(":", 1)
                self.config.provider = parts[0]
                self.config.model = parts[1]
            else:
                self.config.model = saved_model

    @staticmethod
    def _format_relative_time(ts: float) -> str:
        now = time.time()
        diff = max(0, int(now - ts))
        if diff < 60:
            return "just now"
        if diff < 3600:
            return f"{diff // 60}m ago"
        if diff < 86400:
            return f"{diff // 3600}h ago"
        if diff < 7 * 86400:
            return f"{diff // 86400}d ago"
        dt = datetime.fromtimestamp(ts)
        if dt.year == datetime.now().year:
            return dt.strftime("%b %d")
        return dt.strftime("%Y-%m-%d")

    @_with_alt_screen_overlay(enable_mouse=True)
    def select_session_menu(self, header_fn=None, centered: bool = True, title: str = "Select Chat Session") -> bool:
        """
        Polished interactive session picker UI with rounded table, relative timestamps,
        active-session badge, live preview panel, '/' search filter, and '[d]' delete.
        """
        self._ensure_sane_tty()

        h_fn = header_fn or self.render_startup_banner
        is_startup = h_fn == self.render_startup_banner
        heading = title.rstrip(":").upper()
        home_str = str(Path.home())

        def _load_rows() -> List[Dict[str, Any]]:
            SESSIONS_DIR.mkdir(parents=True, exist_ok=True)
            files = sorted(
                SESSIONS_DIR.glob("*.json"),
                key=lambda p: p.stat().st_mtime,
                reverse=True,
            )
            cur_cwd_short = str(Path.cwd()).replace(home_str, "~")
            rows: List[Dict[str, Any]] = [
                {
                    "kind": "new",
                    "id": "",
                    "file": None,
                    "data": {},
                    "title": "+ New Chat Session",
                    "model": f"{self.config.provider}/{self.config.model}",
                    "model_short": self.config.model,
                    "turns": "new",
                    "rel_time": "now",
                    "updated_full": "Start fresh",
                    "cwd": cur_cwd_short,
                    "preview": f"Start a fresh conversation in {cur_cwd_short} with {self.config.provider}/{self.config.model}",
                    "tokens": 0,
                    "active": False,
                }
            ]
            for f in files[:50]:
                try:
                    st = f.stat()
                    data = json.loads(f.read_text(encoding="utf-8"))
                    s_id = data.get("id") or f.stem
                    s_title = (data.get("title") or data.get("name") or f.stem).strip().replace("\n", " ")
                    msgs = data.get("messages", [])
                    user_msgs = [
                        _message_content_to_text(m.get("content")).strip().replace("\n", " ")
                        for m in msgs
                        if m.get("role") == "user" and _message_content_to_text(m.get("content")).strip()
                    ]
                    turns = len(user_msgs) or len(msgs)
                    last_preview = user_msgs[-1] if user_msgs else "(empty session)"
                    model_str = data.get("model", "")
                    model_short = model_str.split(":", 1)[-1] if model_str else "—"
                    cwd_raw = data.get("cwd", "")
                    cwd_short = cwd_raw.replace(home_str, "~") if cwd_raw else "—"
                    updated_full = data.get("updated") or datetime.fromtimestamp(st.st_mtime).strftime("%Y-%m-%d %H:%M")
                    tokens = int(data.get("prompt_tokens", 0) or 0) + int(data.get("completion_tokens", 0) or 0)
                    rows.append(
                        {
                            "kind": "session",
                            "id": s_id,
                            "file": f,
                            "data": data,
                            "title": s_title,
                            "model": model_str or "—",
                            "model_short": model_short,
                            "turns": str(turns),
                            "rel_time": self._format_relative_time(st.st_mtime),
                            "updated_full": updated_full,
                            "cwd": cwd_short,
                            "preview": last_preview,
                            "tokens": tokens,
                            "active": bool(self.session_id and s_id == self.session_id),
                        }
                    )
                except Exception:
                    rows.append(
                        {
                            "kind": "session",
                            "id": f.stem,
                            "file": f,
                            "data": {},
                            "title": f.stem,
                            "model": "—",
                            "model_short": "—",
                            "turns": "?",
                            "rel_time": "—",
                            "updated_full": "—",
                            "cwd": "—",
                            "preview": "(unable to parse session metadata)",
                            "tokens": 0,
                            "active": bool(self.session_id and f.stem == self.session_id),
                        }
                    )
            return rows

        all_rows = _load_rows()
        idx = 0
        scroll = 0
        filter_q = ""
        filtering = False
        confirm_delete = False
        status_note = ""

        while True:
            if filter_q:
                q_low = filter_q.lower()
                filtered = [
                    r for r in all_rows
                    if r["kind"] == "new"
                    or q_low in r["title"].lower()
                    or q_low in r["model"].lower()
                    or q_low in r["cwd"].lower()
                    or q_low in r["preview"].lower()
                ]
            else:
                filtered = all_rows

            if not filtered:
                filtered = all_rows[:1]
            idx = max(0, min(idx, len(filtered) - 1))

            self.clear()
            h_fn()

            w = max(64, self.console.width)
            h = max(16, self.console.height)
            header_rows = (12 if h < 30 else 16) if is_startup else 4
            show_preview_panel = (h - header_rows) >= 14
            # Reserve rows for title (1), table chrome (4), preview panel (4) or detail (1), footer (2)
            reserved_rows = header_rows + (11 if show_preview_panel else 8)
            max_rows = max(3, h - reserved_rows)

            if idx < scroll:
                scroll = idx
            elif idx >= scroll + max_rows:
                scroll = idx - max_rows + 1
            scroll = max(0, min(scroll, max(0, len(filtered) - max_rows)))
            visible = filtered[scroll : scroll + max_rows]

            saved_count = max(0, len(all_rows) - 1)
            if filtering:
                sub = f"filter: /{filter_q}_"
            elif filter_q:
                sub = f"filter: '{filter_q}' · {max(0, len(filtered) - 1)} of {saved_count} saved"
            elif saved_count == 0:
                sub = "no saved sessions yet"
            elif saved_count == 1:
                sub = "1 saved session"
            else:
                sub = f"{saved_count} saved sessions"

            title_str = f"{heading}  ({sub})"
            self.console.print(
                Align.center(
                    universal_gradient_text(
                        title_str,
                        self.colors,
                        max(0, (w - len(title_str)) // 2),
                        w,
                        bold=True,
                    )
                )
            )

            table_w = min(max(62, w - 8), 112)
            # 5 cols: 6 borders + 10 padding (1 each side) + 2 pointer col = 18 chars fixed
            inner_cols_w = max(44, table_w - 18)
            c_turns_w = 6
            c_time_w = 10
            c_model_w = max(14, min(26, int(inner_cols_w * 0.28)))
            c_title_w = max(20, inner_cols_w - c_turns_w - c_time_w - c_model_w)

            table = Table(
                box=self._table_box(),
                border_style=self._border_color(),
                header_style="bold",
                expand=False,
                padding=(0, 1),
            )
            table.add_column("", width=2, no_wrap=True)
            table.add_column("Session", width=c_title_w, no_wrap=True, overflow="ellipsis")
            table.add_column("Model", width=c_model_w, no_wrap=True, overflow="ellipsis")
            table.add_column("Turns", width=c_turns_w, justify="right", no_wrap=True)
            table.add_column("Updated", width=c_time_w, justify="right", no_wrap=True)

            for off, row in enumerate(visible):
                real_i = scroll + off
                sel = real_i == idx
                ptr = Text("›" if sel else " ", style=f"bold {self.colors['grad_start']}" if sel else "dim")

                if row["kind"] == "new":
                    title_cell = Text()
                    title_cell.append("✦ ", style=f"bold {self.colors['ok']}")
                    title_cell.append(
                        "New Chat Session",
                        style=f"bold {self.colors['grad_start']}" if sel else f"bold {self.colors['ok']}",
                    )
                    model_cell = Text(row["model_short"], style="bold" if sel else "dim")
                    turns_cell = Text("new", style=self.colors["ok"])
                    time_cell = Text("ready", style=self.colors["ok"] if sel else "dim")
                else:
                    title_cell = Text()
                    if row["active"]:
                        title_cell.append("● ", style=f"bold {self.colors['ok']}")
                    title_cell.append(
                        row["title"],
                        style=f"bold {self.colors['grad_start']}" if sel else "",
                    )
                    if row["active"]:
                        title_cell.append(" [active]", style=f"dim {self.colors['ok']}")
                    model_cell = Text(
                        row["model_short"],
                        style=f"bold {self.colors['grad_end']}" if sel else self.colors["grad_end"],
                    )
                    turns_cell = Text(row["turns"], style="bold" if sel else "dim")
                    time_cell = Text(row["rel_time"], style="bold" if sel else "dim")

                table.add_row(ptr, title_cell, model_cell, turns_cell, time_cell)

            self.console.print(Align.center(table))

            cur = filtered[idx]
            if confirm_delete and cur["kind"] == "session":
                del_msg = Text()
                del_msg.append("Delete session ", style=f"bold {self.colors['warn']}")
                del_msg.append(f"'{cur['title'][:42]}'", style="bold")
                del_msg.append("? Press ", style=f"{self.colors['warn']}")
                del_msg.append("[y]", style=f"bold {self.colors['err']}")
                del_msg.append(" to confirm or any other key to cancel.", style="dim")
                self.console.print(
                    Align.center(
                        Panel(
                            del_msg,
                            box=ROUNDED,
                            border_style=self.colors["warn"],
                            width=table_w,
                            padding=(0, 2),
                        )
                    )
                )
            elif show_preview_panel:
                preview_lines: List[Text] = []
                meta_t = Text()
                meta_t.append("dir: ", style="dim")
                meta_t.append(cur["cwd"], style=self.colors["grad_end"] if cur["kind"] == "session" else "dim")
                meta_t.append("   ·   ", style="dim")
                meta_t.append(cur["updated_full"], style="dim")
                if cur["tokens"]:
                    tok_k = f"{cur['tokens'] / 1000:.1f}k" if cur["tokens"] >= 1000 else str(cur["tokens"])
                    meta_t.append(f"   ·   {tok_k} tokens", style="dim")
                if status_note:
                    meta_t.append(f"   ·   {status_note}", style=self.colors["ok"])
                preview_lines.append(meta_t)

                snippet_w = max(32, table_w - 10)
                snip = cur["preview"]
                if len(snip) > snippet_w:
                    snip = snip[: snippet_w - 1] + "…"
                snip_t = Text()
                snip_t.append("› " if cur["kind"] == "session" else "  ", style=self.colors["grad_start"])
                snip_t.append(snip, style="" if cur["kind"] == "session" else "dim")
                preview_lines.append(snip_t)

                self.console.print(
                    Align.center(
                        Panel(
                            Group(*preview_lines),
                            box=ROUNDED,
                            border_style="dim",
                            width=table_w,
                            padding=(0, 2),
                        )
                    )
                )
            else:
                detail_txt = f"{cur['cwd']} · {cur['preview'][: max(20, w - 36)]}"
                if status_note:
                    detail_txt = f"{status_note}  |  {detail_txt}"
                sys.stdout.write(f"\033[{h - 2};1H\033[K")
                sys.stdout.flush()
                self.console.print(Align.center(Text(detail_txt, style="dim")), end="")

            page_info = ""
            if len(filtered) > max_rows:
                up_m = "▲ " if scroll > 0 else "  "
                dn_m = " ▼" if (scroll + max_rows) < len(filtered) else "  "
                page_info = f"{up_m}{scroll + 1}–{scroll + len(visible)} of {len(filtered)}{dn_m}   |   "

            sys.stdout.write(f"\033[{h - 1};1H\033[K")
            sys.stdout.flush()
            self.console.print(
                Align.center(
                    Text(
                        f"{page_info}[↑/↓] Select   [Enter] Open   [n] New   [/] Search   [d] Delete   [Esc] Cancel",
                        style="dim",
                    )
                ),
                end="",
            )

            key = read_key()
            status_note = ""
            if key == "RESIZE":
                continue

            if confirm_delete:
                confirm_delete = False
                if key in ("y", "Y") and cur["kind"] == "session" and cur["file"] is not None:
                    try:
                        cur["file"].unlink(missing_ok=True)
                        status_note = f"Deleted '{cur['title'][:28]}'"
                    except Exception:
                        status_note = "Could not delete session"
                    all_rows = _load_rows()
                    idx = max(0, min(idx, len(all_rows) - 1))
                continue

            if filtering:
                if key in ("ENTER",):
                    filtering = False
                elif key == "ESC":
                    filtering = False
                    filter_q = ""
                    idx = 0
                    scroll = 0
                elif key == "BACKSPACE":
                    filter_q = filter_q[:-1]
                    idx = 0
                    scroll = 0
                elif len(key) == 1 and key.isprintable():
                    filter_q += key
                    idx = 0
                    scroll = 0
                continue

            if key in ("UP", "WHEEL_UP"):
                idx = (idx - 1) % len(filtered)
            elif key in ("DOWN", "WHEEL_DOWN"):
                idx = (idx + 1) % len(filtered)
            elif key == "PGUP":
                idx = max(0, idx - max_rows)
            elif key == "PGDN":
                idx = min(len(filtered) - 1, idx + max_rows)
            elif key == "HOME":
                idx = 0
            elif key == "END":
                idx = len(filtered) - 1
            elif key == "/":
                filtering = True
                filter_q = ""
                idx = 0
                scroll = 0
            elif key in ("n", "N"):
                self.new_session()
                return True
            elif key in ("d", "D", "DEL"):
                if filtered[idx]["kind"] == "session":
                    confirm_delete = True
            elif key == "ENTER":
                chosen = filtered[idx]
                if chosen["kind"] == "new":
                    self.new_session()
                    return True
                f = chosen["file"]
                data = chosen["data"]
                if not data and f is not None:
                    try:
                        data = json.loads(f.read_text(encoding="utf-8"))
                    except Exception:
                        data = {}
                if f is not None:
                    self.load_session_data(f, data)
                return True
            elif key in ("ESC", "q", "Q"):
                if filter_q:
                    filter_q = ""
                    idx = 0
                    scroll = 0
                    continue
                if not self.session_id:
                    self.new_session()
                return False

    def _notify_turn_finished(self, elapsed_sec: float, summary: str) -> None:
        if not self.config.notify_long_turns:
            return
        if elapsed_sec < max(1, int(self.config.notify_threshold_sec)):
            return
        try:
            sys.stdout.write("\a")
            sys.stdout.flush()
        except Exception:
            pass
        title = f"Thule finished ({elapsed_sec:.1f}s)"
        body = (summary or "Agent turn complete").strip()[:140]
        if shutil.which("notify-send"):
            try:
                subprocess.Popen(["notify-send", "-a", "Thule CLI", title, body], stdout=subprocess.DEVNULL, stderr=subprocess.DEVNULL)
            except Exception:
                pass
        elif shutil.which("osascript"):
            try:
                subprocess.Popen(["osascript", "-e", f'display notification "{body}" with title "{title}"'], stdout=subprocess.DEVNULL, stderr=subprocess.DEVNULL)
            except Exception:
                pass

    def _handle_global_mouse_click(self, col: int, row: int) -> Optional[str]:
        if not self.config.mouse_support:
            return None
        for x1, x2, tab_name in getattr(self, "_last_nav_hits", []):
            if row in (1, 2) and x1 <= col <= x2:
                if tab_name == "__SCROLL_LEFT__":
                    self.switch_tab(-1)
                    return f"TAB:{self.active_tab}"
                if tab_name == "__SCROLL_RIGHT__":
                    self.switch_tab(1)
                    return f"TAB:{self.active_tab}"
                self.active_tab = tab_name
                return f"TAB:{tab_name}"
        for r_y1, r_y2, c_x1, c_x2, item_idx in getattr(self, "_last_split_hits", []):
            if r_y1 <= row <= r_y2 and c_x1 <= col <= c_x2:
                return f"ROW:{item_idx}"
        return None

    def _ensure_sane_tty(self) -> None:

        if os.name == "nt":
            return
        try:
            fd = sys.stdin.fileno()
            attrs = termios.tcgetattr(fd)
            attrs[1] |= (termios.OPOST | termios.ONLCR)
            attrs[3] |= termios.ISIG
            termios.tcsetattr(fd, termios.TCSADRAIN, attrs)
        except Exception:
            pass

    @_with_alt_screen_overlay(enable_mouse=True)
    def _get_openrouter_api_key(self) -> str:
        return (
            (self.config.openrouter_api_key or "").strip()
            or (self.config.api_key.strip() if self.config.provider == "openrouter" else "")
            or os.environ.get("OPENROUTER_API_KEY", "").strip()
        )

    def _get_trustedrouter_api_key(self) -> str:
        return (
            (self.config.trustedrouter_api_key or "").strip()
            or (self.config.api_key.strip() if self.config.provider == "trustedrouter" else "")
            or os.environ.get("TRUSTEDROUTER_API_KEY", "").strip()
        )

    def select_menu(
        self,
        title: str,
        options: List[str],
        header_fn=None,
        centered: bool = False,
        searchable: bool = False,
    ) -> int:
        self._ensure_sane_tty()
        idx = 0
        scroll = 0
        query = ""
        while True:
            self.clear()
            if header_fn:
                header_fn()

            if searchable and query:
                ql = query.lower()
                filtered: List[Tuple[int, str]] = [(i, o) for i, o in enumerate(options) if ql in o.lower()]
            else:
                filtered = list(enumerate(options))

            if not filtered:
                idx = 0
                scroll = 0
            else:
                idx = max(0, min(idx, len(filtered) - 1))

            w = self.console.width
            h = max(14, self.console.height)
            # Reserve rows for pinned logo/header (~13-17 rows), title (2), scroll indicators (2), and bottom grey footer (2)
            header_rows = (12 if h < 30 else 16) if header_fn == self.render_startup_banner else (4 if header_fn else 1)
            extra_rows = 1 if searchable else 0
            visible_rows = max(4, h - header_rows - 6 - extra_rows)

            if idx < scroll:
                scroll = idx
            elif idx >= scroll + visible_rows:
                scroll = idx - visible_rows + 1

            window = filtered[scroll : scroll + visible_rows]
            has_above = scroll > 0
            has_below = (scroll + visible_rows) < len(filtered)
            hint_str = (
                "[Type to filter · ↑/↓ or Scroll to move · Enter to select · Esc to clear/cancel]"
                if searchable
                else "[↑/↓ or Scroll to move · Enter to select · Esc to cancel]"
            )

            if centered:
                self.console.print(Align.center(Text(title, style="bold")))
                if searchable:
                    q_disp = f"Filter: {query}▌ ({len(filtered)}/{len(options)})" if query else f"Filter: (type to search {len(options)} items)"
                    self.console.print(Align.center(Text(q_disp, style=self.colors["accent"] if query else "dim")))
                if has_above:
                    self.console.print(Align.center(Text(f"↑ {scroll} more above", style="dim")))
                else:
                    self.console.print()
                block = Text()
                max_opt_w = max((len(o) + 2 for _, o in filtered), default=20)
                start_col = max(0, (w - max_opt_w) // 2)
                if not window:
                    block.append("  (no matches)", style="dim")
                else:
                    for off, (_, opt) in enumerate(window):
                        real_i = scroll + off
                        line_str = (f"> {opt}" if real_i == idx else f"  {opt}").ljust(max_opt_w)
                        if real_i == idx:
                            block.append_text(universal_gradient_text(line_str, self.colors, start_col, w, bold=True))
                        else:
                            block.append(line_str)
                        if off < len(window) - 1:
                            block.append("\n")
                self.console.print(Align.center(block))
                if has_below:
                    self.console.print(Align.center(Text(f"↓ {len(filtered) - (scroll + visible_rows)} more below", style="dim")))
                else:
                    self.console.print()
                footer_row = max(h - 1, header_rows + visible_rows + 3 + extra_rows)
                sys.stdout.write(f"\033[{footer_row};1H\033[K")
                sys.stdout.flush()
                self.console.print(
                    Align.center(Text(hint_str, style="dim")),
                    end="",
                )
            else:
                self.console.print(f"{title}")
                if searchable:
                    q_disp = f"[{self.colors['accent']}]Filter: {query}▌[/] [dim]({len(filtered)}/{len(options)})[/]" if query else f"[dim]Filter: (type to search {len(options)} items)[/]"
                    self.console.print(f"  {q_disp}")
                if has_above:
                    self.console.print(f"[dim]  ↑ {scroll} more above[/]")
                else:
                    self.console.print()
                if not window:
                    self.console.print("  [dim](no matches)[/]")
                else:
                    for off, (_, opt) in enumerate(window):
                        real_i = scroll + off
                        if real_i == idx:
                            self.console.print(universal_gradient_text(f"> {opt}", self.colors, 0, w, bold=True))
                        else:
                            self.console.print(f"  {opt}")
                if has_below:
                    self.console.print(f"[dim]  ↓ {len(filtered) - (scroll + visible_rows)} more below[/]")
                footer_row = max(h - 1, header_rows + visible_rows + 3 + extra_rows)
                sys.stdout.write(f"\033[{footer_row};1H\033[K")
                sys.stdout.flush()
                self.console.print(f"[dim]{hint_str}[/]", end="")

            key = read_key()
            if key == "RESIZE":
                continue
            if key.startswith("MOUSE_CLICK:"):
                parts_m = key.split(":")
                if len(parts_m) == 4 and parts_m[1] == "0":
                    m_row = int(parts_m[3])
                    list_top = header_rows + 3 + extra_rows
                    clicked_off = m_row - list_top
                    if 0 <= clicked_off < len(window):
                        return window[clicked_off][0]
                continue
            if key in ("UP", "WHEEL_UP"):
                if filtered:
                    idx = (idx - 1) % len(filtered)
            elif key in ("DOWN", "WHEEL_DOWN"):
                if filtered:
                    idx = (idx + 1) % len(filtered)
            elif key == "PGUP":
                idx = max(0, idx - visible_rows)
            elif key == "PGDN":
                if filtered:
                    idx = min(len(filtered) - 1, idx + visible_rows)
            elif key == "ENTER":
                if filtered:
                    return filtered[idx][0]
            elif key == "ESC":
                if searchable and query:
                    query = ""
                    idx = 0
                    scroll = 0
                else:
                    return -1
            elif searchable and key in ("BACKSPACE", "\x7f", "\x08"):
                if query:
                    query = query[:-1]
                    idx = 0
                    scroll = 0
            elif searchable and len(key) == 1 and key.isprintable():
                query += key
                idx = 0
                scroll = 0

    # --------------------------------------------------------------------------
    # 1. INTERACTIVE LANDING & ENDPOINT SETUP (LIVE PROBE + PROFILES + TEST)
    # --------------------------------------------------------------------------
    @staticmethod
    def _is_strata_response(models_data: Any, health_data: Any = None) -> bool:
        if isinstance(models_data, list):
            for m in models_data:
                if isinstance(m, dict) and str(m.get("owned_by", "")).strip().lower() == "strata":
                    return True
        if isinstance(health_data, dict):
            if "max_context" in health_data or ("loaded" in health_data and ("model" in health_data or "images" in health_data)):
                return True
        return False

    def _probe_endpoints(self) -> Dict[str, Dict[str, Any]]:
        strata_default_url = "http://127.0.0.1:8080/v1"
        strata_url = (
            self.config.base_url.rstrip("/")
            if self.config.provider == "strata" and self.config.base_url
            else strata_default_url
        )
        results: Dict[str, Dict[str, Any]] = {}
        with httpx.Client(timeout=0.45) as client:
            # 1. Dedicated local ports (Ollama, LM Studio)
            for pid, url in (
                ("ollama", "http://localhost:11434/v1"),
                ("lmstudio", "http://localhost:1234/v1"),
            ):
                t0 = time.perf_counter()
                try:
                    r = client.get(f"{url}/models")
                    ms = int((time.perf_counter() - t0) * 1000)
                    if r.status_code == 200:
                        models = [m.get("id") for m in r.json().get("data", []) if m.get("id")]
                        results[pid] = {"online": True, "models": models, "ms": ms, "url": url}
                        continue
                except Exception:
                    pass
                results[pid] = {"online": False, "models": [], "ms": 0, "url": url}

            # 2. Port 8080 shared default between Strata and llama.cpp
            def _probe_8080_like(url: str) -> tuple[bool, bool, List[str], int]:
                t0 = time.perf_counter()
                root = url.rstrip("/")
                if root.endswith("/v1"):
                    root = root[:-3]
                models_data: List[Any] = []
                models: List[str] = []
                online = False
                is_strata = False
                try:
                    r = client.get(f"{url.rstrip('/')}/models")
                    ms = int((time.perf_counter() - t0) * 1000)
                    if r.status_code == 200:
                        online = True
                        body = r.json()
                        models_data = body.get("data", []) if isinstance(body, dict) else []
                        models = [m.get("id") for m in models_data if isinstance(m, dict) and m.get("id")]
                        is_strata = self._is_strata_response(models_data)
                except Exception:
                    ms = 0
                if not is_strata:
                    try:
                        rh = client.get(f"{root}/health")
                        if rh.status_code == 200:
                            hdata = rh.json()
                            if self._is_strata_response(models_data, hdata):
                                is_strata = True
                                online = True
                                if not ms:
                                    ms = int((time.perf_counter() - t0) * 1000)
                                hm = hdata.get("model") if isinstance(hdata, dict) else None
                                if hm and hm not in models:
                                    models.append(str(hm))
                    except Exception:
                        pass
                return online, is_strata, models, ms

            # Probe port 8080 once for shared default
            on_8080, is_strata_8080, mods_8080, ms_8080 = _probe_8080_like(strata_default_url)
            if strata_url.rstrip("/") != strata_default_url and strata_url.rstrip("/") != "http://localhost:8080/v1":
                on_custom, is_strata_custom, mods_custom, ms_custom = _probe_8080_like(strata_url)
                results["strata"] = {
                    "online": on_custom,
                    "models": mods_custom,
                    "ms": ms_custom,
                    "url": strata_url,
                }
                results["llamacpp"] = {
                    "online": on_8080 and not is_strata_8080,
                    "models": mods_8080 if (on_8080 and not is_strata_8080) else [],
                    "ms": ms_8080 if (on_8080 and not is_strata_8080) else 0,
                    "url": "http://localhost:8080/v1",
                }
            else:
                results["strata"] = {
                    "online": on_8080 and is_strata_8080,
                    "models": mods_8080 if (on_8080 and is_strata_8080) else [],
                    "ms": ms_8080 if (on_8080 and is_strata_8080) else 0,
                    "url": strata_default_url,
                }
                results["llamacpp"] = {
                    "online": on_8080 and not is_strata_8080,
                    "models": mods_8080 if (on_8080 and not is_strata_8080) else [],
                    "ms": ms_8080 if (on_8080 and not is_strata_8080) else 0,
                    "url": "http://localhost:8080/v1",
                }
        return results

    def _fetch_models_for(self, base_url: str, api_key: str = "") -> tuple[bool, List[str], str]:
        headers = {}
        if api_key:
            headers["Authorization"] = f"Bearer {api_key}"
        models: List[str] = []
        root = base_url.rstrip("/")
        if root.endswith("/v1"):
            root = root[:-3]
        try:
            with httpx.Client(timeout=4.0) as client:
                r = client.get(f"{base_url.rstrip('/')}/models", headers=headers)
                if r.status_code == 200:
                    data = r.json().get("data", [])
                    ctx_note = ""
                    is_strata = self._is_strata_response(data)
                    for m in data:
                        if not isinstance(m, dict):
                            continue
                        mid = m.get("id")
                        if mid and mid not in models:
                            models.append(mid)
                        meta = m.get("meta")
                        if isinstance(meta, dict) and meta.get("n_ctx") and not ctx_note:
                            try:
                                ctx_note = f" · ctx {int(meta['n_ctx']):,}"
                            except Exception:
                                pass
                    if not models:
                        try:
                            rh = client.get(f"{root}/health", headers=headers)
                            if rh.status_code == 200:
                                hd = rh.json()
                                if self._is_strata_response(data, hd):
                                    is_strata = True
                                    if isinstance(hd, dict):
                                        if hd.get("model"):
                                            models.append(str(hd["model"]))
                                        if hd.get("max_context") and not ctx_note:
                                            ctx_note = f" · ctx {int(hd['max_context']):,}"
                        except Exception:
                            pass
                    if is_strata:
                        return True, models, f"Connected to Strata ({len(models)} models{ctx_note})"
                    return True, models, f"Connected ({len(models)} models{ctx_note})"
                if "11434" in base_url:
                    r2 = client.get(f"{root}/api/tags")
                    if r2.status_code == 200:
                        for m in r2.json().get("models", []):
                            mname = m.get("name")
                            if mname and mname not in models:
                                models.append(mname)
                        return True, models, f"Connected via Ollama API ({len(models)} models)"
                try:
                    rh = client.get(f"{root}/health", headers=headers)
                    if rh.status_code == 200:
                        hd = rh.json()
                        if self._is_strata_response([], hd) and isinstance(hd, dict):
                            if hd.get("model"):
                                models.append(str(hd["model"]))
                            ctx_note = f" · ctx {int(hd['max_context']):,}" if hd.get("max_context") else ""
                            return True, models, f"Connected to Strata ({len(models)} models{ctx_note})"
                except Exception:
                    pass
                return False, [], f"HTTP {r.status_code}"
        except Exception as exc:
            return False, [], str(exc)[:60]

    def _prompt_line_field(self, label: str, initial: str, mask: bool = False) -> str:
        if not self._in_alt_screen:
            with self._alt_screen_overlay(enable_mouse=False):
                self.clear()
                self.render_header()
                self.console.print()
                return self._prompt_line_field(label, initial, mask=mask)
        buf = initial
        cursor = len(buf)
        reveal = not mask
        while True:
            shown = buf if reveal else ("*" * len(buf))
            hint = "  [dim](Ctrl+R reveal · Enter confirm · Esc keep)[/]" if mask else "  [dim](Enter confirm · Ctrl+U clear · Esc keep)[/]"
            sys.stdout.write("\r\033[K\033[?25h")
            self.console.print(f"[bold {self.colors['accent']}]{label}:[/] {shown}{hint}", end="")
            sys.stdout.flush()
            key = read_key()
            if key == "ENTER":
                sys.stdout.write("\033[?25l")
                print()
                return buf.strip()
            if key == "ESC":
                sys.stdout.write("\033[?25l")
                print()
                return initial
            if key == "CTRL_R" and mask:
                reveal = not reveal
            elif key == "CTRL_U":
                buf = ""
                cursor = 0
            elif key == "BACKSPACE":
                if cursor > 0:
                    buf = buf[: cursor - 1] + buf[cursor:]
                    cursor -= 1
            elif key == "LEFT":
                cursor = max(0, cursor - 1)
            elif key == "RIGHT":
                cursor = min(len(buf), cursor + 1)
            elif key == "CTRL_V":
                clip_txt = read_clipboard().replace("\r\n", " ").replace("\r", " ").replace("\n", " ").strip()
                if clip_txt:
                    buf = buf[:cursor] + clip_txt + buf[cursor:]
                    cursor += len(clip_txt)
            elif key in ("HOME", "CTRL_A"):
                cursor = 0
            elif key in ("END", "CTRL_E"):
                cursor = len(buf)
            elif key.startswith("PASTE:"):
                clip_txt = key[6:].replace("\r\n", " ").replace("\r", " ").replace("\n", " ")
                buf = buf[:cursor] + clip_txt + buf[cursor:]
                cursor += len(clip_txt)
            elif len(key) == 1 and key.isprintable():
                buf = buf[:cursor] + key + buf[cursor:]
                cursor += 1

    def render_startup_banner(self) -> None:
        w = self.console.width
        compact = self.console.height < 30
        logo_slice = LOGO_LINES[:11] if compact else LOGO_LINES
        self.console.print(Align.center(build_logo_text(self.colors, w, lines=logo_slice)))
        self.console.print(
            Align.center(
                Text(
                    f"workspace: {Path.cwd()}   |   theme: {self.config.theme} (press 't' to cycle)",
                    style="dim",
                )
            )
        )

    @_with_alt_screen_overlay(enable_mouse=True)
    def run_setup(self) -> None:
        probes = self._probe_endpoints()
        idx = 0

        while True:
            profiles = load_profiles()
            rows: List[Dict[str, Any]] = [
                {
                    "kind": "resume",
                    "name": f"Quick Launch: {self.config.provider} / {self.config.model}",
                    "endpoint": self.config.base_url,
                    "status": "[bold green]READY[/]" if self.config.base_url else "[dim]UNSET[/]",
                    "detail": "Press Enter to launch immediately with saved config",
                }
            ]
            for pr in PROVIDER_PRESETS:
                pid = pr["id"]
                info = probes.get(pid)
                if info is not None:
                    if info["online"]:
                        cnt = len(info["models"])
                        st = f"[bold {self.colors['ok']}]ONLINE[/] [dim]({info['ms']}ms · {cnt} models)[/]"
                    else:
                        st = "[dim]OFFLINE[/]"
                else:
                    env_name = pr["env_key"]
                    has_env = bool(env_name and os.environ.get(env_name))
                    st = f"[{self.colors['ok']}]ENV KEY SET[/]" if has_env else "[dim]API KEY[/]"
                rows.append(
                    {
                        "kind": "preset",
                        "preset": pr,
                        "name": pr["label"],
                        "endpoint": pr["url"],
                        "status": st,
                        "detail": pr["hint"],
                    }
                )
            for pf in profiles[:4]:
                rows.append(
                    {
                        "kind": "profile",
                        "profile": pf,
                        "name": f"Profile: {pf.get('name', 'saved')}",
                        "endpoint": pf.get("base_url", ""),
                        "status": f"[cyan]{pf.get('model', '')}[/]",
                        "detail": f"provider: {pf.get('provider', '')}",
                    }
                )

            idx = idx % len(rows)
            self.clear()
            self.render_startup_banner()

            table = Table(
                box=self._table_box(),
                border_style=self._border_color(),
                header_style="bold",
                expand=False,
                padding=(0, 1),
            )
            table.add_column("", width=2)
            avail_w = max(56, self.console.width - 14)
            c1_w = max(22, int(avail_w * 0.36))
            c2_w = max(24, int(avail_w * 0.38))
            c3_w = max(14, avail_w - c1_w - c2_w)
            table.add_column("Backend / Profile", style="bold", width=c1_w, no_wrap=True, overflow="ellipsis")
            table.add_column("Endpoint", style="dim", width=c2_w, no_wrap=True, overflow="ellipsis")
            table.add_column("Status", width=c3_w, no_wrap=True, overflow="ellipsis")

            h = max(14, self.console.height)
            banner_rows = 12 if h < 30 else 16
            max_table_rows = max(3, h - banner_rows - 8)
            if "setup_scroll" not in locals():
                setup_scroll = 0
            if idx < setup_scroll:
                setup_scroll = idx
            elif idx >= setup_scroll + max_table_rows:
                setup_scroll = idx - max_table_rows + 1
            setup_scroll = max(0, min(setup_scroll, max(0, len(rows) - max_table_rows)))

            visible_slice = rows[setup_scroll : setup_scroll + max_table_rows]
            for _offset, row in enumerate(visible_slice):
                i = setup_scroll + _offset
                pointer = ">" if i == idx else " "
                style = f"bold {self.colors['grad_start']}" if i == idx else ""
                pointer = ">" if i == idx else " "
                style = f"bold {self.colors['grad_start']}" if i == idx else ""
                table.add_row(pointer, row["name"], row["endpoint"], row["status"], style=style)

            self.console.print(Align.center(table))
            page_info = ""
            if len(rows) > max_table_rows:
                up_mark = "▲ " if setup_scroll > 0 else "  "
                dn_mark = " ▼" if (setup_scroll + max_table_rows) < len(rows) else "  "
                page_info = f"{up_mark}rows {setup_scroll + 1}–{setup_scroll + len(visible_slice)} of {len(rows)}{dn_mark}   |   "

            sys.stdout.write(f"\033[{h - 2};1H\033[K")
            sys.stdout.flush()
            self.console.print(Align.center(Text(f"{page_info}{rows[idx]['detail']}", style="dim")), end="")
            sys.stdout.write(f"\033[{h - 1};1H\033[K")
            sys.stdout.flush()
            self.console.print(
                Align.center(
                    Text(
                        "[↑/↓ or Scroll] Select   [Enter] Configure / Launch   [r] Re-probe Local   [t] Theme   [c] Changelog   [q] Quit",
                        style="dim",
                    )
                ),
                end="",
            )

            key = read_key()
            if key == "RESIZE":
                continue
            if key in ("UP", "WHEEL_UP"):
                idx = (idx - 1) % len(rows)
            elif key in ("DOWN", "WHEEL_DOWN"):
                idx = (idx + 1) % len(rows)
            elif key == "PGUP":
                idx = max(0, idx - max_table_rows)
            elif key == "PGDN":
                idx = min(len(rows) - 1, idx + max_table_rows)
            elif key in ("r", "R"):
                probes = self._probe_endpoints()
            elif key in ("t", "T"):
                tnames = list(load_themes().keys())
                self.config.theme = tnames[(tnames.index(self.config.theme) + 1) % len(tnames)]
                self.config.save()
            elif key in ("c", "C"):
                self.show_changelog_modal(header_fn=self.render_startup_banner)
            elif key in ("q", "Q"):
                raise KeyboardInterrupt
            elif key == "ENTER":
                chosen = rows[idx]
                if chosen["kind"] == "resume":
                    self.select_session_menu(header_fn=self.render_startup_banner, centered=True)
                    return
                if chosen["kind"] == "profile":
                    pf = chosen["profile"]
                    self.config.provider = pf.get("provider", "ollama")
                    self.config.base_url = pf.get("base_url", self.config.base_url)
                    self.config.model = pf.get("model", self.config.model)
                    self.config.api_key = pf.get("api_key", "")
                    if pf.get("web_search_mode"):
                        pkey = self._active_profile_key(self.config.provider, self.config.model)
                        self.config.web_search_profile_modes[pkey] = str(pf["web_search_mode"]).lower()
                    self.config.save()
                    self.select_session_menu(header_fn=self.render_startup_banner, centered=True)
                    return

                pr = chosen["preset"]
                self.clear()
                self.render_startup_banner()
                panel = Panel(
                    f"[bold]{pr['label']}[/]  [dim]— {pr['hint']}[/]",
                    box=ROUNDED,
                    border_style=self.colors["accent"],
                    expand=False,
                )
                self.console.print(Align.center(panel))
                self.console.print()

                self.config.provider = pr["id"]
                default_url = pr["url"]
                new_url = self._prompt_line_field("Base URL", default_url)
                self.config.base_url = (new_url or default_url).rstrip("/")

                env_var = pr.get("env_key", "")
                env_val = os.environ.get(env_var, "") if env_var else ""
                if pr["id"] in ("openrouter", "trustedrouter", "gemini", "openai"):
                    if pr["id"] == "openrouter":
                        init_key = self._get_openrouter_api_key()
                    elif pr["id"] == "trustedrouter":
                        init_key = self._get_trustedrouter_api_key()
                    else:
                        init_key = self.config.api_key or env_val
                    self.config.api_key = self._prompt_line_field("API Key", init_key, mask=True)
                    if pr["id"] == "openrouter" and self.config.api_key:
                        self.config.openrouter_api_key = self.config.api_key
                    elif pr["id"] == "trustedrouter" and self.config.api_key:
                        self.config.trustedrouter_api_key = self.config.api_key
                else:
                    self.config.api_key = ""

                ok, discovered, status_msg = self._fetch_models_for(self.config.base_url, self.config.api_key)
                if ok:
                    self.console.print(f"[{self.colors['ok']}]✓ {status_msg}[/]")
                else:
                    self.console.print(f"[{self.colors['warn']}]! Probe note: {status_msg} (you can still enter a model manually)[/]")

                # Before selecting a model, select a chat session first
                self.select_session_menu(header_fn=self.render_startup_banner, centered=True)

                if discovered:
                    pick_opts = [f"{m}" for m in discovered] + ["+ Enter custom model name..."]
                    m_idx = self.select_menu(
                        f"Discovered Models @ {self.config.base_url}:",
                        pick_opts,
                        header_fn=self.render_startup_banner,
                        centered=True,
                        searchable=True,
                    )
                    if 0 <= m_idx < len(discovered):
                        self.config.model = discovered[m_idx]
                    else:
                        self.config.model = self._prompt_line_field("Model", pr["model"]) or pr["model"]
                else:
                    self.config.model = self._prompt_line_field("Model", pr["model"]) or pr["model"]

                self.config.save()
                save_profile(
                    f"{self.config.provider}:{self.config.model}",
                    self.config.provider,
                    self.config.base_url,
                    self.config.model,
                    self.config.api_key,
                )
                return

    # --------------------------------------------------------------------------
    # 2. CENTERED HEADER & TAB BAR (UNIVERSAL SCREEN-SPACE GRADIENT)
    # --------------------------------------------------------------------------
    def _compute_visible_tab_window(
        self, all_tabs: List[str], sep: str, max_width: int
    ) -> Tuple[int, int, bool, bool]:
        """Compute (start_idx, end_idx, has_left, has_right) so the tab strip stays on 1 line
        and slides horizontally to keep self.active_tab visible as you navigate with ←/→."""
        n = len(all_tabs)
        if n == 0:
            self._tab_scroll_offset = 0
            return 0, 0, False, False

        labels = [t.upper() for t in all_tabs]
        sep_w = cell_len(sep)
        full_w = sum(cell_len(lbl) for lbl in labels) + sep_w * max(0, n - 1)
        if full_w <= max_width:
            self._tab_scroll_offset = 0
            return 0, n, False, False

        arrow_w = 2  # "◀ " or " ▶"

        def _fit_end(start_i: int) -> int:
            left_pad = arrow_w if start_i > 0 else 0
            used = left_pad
            end_i = start_i
            for i in range(start_i, n):
                add = cell_len(labels[i]) + (sep_w if i > start_i else 0)
                right_pad = arrow_w if (i + 1) < n else 0
                if i == start_i or (used + add + right_pad <= max_width):
                    used += add
                    end_i = i + 1
                else:
                    break
            return max(start_i + 1, end_i)

        active_i = all_tabs.index(self.active_tab) if self.active_tab in all_tabs else 0
        start = max(0, min(getattr(self, "_tab_scroll_offset", 0), n - 1))

        # Slide left if active tab moved before the current viewport
        if active_i < start:
            start = active_i
        # Slide right until active tab fits inside the current viewport
        while _fit_end(start) <= active_i and start < active_i:
            start += 1
        # Pull left if extra room opened up on the right (e.g. wider terminal)
        while start > 0 and _fit_end(start - 1) >= n:
            start -= 1

        self._tab_scroll_offset = start
        end = _fit_end(start)
        return start, end, start > 0, end < n

    def render_header(self) -> None:
        w = self.console.width
        c = self.colors
        ly = self.layout

        agents, _ = load_agents_and_workflows()
        if self.config.active_mode == "workflow":
            mode_label = f"workflow:{self.config.active_name}"
            target_info = f"{self.config.provider}/{self.config.model}"
        else:
            ag = agents.get(self.config.active_name)
            if ag:
                prov, _, _, mod = self.resolve_endpoint(ag)
                target_info = f"{prov}/{mod}"
            else:
                target_info = f"{self.config.provider}/{self.config.model}"
            mode_label = f"agent:{self.config.active_name}"

        skills_str = ",".join(self.config.active_skills) if self.config.active_skills else "none"
        cwd_short = str(Path.cwd()).replace(str(Path.home()), "~")

        if ly.get("header_style") == "antigravity":
            emblem_rows = [
                "          .   *          ",
                "    |                    ",
                "   )|(                   ",
                "O===[====================-",
                "   )|(                   ",
                "    |                    ",
                "          *   .          ",
            ]
            row_colors = [
                c.get("grad_start", "#3b82f6"),
                "#f59e0b",
                "#f97316",
                "#ef4444",
                "#f97316",
                "#f59e0b",
                c.get("grad_end", "#ab04d9"),
            ]
            all_tabs = get_all_tabs()
            ag_budget = max(16, w - 32)
            st_i, en_i, has_l, has_r = self._compute_visible_tab_window(all_tabs, " · ", ag_budget)
            tab_strip = Text(no_wrap=True)
            if has_l:
                tab_strip.append("◀ ", style=f"bold {c['accent']}")
            for idx, t in enumerate(all_tabs[st_i:en_i]):
                if idx > 0:
                    tab_strip.append(" · ", style="dim")
                if t == self.active_tab:
                    tab_strip.append(t.upper(), style=f"bold {c['accent']}")
                else:
                    tab_strip.append(t.lower(), style="dim")
            if has_r:
                tab_strip.append(" ▶", style=f"bold {c['accent']}")

            info_rows: List[Text] = [
                Text.assemble(("Thule CLI", f"bold {c['accent']}"), ("  [", "dim"), (self.config.theme, "dim"), ("]", "dim")),
                Text.assemble((f"{mode_label}", "bold"), (f"  ({self.config.execution_mode.upper()})", "dim")),
                Text.assemble((target_info, "")),
                Text.assemble((cwd_short, "dim")),
                Text.assemble((f"skills: {skills_str}", "dim")),
                tab_strip,
                Text("(←/→ tabs | Tab agent | Ctrl+P commands)", style="dim"),
            ]
            for i in range(7):
                line = Text("  ", no_wrap=True)
                line.append(emblem_rows[i], style=f"bold {row_colors[i]}")
                line.append("   ")
                line.append_text(info_rows[i])
                line.truncate(w, overflow="ellipsis")
                self.console.print(line)
            if ly.get("header_rule", "line") != "none":
                self.console.print(self._rule())
            return

        if ly.get("header_style") == "opencode":
            all_tabs = get_all_tabs()
            sess_label = (self.session_name or self.session_id[:12] or "new session").strip()
            ctx_pct = self.get_context_usage_info()["pct_used"]
            right_meta = f" {target_info} · {self.config.execution_mode.upper()} · {ctx_pct}%"
            right_w = cell_len(right_meta)
            left_prefix = f"◆ {sess_label}  "
            tabs_budget = max(12, w - cell_len(left_prefix) - right_w)
            st_i, en_i, has_l, has_r = self._compute_visible_tab_window(all_tabs, " · ", tabs_budget)
            vis_tabs = all_tabs[st_i:en_i]

            nav = Text(no_wrap=True)
            nav.append("◆ ", style=f"bold {c['accent']}")
            nav.append(sess_label, style="bold")
            nav.append("  ", style="dim")
            cursor_x = cell_len(left_prefix)
            self._last_nav_hits = []
            if has_l:
                self._last_nav_hits.append((cursor_x + 1, cursor_x + 2, "__SCROLL_LEFT__"))
                nav.append("◀ ", style=f"bold {c['accent']}")
                cursor_x += 2
            for i, t in enumerate(vis_tabs):
                if i > 0:
                    nav.append(" · ", style="dim")
                    cursor_x += 3
                label = t.upper() if t == self.active_tab else t.lower()
                lbl_w = cell_len(label)
                self._last_nav_hits.append((cursor_x + 1, cursor_x + lbl_w, t))
                if t == self.active_tab:
                    nav.append_text(universal_gradient_text(label, self.colors, cursor_x, w, bold=True))
                else:
                    nav.append(label, style="dim")
                cursor_x += lbl_w
            if has_r:
                self._last_nav_hits.append((cursor_x + 1, cursor_x + 2, "__SCROLL_RIGHT__"))
                nav.append(" ▶", style=f"bold {c['accent']}")
                cursor_x += 2
            pad = max(1, w - cursor_x - right_w)
            nav.append(" " * pad)
            nav.append(target_info, style="dim")
            nav.append(" · ", style="dim")
            nav.append(self.config.execution_mode.upper(), style=f"bold {c['accent']}")
            nav.append(f" · {ctx_pct}%", style="dim")
            nav.truncate(w, overflow="ellipsis")
            self.console.print(nav)
            if ly.get("header_rule", "line") != "none":
                self.console.print(self._rule())
            return

        sep = str(ly.get("tab_separator", "   "))
        align_mode = str(ly.get("header_align", "center"))
        meta_pos = str(ly.get("meta_position", "below"))
        show_rule = str(ly.get("header_rule", "line")) != "none"

        all_tabs = get_all_tabs()
        if w >= 84:
            suffix = "    (←/→ tabs | Tab agent | Ctrl+P commands)"
        elif w >= 56:
            suffix = "   (←/→ tabs | Ctrl+P)"
        elif w >= 36:
            suffix = "  (←/→)"
        else:
            suffix = ""

        tabs_budget = max(12, w - cell_len(suffix))
        st_i, en_i, has_l, has_r = self._compute_visible_tab_window(all_tabs, sep, tabs_budget)
        vis_tabs = all_tabs[st_i:en_i]

        plain_vis = ("◀ " if has_l else "") + sep.join(t.upper() for t in vis_tabs) + (" ▶" if has_r else "") + suffix
        plain_w = min(w, cell_len(plain_vis))
        nav_start_col = (
            0 if align_mode == "left"
            else (max(0, w - plain_w) if align_mode == "right" else max(0, (w - plain_w) // 2))
        )

        nav = Text(no_wrap=True)
        cursor = 0
        self._last_nav_hits = []
        if has_l:
            self._last_nav_hits.append((nav_start_col + cursor + 1, nav_start_col + cursor + 2, "__SCROLL_LEFT__"))
            nav.append("◀ ", style=f"bold {c['accent']}")
            cursor += 2
        for i, t in enumerate(vis_tabs):
            if i > 0:
                nav.append(sep, style="dim")
                cursor += cell_len(sep)
            label = t.upper()
            lbl_w = cell_len(label)
            x_start = nav_start_col + cursor + 1
            x_end = x_start + lbl_w - 1
            self._last_nav_hits.append((x_start, x_end, t))
            if t == self.active_tab:
                nav.append_text(universal_gradient_text(label, self.colors, nav_start_col + cursor, w, bold=True))
            else:
                nav.append(label, style="dim")
            cursor += lbl_w
        if has_r:
            self._last_nav_hits.append((nav_start_col + cursor + 1, nav_start_col + cursor + 2, "__SCROLL_RIGHT__"))
            nav.append(" ▶", style=f"bold {c['accent']}")
            cursor += 2
        if suffix:
            nav.append(suffix, style="dim")
        nav.truncate(w, overflow="ellipsis")

        if show_rule:
            self.console.print(self._align_renderable(nav, align_mode))
            self.console.print(self._rule())
        else:
            self.console.print(self._align_renderable(nav, align_mode))

    def switch_tab(self, direction: int) -> None:
        all_tabs = get_all_tabs()
        if self.active_tab not in all_tabs:
            self.active_tab = "prompt"
            return
        cur = all_tabs.index(self.active_tab)
        self.active_tab = all_tabs[(cur + direction) % len(all_tabs)]

    def quick_select_agent_or_workflow(self) -> None:
        agents, workflows = load_agents_and_workflows()

        entries: List[tuple[str, str, str]] = []
        for name, wf in workflows.items():
            entries.append(("workflow", name, f"[workflow] {name} — {wf.description}"))
        for name, ag in agents.items():
            ov = f" ({ag.provider or self.config.provider}:{ag.model})" if ag.model else ""
            entries.append(("agent", name, f"[agent]    {name}{ov} — {ag.description}"))

        if not entries:
            return

        idx = self.select_menu(
            "Select Active Agent or Workflow:",
            [e[2] for e in entries],
            header_fn=self.render_header,
        )
        if idx < 0:
            return
        mode, name, _ = entries[idx]
        self.config.active_mode = mode
        self.config.active_name = name
        self.config.save()
        self.messages.clear()

    # --------------------------------------------------------------------------
    # 2B. COMMAND PALETTE, GIT QOL & CHECKPOINTS
    # --------------------------------------------------------------------------
    def record_checkpoint(self, rel_path: str, existed: bool, previous_content: str) -> None:
        cp_dir = CHECKPOINTS_DIR / self.session_id
        cp_dir.mkdir(parents=True, exist_ok=True)
        cp_id = len(self.checkpoints) + 1
        snap_file = cp_dir / f"cp_{cp_id:03d}_{Path(rel_path).name}.bak"
        snap_file.write_text(previous_content)
        self.checkpoints.append(
            {
                "id": cp_id,
                "time": datetime.now().strftime("%H:%M:%S"),
                "path": rel_path,
                "existed": existed,
                "snapshot": str(snap_file),
                "msg_len": len(self.messages),
            }
        )

    def rewind_checkpoint(self) -> None:
        if not self.checkpoints:
            self.chat_items.append("[dim]No file checkpoints recorded in this session yet.[/]")
            return
        options = [
            f"#{cp['id']} [{cp['time']}] Revert {cp['path']} ({'restore' if cp['existed'] else 'delete'})"
            for cp in reversed(self.checkpoints)
        ]
        idx = self.select_menu(
            "Rewind File Checkpoint:",
            options,
            header_fn=self.render_header,
        )
        if idx < 0:
            return
        real_idx = len(self.checkpoints) - 1 - idx
        to_revert = self.checkpoints[real_idx:]
        for cp in reversed(to_revert):
            target = (Path.cwd() / cp["path"]).resolve()
            if cp["existed"]:
                target.parent.mkdir(parents=True, exist_ok=True)
                target.write_text(Path(cp["snapshot"]).read_text())
            else:
                target.unlink(missing_ok=True)
        self.checkpoints = self.checkpoints[:real_idx]
        self.chat_items.append(
            f"[{self.colors['ok']}]Rewound {len(to_revert)} file checkpoint(s) back to #{to_revert[0]['id']}.[/]"
        )

    def show_git_diff(self) -> None:
        res = subprocess.run(["git", "diff", "--name-only"], capture_output=True, text=True)
        changed_files = [ln.strip() for ln in res.stdout.splitlines() if ln.strip()] if res.returncode == 0 else []
        if changed_files:
            for rel in changed_files[:8]:
                old_res = subprocess.run(["git", "show", f"HEAD:{rel}"], capture_output=True, text=True)
                old_txt = old_res.stdout if old_res.returncode == 0 else ""
                cur_p = (Path.cwd() / rel).resolve()
                new_txt = cur_p.read_text(errors="replace") if cur_p.is_file() else ""
                self.chat_items.append(self._render_diff_block(f"Diff {rel}", old_txt, new_txt, max_rows=100))
            if len(changed_files) > 8:
                self.chat_items.append(f"[dim]… and {len(changed_files) - 8} more modified file(s).[/]")
            return

        if self.checkpoints:
            seen_paths: set[str] = set()
            rendered_any = False
            for cp in self.checkpoints:
                rel = cp["path"]
                if rel in seen_paths:
                    continue
                seen_paths.add(rel)
                old_txt = Path(cp["snapshot"]).read_text(errors="replace") if cp.get("existed") and Path(cp["snapshot"]).exists() else ""
                cur_p = (Path.cwd() / rel).resolve()
                new_txt = cur_p.read_text(errors="replace") if cur_p.is_file() else ""
                if old_txt != new_txt:
                    self.chat_items.append(self._render_diff_block(f"Diff {rel}", old_txt, new_txt, max_rows=100))
                    rendered_any = True
            if rendered_any:
                return

        msg = "[dim]Working tree clean (no unstaged git diff or session file diffs).[/]" if res.returncode == 0 else "[dim]Not a git repository and no session file checkpoints recorded.[/]"
        self.chat_items.append(msg)

    def show_git_status(self) -> None:
        st = subprocess.run(["git", "status", "-sb"], capture_output=True, text=True)
        if st.returncode != 0:
            self.chat_items.append(f"[{self.colors['err']}]Not a git repository.[/]")
            return
        log = subprocess.run(["git", "log", "-n", "5", "--oneline"], capture_output=True, text=True)
        self.chat_items.append(
            f"[bold]Git Status[/]\n{st.stdout.strip()}\n\n[bold]Recent Commits[/]\n[dim]{log.stdout.strip()}[/]"
        )

    async def ai_git_commit(self) -> None:
        diff = subprocess.run(["git", "diff", "HEAD"], capture_output=True, text=True).stdout.strip()
        if not diff:
            self.chat_items.append("[dim]Nothing to commit (working tree matches HEAD).[/]")
            return
        agents, _ = load_agents_and_workflows()
        ag = agents.get(self.config.active_name) or AgentDef("default", "", "")
        _, base_url, api_key, model_name = self.resolve_endpoint(ag)
        headers = {"Content-Type": "application/json"}
        if api_key:
            headers["Authorization"] = f"Bearer {api_key}"
        try:
            async with httpx.AsyncClient(timeout=45.0) as client:
                r = await client.post(
                    f"{base_url}/chat/completions",
                    headers=headers,
                    json={
                        "model": model_name,
                        "messages": [
                            {
                                "role": "system",
                                "content": "Write a single-line conventional git commit message (max 72 chars) for this diff. Output ONLY the commit message.",
                            },
                            {"role": "user", "content": diff[:6000]},
                        ],
                        "temperature": 0.1,
                    },
                )
                r.raise_for_status()
                msg = r.json()["choices"][0]["message"]["content"].strip().splitlines()[0].strip("`\"'")
                msg = re.sub(r"<think>.*?</think>", "", msg).strip()
        except Exception as exc:
            self.chat_items.append(f"[{self.colors['err']}]Commit message generation failed: {exc}[/]")
            return

        decision = self.ask_approval(f"git add -A && git commit -m {shlex.quote(msg)}", "git", force_manual=True)
        if decision in ("once", "always", "auto"):
            subprocess.run(["git", "add", "-A"], check=False)
            c = subprocess.run(["git", "commit", "-m", msg], capture_output=True, text=True)
            out = (c.stdout or c.stderr).strip()
            self.chat_items.append(f"[{self.colors['ok']}]Committed:[/] {msg}\n[dim]{out}[/]")
        else:
            self.chat_items.append("[dim]Commit cancelled.[/]")

    @staticmethod
    def _extract_file_symbols(fp: Path, max_syms: int = 8) -> List[str]:
        syms: List[str] = []
        try:
            txt = fp.read_text(errors="ignore")
            if fp.suffix == ".py":
                tree = ast.parse(txt)
                for node in tree.body:
                    if isinstance(node, ast.ClassDef):
                        methods = [
                            n.name for n in node.body
                            if isinstance(n, (ast.FunctionDef, ast.AsyncFunctionDef))
                        ][:4]
                        m_str = f"({','.join(methods)})" if methods else ""
                        syms.append(f"class {node.name}{m_str} L{node.lineno}-{getattr(node, 'end_lineno', node.lineno)}")
                    elif isinstance(node, (ast.FunctionDef, ast.AsyncFunctionDef)):
                        syms.append(f"def {node.name} L{node.lineno}-{getattr(node, 'end_lineno', node.lineno)}")
                    if len(syms) >= max_syms:
                        break
            else:
                for lno, ln in enumerate(txt.splitlines(), 1):
                    m = re.match(r"^(?:export\s+)?(?:async\s+)?(?:def|class|func|fn|function|struct|interface)\s+([a-zA-Z0-9_]+)", ln.strip())
                    if m:
                        syms.append(f"{m.group(1)}@L{lno}")
                        if len(syms) >= max_syms:
                            break
        except Exception:
            pass
        return syms

    def _build_repo_map_text(self, rel_root: str = ".", max_files: int = 60, rich_markup: bool = False) -> str:
        ignore = {".git", "node_modules", "__pycache__", ".venv", "venv", "target", "dist", "build"}
        root_p = (Path.cwd() / rel_root).resolve() if rel_root not in ("", ".") else Path.cwd()
        if not root_p.exists():
            return f"Path not found: {rel_root}"
        lines = [f"[bold]Repository Map ({root_p.name})[/]" if rich_markup else f"Repository Map ({root_p.name})"]
        count = 0
        for root, dirs, files in os.walk(root_p):
            dirs[:] = [d for d in sorted(dirs) if d not in ignore and not d.startswith(".")]
            rel_dir = Path(root).relative_to(root_p)
            depth = len(rel_dir.parts)
            if depth > 3:
                continue
            indent = "  " * depth
            if depth > 0:
                lines.append(f"{indent}[bold]{rel_dir.name}/[/]" if rich_markup else f"{indent}{rel_dir.name}/")
            for f in sorted(files):
                if f.startswith("."):
                    continue
                fp = Path(root) / f
                defs = self._extract_file_symbols(fp) if fp.suffix in (".py", ".ts", ".tsx", ".js", ".jsx", ".go", ".rs", ".c", ".h", ".lua") else []
                if defs:
                    sym = f" [dim]({'; '.join(defs)})[/]" if rich_markup else f" ({'; '.join(defs)})"
                else:
                    sym = ""
                lines.append(f"{indent}  {f}{sym}")
                count += 1
                if count >= max_files:
                    break
            if count >= max_files:
                break
        return "\n".join(lines)

    def show_repo_map(self) -> None:
        self.chat_items.append(self._build_repo_map_text(".", max_files=90, rich_markup=True))

    def _collect_recent_code_blocks(self) -> List[Dict[str, str]]:
        blocks: List[Dict[str, str]] = []
        for m in reversed(self.messages):
            if m.get("role") == "assistant" and m.get("content"):
                clean = re.sub(r"<think>.*?</think>", "", str(m["content"]), flags=re.DOTALL).strip()
                for match in re.finditer(r"```([a-zA-Z0-9_+-]*)\n(.*?)```", clean, flags=re.DOTALL):
                    lang = match.group(1).strip() or "text"
                    code = match.group(2).strip("\n")
                    first_ln = next((ln.strip() for ln in code.splitlines() if ln.strip()), "(empty)")
                    blocks.append({"lang": lang, "code": code, "preview": first_ln[:56], "lines": str(len(code.splitlines()))})
                if blocks:
                    break
        return blocks

    def copy_last_response(self, code_only: bool = False, block_index: Optional[int] = None) -> None:
        blocks = self._collect_recent_code_blocks()
        if block_index is not None:
            if not blocks or not (1 <= block_index <= len(blocks)):
                self.chat_items.append(f"[{self.colors['warn']}]Code block #{block_index} not found (available: 1..{len(blocks)}).[/]")
                return
            chosen = blocks[block_index - 1]
            ok, info = copy_to_clipboard(chosen["code"])
            self.chat_items.append(
                f"[{self.colors['ok']}]Copied code block #{block_index} ({chosen['lang']}, {chosen['lines']} lines) via {info}.[/]"
                if ok else f"[{self.colors['err']}]Clipboard failed: {info}[/]"
            )
            return

        if code_only:
            if not blocks:
                self.chat_items.append("[dim]No fenced code blocks found in the last response.[/]")
                return
            if len(blocks) == 1:
                chosen = blocks[0]
            else:
                opts = [
                    f"#{i} [{b['lang']}] ({b['lines']} lines) — {b['preview']}"
                    for i, b in enumerate(blocks, 1)
                ]
                sel = self.select_menu("Code Block Copy Selector:", opts, header_fn=self.render_header)
                if sel < 0:
                    return
                chosen = blocks[sel]
            ok, info = copy_to_clipboard(chosen["code"])
            self.chat_items.append(
                f"[{self.colors['ok']}]Copied [{chosen['lang']}] block ({len(chosen['code'])} chars) via {info}.[/]"
                if ok else f"[{self.colors['err']}]Clipboard failed: {info}[/]"
            )
            return

        for m in reversed(self.messages):
            if m.get("role") == "assistant" and m.get("content"):
                clean = re.sub(r"<think>.*?</think>", "", str(m["content"]), flags=re.DOTALL).strip()
                if blocks:
                    opts = [
                        f"Full assistant response ({len(clean)} chars)",
                        *[f"Code Block #{i} [{b['lang']}] ({b['lines']}L) — {b['preview']}" for i, b in enumerate(blocks, 1)],
                    ]
                    sel = self.select_menu("Copy Response or Code Block:", opts, header_fn=self.render_header)
                    if sel < 0:
                        return
                    if sel > 0:
                        chosen = blocks[sel - 1]
                        ok, info = copy_to_clipboard(chosen["code"])
                        self.chat_items.append(
                            f"[{self.colors['ok']}]Copied Code Block #{sel} [{chosen['lang']}] via {info}.[/]"
                            if ok else f"[{self.colors['err']}]Clipboard failed: {info}[/]"
                        )
                        return
                ok, info = copy_to_clipboard(clean)
                self.chat_items.append(
                    f"[{self.colors['ok']}]Copied full response ({len(clean)} chars) via {info}.[/]"
                    if ok else f"[{self.colors['err']}]Clipboard failed: {info}[/]"
                )
                return
        self.chat_items.append("[dim]No assistant response to copy yet.[/]")

    def browse_artifacts(self) -> None:
        local_dir = Path.cwd() / ".thule" / "Artifacts"
        files: List[Path] = []
        for d in (local_dir, ARTIFACTS_DIR):
            if d.exists():
                files.extend(sorted(d.glob("*.md"), reverse=True))
        if not files:
            self.chat_items.append("[dim]No artifacts generated yet.[/]")
            return
        idx = self.select_menu(
            "Review Structured Artifacts:",
            [f"{f.parent.parent.name}/{f.name}" for f in files[:25]],
            header_fn=self.render_header,
        )
        if idx < 0:
            return
        chosen = files[idx]
        self.chat_items.append(f"[{self.colors['grad_start']}]artifact: {chosen.name}[/]")
        self.chat_items.append(self._markdown(chosen.read_text()))

    async def ask_btw_side_question(self, question: str) -> None:
        if not question.strip():
            if self.chat_items:
                self.chat_items.append(self._rule())
            self.chat_items.append("[dim]Usage: /btw <quick side question>[/]")
            return
        agents, _ = load_agents_and_workflows()
        ag = agents.get(self.config.active_name) or AgentDef("default", "", "")
        _, base_url, api_key, model_name = self.resolve_endpoint(ag)
        headers = {"Content-Type": "application/json"}
        if api_key:
            headers["Authorization"] = f"Bearer {api_key}"
        recent = [m for m in self.messages[-6:] if m.get("role") in ("user", "assistant") and m.get("content")]
        msgs = [
            {"role": "system", "content": f"Answer concisely as a side-note. Workspace: {Path.cwd()}"},
            *recent,
            {"role": "user", "content": question},
        ]
        try:
            async with httpx.AsyncClient(timeout=60.0) as client:
                r = await client.post(
                    f"{base_url}/chat/completions",
                    headers=headers,
                    json={"model": model_name, "messages": msgs, "temperature": 0.2},
                )
                r.raise_for_status()
                ans = r.json()["choices"][0]["message"]["content"].strip()
                ans = re.sub(r"<think>.*?</think>|<\|channel>thought.*?<channel\|>", "", ans, flags=re.DOTALL).strip()
                self.chat_items.append(f"[dim][btw] {question}[/]")
                self.chat_items.append(self._markdown(ans))
        except Exception as exc:
            self.chat_items.append(f"[{self.colors['err']}]/btw error: {exc}[/]")

    def open_command_palette(self) -> Optional[str]:
        actions = [
            ("/create", "AI-generate a workflow, agent, theme, or plugin"),
            ("/mcp", "Inspect, toggle, or reload Obsidian/Roblox MCP servers"),
            ("/plugins", "List and reload installed Python plugins"),
        ("/connect", "Open endpoint & provider landing setup"),
            ("/models", "Switch / discover available models from endpoint"),
            ("/mode", f"Switch execution mode: auto/default/build/plan (current: {self.config.execution_mode.upper()})"),
            ("/diff", "Show unstaged git diff in chat"),
            ("/git", "Show git branch, status, and recent commits"),
            ("/commit", "Generate AI commit message and commit changes"),
            ("/map", "Show compact repository structure & symbol map"),
            ("/thinking", "Set reasoning depth (off, low, medium, high)"),
            ("/copy", "Copy last assistant response to clipboard"),
            ("/artifacts", "Review generated Markdown artifacts (plans/reviews)"),
            ("/rewind", "Rewind file edits to a saved checkpoint"),
            ("/roadmap", "View/manage per-session roadmap"),
            ("/tasks", "Alias for /roadmap"),
            ("/hooks", "Inspect lifecycle hooks (hooks.json)"),
            ("/sessions", "Browse and resume saved sessions"),
            ("/new", "Start a new clean session"),
            ("/undo", "Undo the last prompt & assistant response"),
            ("/redo", "Redo previously undone turn"),
            ("/compact", "Summarize older turns to compact context"),
            ("/ref", f"Toggle AI docs & skills lookup (current: {'ON' if self.config.auto_docs_skills else 'OFF'})"),
            ("/verify", "Run .thule/verify.json or auto-detected checks"),
            ("/worktree", "Shadow git worktree sandbox (start/diff/apply/discard)"),
            ("/topbar", "Toggle sticky topbar & accelerated viewport scroll"),
            ("/sidebar", "Toggle OpenCode-style right sidebar"),
            ("/eval", "Benchmark prompt across configured models/profiles"),
            ("/learn", "Extract reusable project skill from current session"),
            ("/theme", f"Theme studio & editor (current: {self.config.theme})"),
            ("/init", "Generate AGENTS.md project context in current directory"),
            ("/export", "Export current conversation to Markdown"),
            ("/editor", "Compose multi-line prompt in $EDITOR"),
            ("/changelog", "View Thule release history and recent changes"),
            ("/help", "Show all slash commands & keybindings"),
        ]
        idx = self.select_menu(
            "Command Palette (Ctrl+P):",
            [f"{cmd:<10} — {desc}" for cmd, desc in actions],
            header_fn=self.render_header,
        )
        if idx < 0:
            return None
        return actions[idx][0]

    def _apply_provider_model(self, spec: str) -> str:
        s = spec.strip()
        if ":" in s and s.split(":", 1)[0].lower() in KNOWN_PROVIDERS:
            prov, mod = s.split(":", 1)[0].lower(), s.split(":", 1)[1].strip()
            preset = next((p for p in PROVIDER_PRESETS if p["id"] == prov), None)
            self.config.provider = prov
            self.config.model = mod
            if preset:
                self.config.base_url = preset["url"].rstrip("/")
            if prov == "gemini" and os.environ.get("GEMINI_API_KEY"):
                self.config.api_key = os.environ["GEMINI_API_KEY"]
            elif prov == "openrouter":
                or_key = self._get_openrouter_api_key()
                if or_key:
                    self.config.api_key = or_key
                    self.config.openrouter_api_key = or_key
            elif prov == "trustedrouter":
                tr_key = self._get_trustedrouter_api_key()
                if tr_key:
                    self.config.api_key = tr_key
                    self.config.trustedrouter_api_key = tr_key
            elif prov in LOCAL_PROVIDERS:
                self.config.api_key = ""
        else:
            self.config.model = s
        self.config.save()
        return f"{self.config.provider}:{self.config.model}"

    def pick_model_from_list(
        self,
        title: str,
        current_value: str = "",
        custom_base_url: str = "",
        custom_api_key: str = "",
        allow_inherit: bool = True,
    ) -> Optional[str]:
        """Interactive model list picker (matching /models) for plugins and settings.
        Returns chosen 'provider:model' / model string, '' for inherit, or None if cancelled."""
        entries: List[Tuple[str, str]] = []
        cur_val = (current_value or "").strip()

        def _is_cur(spec_val: str, bare_mod: str) -> bool:
            return bool(cur_val) and (cur_val == spec_val or cur_val == bare_mod)

        # 0. Optional custom base URL configured on the plugin
        c_url = (custom_base_url or "").strip().rstrip("/")
        if c_url:
            _, c_mods, _ = self._fetch_models_for(c_url, custom_api_key or "")
            for m in c_mods:
                cur_tag = " (current)" if _is_cur(m, m) else ""
                if not any(sv == m for sv, _ in entries):
                    entries.append((m, f"[custom] {m}{cur_tag}"))

        # 1. Local Ollama models
        _, local_mods, _ = self._fetch_models_for("http://localhost:11434/v1", "")
        for m in local_mods:
            spec = f"ollama:{m}"
            cur_tag = " (current)" if _is_cur(spec, m) else ""
            if not any(sv == spec for sv, _ in entries):
                entries.append((spec, f"[ollama] {m}{cur_tag}"))

        # 2. Local Strata models (auto-detected on port 8080 if running Strata)
        ok_st, st_mods, st_msg = self._fetch_models_for("http://127.0.0.1:8080/v1", "")
        if ok_st and "Strata" in st_msg:
            for m in st_mods:
                spec = f"strata:{m}"
                cur_tag = " (current)" if _is_cur(spec, m) else ""
                if not any(sv == spec for sv, _ in entries):
                    entries.append((spec, f"[strata] {m}{cur_tag}"))

        # 3. Currently configured endpoint if not already covered
        cur_url_norm = self.config.base_url.rstrip("/")
        if cur_url_norm not in ("http://localhost:11434/v1", "http://127.0.0.1:8080/v1") or (
            cur_url_norm == "http://127.0.0.1:8080/v1" and not (ok_st and "Strata" in st_msg)
        ):
            _, cur_mods, _ = self._fetch_models_for(self.config.base_url, self.config.api_key)
            for m in cur_mods:
                spec = f"{self.config.provider}:{m}"
                cur_tag = " (current)" if _is_cur(spec, m) else ""
                if not any(sv == spec for sv, _ in entries):
                    entries.append((spec, f"[{self.config.provider}] {m}{cur_tag}"))

        # 4. Gemini API models
        gem_key = (self.config.api_key if self.config.provider == "gemini" else "") or os.environ.get("GEMINI_API_KEY", "")
        gem_url = "https://generativelanguage.googleapis.com/v1beta/openai"
        gem_mods: List[str] = []
        if gem_key:
            _, fetched_gem, _ = self._fetch_models_for(gem_url, gem_key)
            gem_mods = [m.removeprefix("models/") for m in fetched_gem if "embedding" not in m]
        for fallback_gm in ("gemini-2.5-flash", "gemini-2.5-pro", "gemini-2.5-flash-lite", "gemini-2.0-flash"):
            if fallback_gm not in gem_mods:
                gem_mods.append(fallback_gm)
        for gm in gem_mods:
            spec = f"gemini:{gm}"
            if not any(sv == spec for sv, _ in entries):
                cur_tag = " (current)" if _is_cur(spec, gm) else ""
                entries.append((spec, f"[gemini] {gm}{cur_tag}"))

        # 5. OpenRouter API models
        or_key = self._get_openrouter_api_key()
        or_url = "https://openrouter.ai/api/v1"
        or_mods: List[str] = []
        if or_key:
            _, fetched_or, _ = self._fetch_models_for(or_url, or_key)
            or_mods = list(fetched_or)
        for fallback_or in (
            "anthropic/claude-sonnet-4",
            "openai/gpt-4.1",
            "google/gemini-2.5-pro",
            "google/gemini-2.5-flash",
            "deepseek/deepseek-r1",
            "meta-llama/llama-4-maverick",
        ):
            if fallback_or not in or_mods:
                or_mods.append(fallback_or)
        for om in or_mods:
            spec = f"openrouter:{om}"
            if not any(sv == spec for sv, _ in entries):
                cur_tag = " (current)" if _is_cur(spec, om) else ""
                entries.append((spec, f"[openrouter] {om}{cur_tag}"))

        # 6. TrustedRouter API models
        tr_key = self._get_trustedrouter_api_key()
        tr_url = "https://api.trustedrouter.com/v1"
        tr_mods: List[str] = []
        if tr_key:
            _, fetched_tr, _ = self._fetch_models_for(tr_url, tr_key)
            tr_mods = list(fetched_tr)
        if "trustedrouter/auto" not in tr_mods:
            tr_mods.append("trustedrouter/auto")
        for tm in tr_mods:
            spec = f"trustedrouter:{tm}"
            if not any(sv == spec for sv, _ in entries):
                cur_tag = " (current)" if _is_cur(spec, tm) else ""
                entries.append((spec, f"[trustedrouter] {tm}{cur_tag}"))

        options: List[str] = []
        option_values: List[Optional[str]] = []
        if allow_inherit:
            inh_tag = " (current)" if not cur_val else ""
            options.append(f"(inherit active model: {self.config.provider}:{self.config.model}){inh_tag}")
            option_values.append("")
        for sv, lbl in entries:
            options.append(lbl)
            option_values.append(sv)
        options.append("+ Enter custom model name manually...")
        option_values.append(None)

        sel_idx = self.select_menu(title, options, header_fn=self.render_header, searchable=True)
        if sel_idx < 0:
            return None
        chosen = option_values[sel_idx]
        if chosen is None:
            typed = self._prompt_line_field(title, cur_val)
            return typed.strip()
        if chosen.startswith("gemini:") and not gem_key:
            entered_key = self._prompt_line_field("GEMINI_API_KEY (optional, Esc to skip)", "", mask=True)
            if entered_key:
                os.environ["GEMINI_API_KEY"] = entered_key
        elif chosen.startswith("openrouter:") and not or_key:
            entered_key = self._prompt_line_field("OPENROUTER_API_KEY (optional, Esc to skip)", "", mask=True)
            if entered_key:
                os.environ["OPENROUTER_API_KEY"] = entered_key
                self.config.openrouter_api_key = entered_key
                self.config.save()
        elif chosen.startswith("trustedrouter:") and not tr_key:
            entered_key = self._prompt_line_field("TRUSTEDROUTER_API_KEY (optional, Esc to skip)", "", mask=True)
            if entered_key:
                os.environ["TRUSTEDROUTER_API_KEY"] = entered_key
                self.config.trustedrouter_api_key = entered_key
                self.config.save()
        return chosen

    @_with_alt_screen_overlay(enable_mouse=True)
    def switch_model_picker(self) -> None:
        entries: List[tuple[str, str]] = []
        # 1. Local Ollama models
        _, local_mods, _ = self._fetch_models_for("http://localhost:11434/v1", "")
        for m in local_mods:
            cur = " (current)" if (self.config.provider == "ollama" and self.config.model == m) else ""
            entries.append((f"ollama:{m}", f"[ollama] {m}{cur}"))

        # 2. Local Strata models (auto-detected on default port 8080 if running Strata)
        ok_st, st_mods, st_msg = self._fetch_models_for("http://127.0.0.1:8080/v1", "")
        if ok_st and "Strata" in st_msg:
            for m in st_mods:
                cur = " (current)" if (self.config.provider == "strata" and self.config.model == m) else ""
                if not any(spec == f"strata:{m}" for spec, _ in entries):
                    entries.append((f"strata:{m}", f"[strata] {m}{cur}"))

        # 3. Currently configured endpoint if not already covered
        cur_url_norm = self.config.base_url.rstrip("/")
        if cur_url_norm not in ("http://localhost:11434/v1", "http://127.0.0.1:8080/v1") or (
            cur_url_norm == "http://127.0.0.1:8080/v1" and not (ok_st and "Strata" in st_msg)
        ):
            _, cur_mods, _ = self._fetch_models_for(self.config.base_url, self.config.api_key)
            for m in cur_mods:
                cur = " (current)" if self.config.model == m else ""
                spec = f"{self.config.provider}:{m}"
                if not any(es == spec for es, _ in entries):
                    entries.append((spec, f"[{self.config.provider}] {m}{cur}"))

        # 4. Gemini API models (discovered if GEMINI_API_KEY is set, plus standard models)
        gem_key = (self.config.api_key if self.config.provider == "gemini" else "") or os.environ.get("GEMINI_API_KEY", "")
        gem_url = "https://generativelanguage.googleapis.com/v1beta/openai"
        gem_mods: List[str] = []
        if gem_key:
            _, fetched_gem, _ = self._fetch_models_for(gem_url, gem_key)
            gem_mods = [m.removeprefix("models/") for m in fetched_gem if "embedding" not in m]
        for fallback_gm in ("gemini-2.5-flash", "gemini-2.5-pro", "gemini-2.5-flash-lite", "gemini-2.0-flash"):
            if fallback_gm not in gem_mods:
                gem_mods.append(fallback_gm)
        for gm in gem_mods:
            if not any(spec == f"gemini:{gm}" for spec, _ in entries):
                cur = " (current)" if (self.config.provider == "gemini" and self.config.model == gm) else ""
                entries.append((f"gemini:{gm}", f"[gemini] {gm}{cur}"))

        # 5. OpenRouter API models (discovered if OpenRouter API key is set, plus popular models)
        or_key = self._get_openrouter_api_key()
        or_url = "https://openrouter.ai/api/v1"
        or_mods: List[str] = []
        if or_key:
            _, fetched_or, _ = self._fetch_models_for(or_url, or_key)
            or_mods = list(fetched_or)
        for fallback_or in (
            "anthropic/claude-sonnet-4",
            "openai/gpt-4.1",
            "google/gemini-2.5-pro",
            "google/gemini-2.5-flash",
            "deepseek/deepseek-r1",
            "meta-llama/llama-4-maverick",
        ):
            if fallback_or not in or_mods:
                or_mods.append(fallback_or)
        for om in or_mods:
            if not any(spec == f"openrouter:{om}" for spec, _ in entries):
                cur = " (current)" if (self.config.provider == "openrouter" and self.config.model == om) else ""
                entries.append((f"openrouter:{om}", f"[openrouter] {om}{cur}"))

        # 6. TrustedRouter API models (discovered if TrustedRouter API key is set, plus default router)
        tr_key = self._get_trustedrouter_api_key()
        tr_url = "https://api.trustedrouter.com/v1"
        tr_mods: List[str] = []
        if tr_key:
            _, fetched_tr, _ = self._fetch_models_for(tr_url, tr_key)
            tr_mods = list(fetched_tr)
        if "trustedrouter/auto" not in tr_mods:
            tr_mods.append("trustedrouter/auto")
        for tm in tr_mods:
            if not any(spec == f"trustedrouter:{tm}" for spec, _ in entries):
                cur = " (current)" if (self.config.provider == "trustedrouter" and self.config.model == tm) else ""
                entries.append((f"trustedrouter:{tm}", f"[trustedrouter] {tm}{cur}"))

        or_key_opt = "+ Set / Update OpenRouter API Key..."
        tr_key_opt = "+ Set / Update TrustedRouter API Key..."
        custom_opt = "+ Enter custom provider:model (e.g. ollama:qwen3:8b, openrouter:anthropic/claude-sonnet-4, trustedrouter:trustedrouter/auto, or gemini:gemini-2.5-pro)..."
        options = [lbl for _, lbl in entries] + [or_key_opt, tr_key_opt, custom_opt]
        idx = self.select_menu(
            f"Select Active Model (current: {self.config.provider}:{self.config.model}):",
            options,
            header_fn=self.render_header,
            searchable=True,
        )
        if idx < 0:
            return
        if idx < len(entries):
            spec, _ = entries[idx]
            if spec.startswith("gemini:") and not gem_key:
                entered_key = self._prompt_line_field("GEMINI_API_KEY", "", mask=True)
                if entered_key:
                    os.environ["GEMINI_API_KEY"] = entered_key
                    self.config.api_key = entered_key
            elif spec.startswith("openrouter:") and not or_key:
                entered_key = self._prompt_line_field("OPENROUTER_API_KEY", "", mask=True)
                if entered_key:
                    os.environ["OPENROUTER_API_KEY"] = entered_key
                    self.config.openrouter_api_key = entered_key
                    self.config.api_key = entered_key
            elif spec.startswith("trustedrouter:") and not tr_key:
                entered_key = self._prompt_line_field("TRUSTEDROUTER_API_KEY", "", mask=True)
                if entered_key:
                    os.environ["TRUSTEDROUTER_API_KEY"] = entered_key
                    self.config.trustedrouter_api_key = entered_key
                    self.config.api_key = entered_key
            applied = self._apply_provider_model(spec)
            self.chat_items.append(f"[{self.colors['ok']}]Active model switched to [bold]{applied}[/][/]")
        elif idx == len(entries):
            entered_key = self._prompt_line_field("OPENROUTER_API_KEY", or_key, mask=True)
            if entered_key is not None:
                self.config.openrouter_api_key = entered_key.strip()
                if entered_key.strip():
                    os.environ["OPENROUTER_API_KEY"] = entered_key.strip()
                if self.config.provider == "openrouter":
                    self.config.api_key = entered_key.strip()
                self.config.save()
                self.switch_model_picker()
        elif idx == len(entries) + 1:
            entered_key = self._prompt_line_field("TRUSTEDROUTER_API_KEY", tr_key, mask=True)
            if entered_key is not None:
                self.config.trustedrouter_api_key = entered_key.strip()
                if entered_key.strip():
                    os.environ["TRUSTEDROUTER_API_KEY"] = entered_key.strip()
                if self.config.provider == "trustedrouter":
                    self.config.api_key = entered_key.strip()
                self.config.save()
                self.switch_model_picker()
        else:
            val = self._prompt_line_field("Model (provider:model or model)", f"{self.config.provider}:{self.config.model}")
            if val:
                applied = self._apply_provider_model(val)
                self.chat_items.append(f"[{self.colors['ok']}]Active model switched to [bold]{applied}[/][/]")

    def switch_theme_picker(self) -> None:
        themes = load_themes()
        names = list(themes.keys())
        options: List[str] = []
        for n in names:
            th = themes[n]
            cur_tag = " (current)" if n == self.config.theme else ""
            d_style = sanitize_layout(th.get("layout")).get("diff_style", "split")
            options.append(f"{n:<14}{cur_tag:<10}  accent:{th.get('accent','')}  diff:{d_style}")
        options.append(f"⚙ Edit Current Theme ({self.config.theme})")
        options.append("+ Create / Clone New Theme")
        idx = self.select_menu(
            "Themes & Studio (/theme):",
            options,
            header_fn=self.render_header,
        )
        if idx < 0:
            return
        if idx < len(names):
            self.config.theme = names[idx]
            self.config.save()
            self.console = Console(theme=self._rich_theme())
            self._invalidate_prompt_screen()
        elif idx == len(names):
            self.open_theme_editor(self.config.theme)
        else:
            base = self.config.theme
            new_name = self._prompt_line_field("New theme slug", f"{base}-custom")
            slug = re.sub(r"[^a-zA-Z0-9_-]+", "-", (new_name or "").strip()).strip("-").lower()
            if slug:
                themes = load_themes()
                src = dict(themes.get(base, DEFAULT_THEME))
                src["name"] = slug
                src["layout"] = sanitize_layout(src.get("layout"))
                THEMES_DIR.mkdir(parents=True, exist_ok=True)
                (THEMES_DIR / f"{slug}.json").write_text(json.dumps(src, indent=2))
                self.config.theme = slug
                self.config.save()
                self.open_theme_editor(slug)

    def open_theme_editor(self, theme_name: Optional[str] = None) -> None:
        themes = load_themes()
        target_name = theme_name or self.config.theme
        working = dict(themes.get(target_name, DEFAULT_THEME))
        working["name"] = target_name
        ly = sanitize_layout(working.get("layout"))
        working["layout"] = ly

        color_keys = [
            ("accent", "Primary accent"),
            ("user", "User / secondary accent"),
            ("ok", "Success / done"),
            ("warn", "Warning / in-progress"),
            ("err", "Error / failure"),
            ("grad_start", "Logo gradient start"),
            ("grad_end", "Logo gradient end"),
            ("border", "Divider & table border grey"),
            ("muted", "Muted / dim text"),
            ("diff_add_bg", "Diff added line background"),
            ("diff_add_fg", "Diff added marker foreground"),
            ("diff_del_bg", "Diff removed line background"),
            ("diff_del_fg", "Diff removed marker foreground"),
        ]
        cycle_choices = {
            "header_style": ["default", "antigravity"],
            "header_align": ["left", "center", "right"],
            "header_rule": ["line", "none"],
            "prompt_rule": ["line", "none"],
            "meta_position": ["below", "top", "hidden"],
            "chat_style": ["default", "cli"],
            "panel_box": ["rounded", "heavy", "double", "square", "minimal", "none"],
            "table_box": ["rounded", "simple", "minimal", "horizontals"],
            "split_mode": ["horizontal", "vertical", "inspector_only"],
            "diff_style": ["split", "unified"],
            "tab_separator": ["   ", " · ", " | "],
            "prompt_prefix": ["> ", "❯ ", "λ ", "┃ "],
        }
        layout_keys = [
            "diff_style",
            "header_style",
            "header_align",
            "header_rule",
            "prompt_rule",
            "prompt_prefix",
            "tab_separator",
            "meta_position",
            "chat_style",
            "panel_box",
            "table_box",
            "split_mode",
            "split_ratio",
            "compact_logo",
        ]

        while True:
            menu_items: List[str] = []
            actions: List[Tuple[str, str]] = []

            for k, desc in color_keys:
                val = str(working.get(k, DEFAULT_THEME.get(k, "#7a7a7a")))
                menu_items.append(f"[color] {k:<14} = {val:<9}  ({desc})")
                actions.append(("color", k))

            for lk in layout_keys:
                lval = ly.get(lk)
                menu_items.append(f"[layout] {lk:<14} = {repr(lval)}")
                actions.append(("layout", lk))

            menu_items.append("★ Desaturate All Palette Colors (-20%)")
            actions.append(("action", "desaturate"))
            menu_items.append("✓ Save & Apply Theme")
            actions.append(("action", "save"))
            menu_items.append("✓ Save As New Theme...")
            actions.append(("action", "save_as"))
            menu_items.append("↺ Reset to Defaults")
            actions.append(("action", "reset"))

            pick = self.select_menu(
                f"Theme Editor — {working['name']} (Enter to edit, Esc to exit):",
                menu_items,
                header_fn=self.render_header,
            )
            if pick < 0:
                break

            kind, key = actions[pick]
            if kind == "color":
                cur_hex = str(working.get(key, "#7a7a7a"))
                entered = self._prompt_line_field(f"Hex color for '{key}' (#rrggbb)", cur_hex)
                if entered and re.match(r"^#[0-9a-fA-F]{6}$", entered.strip()):
                    working[key] = entered.strip().lower()
            elif kind == "layout":
                if key == "compact_logo":
                    ly["compact_logo"] = not bool(ly.get("compact_logo", False))
                elif key == "split_ratio":
                    cur_r = str(ly.get("split_ratio", 0.36))
                    entered = self._prompt_line_field("Split ratio (0.20 .. 0.65)", cur_r)
                    try:
                        ly["split_ratio"] = max(0.20, min(0.65, round(float(entered), 2)))
                    except Exception:
                        pass
                elif key in cycle_choices:
                    opts = cycle_choices[key]
                    cur_v = ly.get(key)
                    next_i = (opts.index(cur_v) + 1) % len(opts) if cur_v in opts else 0
                    ly[key] = opts[next_i]
            elif kind == "action":
                if key == "desaturate":
                    for ck, _ in color_keys:
                        if ck in working:
                            working[ck] = _desaturate_hex(str(working[ck]), 0.20)
                elif key == "reset":
                    working = {**DEFAULT_THEME, "name": working["name"], "layout": DEFAULT_LAYOUT.copy()}
                    ly = working["layout"]
                elif key == "save":
                    THEMES_DIR.mkdir(parents=True, exist_ok=True)
                    slug = re.sub(r"[^a-zA-Z0-9_-]+", "-", working["name"]).strip("-").lower() or "custom"
                    working["name"] = slug
                    working["layout"] = sanitize_layout(ly)
                    (THEMES_DIR / f"{slug}.json").write_text(json.dumps(working, indent=2))
                    self.config.theme = slug
                    self.config.save()
                    self.console = Console(theme=self._rich_theme())
                    self._invalidate_prompt_screen()
                    self.chat_items.append(f"[{self.colors['ok']}]Saved & applied theme '{slug}'.[/]")
                    break
                elif key == "save_as":
                    new_n = self._prompt_line_field("Save theme as", f"{working['name']}-v2")
                    slug = re.sub(r"[^a-zA-Z0-9_-]+", "-", (new_n or "").strip()).strip("-").lower()
                    if slug:
                        THEMES_DIR.mkdir(parents=True, exist_ok=True)
                        working["name"] = slug
                        working["layout"] = sanitize_layout(ly)
                        (THEMES_DIR / f"{slug}.json").write_text(json.dumps(working, indent=2))
                        self.config.theme = slug
                        self.config.save()
                        self.console = Console(theme=self._rich_theme())
                        self._invalidate_prompt_screen()
                        self.chat_items.append(f"[{self.colors['ok']}]Saved & applied theme '{slug}'.[/]")
                        break

    def browse_sessions(self) -> None:
        self.select_session_menu(header_fn=self.render_header, centered=True, title="Resume Saved Session (/sessions):")

    def init_agents_md(self) -> None:
        target = Path.cwd() / "AGENTS.md"
        if target.exists():
            self.chat_items.append(f"[{self.colors['warn']}]AGENTS.md already exists in {Path.cwd()}[/]")
            return
        top_files = sorted(p.name for p in Path.cwd().iterdir() if not p.name.startswith("."))[:30]
        content = (
            "# Project Context (AGENTS.md)\n\n"
            f"- Working Directory: `{Path.cwd()}`\n"
            f"- Top-level entries: {', '.join(top_files) if top_files else '(empty)'}\n\n"
            "## Conventions\n"
            "- Inspect relevant files before editing.\n"
            "- Keep changes minimal, idiomatic, and verified.\n"
        )
        target.write_text(content)
        self.chat_items.append(f"[{self.colors['ok']}]Created {target}[/]")

    def export_session_md(self, filename: str = "") -> None:
        if not self.messages:
            self.chat_items.append("[dim]Nothing to export yet.[/]")
            return
        raw_name = filename.strip()
        if raw_name:
            if not raw_name.endswith(".md"):
                raw_name += ".md"
            out_path = (Path.cwd() / raw_name).resolve()
        else:
            out_path = Path.cwd() / f"{self.session_id}.md"
        out_path.parent.mkdir(parents=True, exist_ok=True)
        lines = [
            f"# Thule Session ({self.session_id})",
            "",
            f"- **Provider/Model**: `{self.config.provider}/{self.config.model}`",
            f"- **Tokens**: prompt={self.prompt_tokens:,}, completion={self.completion_tokens:,}",
            "",
        ]
        for m in self.messages:
            role = m.get("role")
            if role in ("user", "assistant") and m.get("content"):
                lines.append(f"## {role.capitalize()}\n\n{_message_content_to_text(m['content'])}\n")
            elif role == "tool" and m.get("content"):
                lines.append(f"<details><summary>Tool Output</summary>\n\n```\n{_message_content_to_text(m['content'])[:600]}\n```\n</details>\n")
        out_path.write_text("\n".join(lines))
        self.chat_items.append(f"[{self.colors['ok']}]Exported session to {out_path}[/]")

    def open_external_editor(self, initial_text: str = "") -> str:
        editor = os.environ.get("EDITOR") or os.environ.get("VISUAL") or ("notepad" if os.name == "nt" else "nano")
        BASE_DIR.mkdir(parents=True, exist_ok=True)
        tmp = BASE_DIR / f"draft_prompt_{os.getpid()}.md"
        tmp.write_text(initial_text)
        saved_tty = None
        if os.name == "nt":
            _restore_windows_console_mode()
        elif sys.stdin.isatty():
            try:
                saved_tty = termios.tcgetattr(sys.stdin.fileno())
                if _INITIAL_TERMIOS is not None:
                    termios.tcsetattr(sys.stdin.fileno(), termios.TCSADRAIN, _INITIAL_TERMIOS)
            except Exception:
                saved_tty = None
        was_in_alt = self._in_alt_screen
        try:
            seq = "\033[?25h\033[?1006l\033[?1000l\033[?2004l"
            if was_in_alt:
                seq += "\033[?1049l"
            _write_stdout_all(seq)
            subprocess.call([*shlex.split(editor), str(tmp)])
        finally:
            if os.name == "nt":
                _enable_vt_mode_windows()
            if _TUI_ACTIVE:
                if was_in_alt:
                    mouse_seq = "\033[?1000h\033[?1006h" if self.config.mouse_support else ""
                    _write_stdout_all(f"\033[?1049h\033[?2004h{mouse_seq}\033[?25l")
                else:
                    _write_stdout_all("\033[?2004h\033[?1006l\033[?1000l")
                    self._invalidate_prompt_screen()
            if saved_tty is not None:
                try:
                    termios.tcsetattr(sys.stdin.fileno(), termios.TCSADRAIN, saved_tty)
                except Exception:
                    pass
        if tmp.exists():
            text = tmp.read_text().strip()
            tmp.unlink(missing_ok=True)
            return text
        return ""

    @staticmethod
    def _run_async_blocking(coro: Any) -> Any:
        try:
            asyncio.get_running_loop()
        except RuntimeError:
            return asyncio.run(coro)
        from concurrent.futures import ThreadPoolExecutor
        with ThreadPoolExecutor(max_workers=1) as pool:
            return pool.submit(asyncio.run, coro).result()

    @staticmethod
    def estimate_convo_tokens(convo: List[Dict[str, Any]]) -> int:
        return max(0, sum(_estimate_message_tokens(m) for m in convo))

    def get_context_usage_info(self, convo: Optional[List[Dict[str, Any]]] = None) -> Dict[str, Any]:
        target = convo if convo is not None else self.messages
        ctx_cap = max(2048, int(self.config.num_ctx))
        est_tok = self.estimate_convo_tokens(target)
        # Prefer the most recent request's reported prompt_tokens when available for self.messages,
        # otherwise fall back to the live message estimate (always accurate after compaction/subagents).
        if target is self.messages and self._last_request_prompt_tokens > 0:
            used_tok = max(self._last_request_prompt_tokens, est_tok)
        else:
            used_tok = est_tok
        pct_used = min(100, int((used_tok / ctx_cap) * 100))
        return {
            "used_tokens": used_tok,
            "estimated_tokens": est_tok,
            "num_ctx": ctx_cap,
            "pct_used": pct_used,
            "message_count": len(target),
        }

    async def run_eval_benchmark(self, prompt_text: str) -> None:
        targets: List[Tuple[str, str, str, str]] = [
            (self.config.provider, self.config.base_url.rstrip("/"), self.config.api_key, self.config.model)
        ]
        for prof in load_profiles()[:3]:
            p_prov = str(prof.get("provider") or self.config.provider)
            p_url = str(prof.get("base_url") or self.config.base_url).rstrip("/")
            p_key = str(prof.get("api_key") or "")
            p_mod = str(prof.get("model") or "")
            if p_mod and (p_prov, p_mod) != (self.config.provider, self.config.model):
                targets.append((p_prov, p_url, p_key, p_mod))

        tbl = Table(
            box=self._table_box(),
            border_style=self._border_color(),
            header_style="bold",
            padding=(0, 1),
        )
        tbl.add_column("Model", no_wrap=True)
        tbl.add_column("Status", width=8, no_wrap=True)
        tbl.add_column("Time", width=8, justify="right")
        tbl.add_column("Output", width=10, justify="right")
        tbl.add_column("Preview", overflow="ellipsis")

        for prov, url, key, mod in targets:
            headers = {"Content-Type": "application/json"}
            if key:
                headers["Authorization"] = f"Bearer {key}"
            t0 = time.monotonic()
            try:
                async with httpx.AsyncClient(timeout=45.0) as client:
                    r = await client.post(
                        f"{url}/chat/completions",
                        headers=headers,
                        json={
                            "model": mod,
                            "messages": [{"role": "user", "content": prompt_text}],
                            "temperature": 0.1,
                            "max_tokens": min(1024, self.config.max_tokens),
                        },
                    )
                    r.raise_for_status()
                    data = r.json()
                    txt = str(((data.get("choices") or [{}])[0].get("message") or {}).get("content") or "")
                    txt = re.sub(r"<think>.*?</think>", "", txt, flags=re.DOTALL).strip()
                    dt = time.monotonic() - t0
                    prev = txt.replace("\n", " ")[:48]
                    tbl.add_row(f"{prov}:{mod}", Text("OK", style=self.colors["ok"]), f"{dt:.2f}s", f"{len(txt)}c", prev)
            except Exception as exc:
                dt = time.monotonic() - t0
                tbl.add_row(f"{prov}:{mod}", Text("ERR", style=self.colors["err"]), f"{dt:.2f}s", "-", str(exc)[:48])

        self.chat_items.append(Group(Text(f"Eval Benchmark: {prompt_text[:64]}", style="bold"), tbl))

    async def learn_skill_from_session(self, slug_hint: str = "") -> None:
        if not self.messages:
            self.chat_items.append("[dim]Nothing in this session yet to extract a skill from.[/]")
            return
        convo_snip = "\n".join(
            f"{m.get('role')}: {_message_content_to_text(m.get('content'))[:600]}"
            for m in self.messages[-12:]
            if m.get("role") in ("user", "assistant") and m.get("content")
        )
        agents, _ = load_agents_and_workflows()
        ag = agents.get(self.config.active_name) or AgentDef("default", "", "")
        _, base_url, api_key, model_name = self.resolve_endpoint(ag)
        headers = {"Content-Type": "application/json"}
        if api_key:
            headers["Authorization"] = f"Bearer {api_key}"
        try:
            async with httpx.AsyncClient(timeout=45.0) as client:
                r = await client.post(
                    f"{base_url}/chat/completions",
                    headers=headers,
                    json={
                        "model": model_name,
                        "messages": [
                            {
                                "role": "system",
                                "content": (
                                    "Distill reusable project conventions, commands, and gotchas from this session into a concise "
                                    "SKILL.md with YAML frontmatter (`name` and `description`). Output ONLY the markdown file."
                                ),
                            },
                            {"role": "user", "content": convo_snip},
                        ],
                        "temperature": 0.1,
                    },
                )
                r.raise_for_status()
                md = str(r.json()["choices"][0]["message"]["content"]).strip()
                md = re.sub(r"<think>.*?</think>", "", md, flags=re.DOTALL).strip()
        except Exception as exc:
            self.chat_items.append(f"[{self.colors['err']}]/learn failed: {exc}[/]")
            return
        slug = re.sub(r"[^a-zA-Z0-9_-]+", "-", slug_hint or self.session_name or "learned-skill").strip("-").lower() or "learned-skill"
        out_dir = Path.cwd() / ".thule" / "skills" / slug
        out_dir.mkdir(parents=True, exist_ok=True)
        skill_file = out_dir / "SKILL.md"
        skill_file.write_text(md + "\n", encoding="utf-8")
        invalidate_skills_cache()
        self.chat_items.append(f"[{self.colors['ok']}]Extracted reusable skill -> {skill_file}[/]")

    async def compact_session(
        self,
        instructions: str = "",
        target_convo: Optional[List[Dict[str, Any]]] = None,
        preserve_trailing_tool_call: bool = False,
    ) -> Tuple[bool, str]:
        convo = target_convo if target_convo is not None else self.messages
        if len(convo) <= 4:
            msg = "Session is already compact."
            self.chat_items.append(f"[dim]{msg}[/]")
            return False, msg

        trailing_assistant_msg: Optional[Dict[str, Any]] = None
        summarize_slice = convo
        if (
            preserve_trailing_tool_call
            and convo
            and convo[-1].get("role") == "assistant"
            and convo[-1].get("tool_calls")
        ):
            trailing_assistant_msg = convo[-1]
            summarize_slice = convo[:-1]

        sys_msg = summarize_slice[0] if summarize_slice and summarize_slice[0].get("role") == "system" else None
        convo_text = "\n\n".join(
            f"{m.get('role')}: {_message_content_to_text(m.get('content'))[:1200]}"
            for m in summarize_slice
            if m.get("role") in ("user", "assistant") and m.get("content")
        )
        if not convo_text.strip():
            msg = "No conversation text to compact."
            self.chat_items.append(f"[dim]{msg}[/]")
            return False, msg

        max_chars = max(8000, int(self.config.num_ctx) * 2)
        if len(convo_text) > max_chars:
            convo_text = "... [earlier turns truncated] ...\n\n" + convo_text[-max_chars:]

        sys_instr = "Summarize this coding session concisely, preserving file paths, decisions, and open tasks."
        if instructions.strip():
            sys_instr += f"\nFocus especially on: {instructions.strip()}"

        agents, _ = load_agents_and_workflows()
        ag = agents.get(self.config.active_name) or AgentDef("default", "", "")
        _, base_url, api_key, model_name = self.resolve_endpoint(ag)
        headers = {"Content-Type": "application/json"}
        if api_key:
            headers["Authorization"] = f"Bearer {api_key}"
        try:
            async with httpx.AsyncClient(timeout=60.0) as client:
                resp = await client.post(
                    f"{base_url}/chat/completions",
                    headers=headers,
                    json={
                        "model": model_name,
                        "messages": [
                            {"role": "system", "content": sys_instr},
                            {"role": "user", "content": convo_text},
                        ],
                        "temperature": 0.1,
                    },
                )
                resp.raise_for_status()
                data = resp.json()
                choices = data.get("choices") or []
                if not choices:
                    raise RuntimeError("Model returned no completion choices")
                msg_obj = choices[0].get("message") or {}
                summary = (msg_obj.get("content") or msg_obj.get("reasoning_content") or "").strip()
                if not summary:
                    raise RuntimeError("Model returned an empty compaction summary")

                pinned_lines: List[str] = []
                if self.tasks:
                    pinned_lines.append("Active Roadmap:")
                    for i, t in enumerate(self.tasks, 1):
                        pinned_lines.append(f"  {i}. [{t.get('status', 'pending')}] {t.get('title', '')}")
                if getattr(self, "checkpoints", None):
                    mod_files = list(dict.fromkeys(cp.get("path", "") for cp in self.checkpoints if cp.get("path")))
                    if mod_files:
                        pinned_lines.append("Modified Files: " + ", ".join(mod_files[:15]))
                pinned_lines.append(f"Execution Mode: {self.config.execution_mode}")
                pinned_block = "\n\n[Pinned Session State]\n" + "\n".join(pinned_lines)

                new_msgs: List[Dict[str, Any]] = []
                if sys_msg:
                    new_msgs.append(sys_msg)
                new_msgs.append({"role": "user", "content": f"[Compacted Session Summary]\n{summary}{pinned_block}"})
                if trailing_assistant_msg is not None:
                    new_msgs.append(trailing_assistant_msg)
                convo[:] = new_msgs

                est_tok = self.estimate_convo_tokens(convo)
                if convo is self.messages:
                    self.prompt_tokens = est_tok
                    self.completion_tokens = 0
                    self._last_request_prompt_tokens = est_tok
                    self._ctx_warned_at_tokens = 0
                    self._auto_compacted_at_tokens = 0

                self.chat_items.append(
                    f"[{self.colors['ok']}]Session compacted.[/]\n[dim]{markup_escape(summary)}[/]"
                )
                self.save_session()
                return True, summary
        except Exception as exc:
            err_txt = str(exc)
            self.chat_items.append(f"[{self.colors['err']}]Compact failed: {markup_escape(err_txt)}[/]")
            return False, f"Compact failed: {err_txt}"

    async def ai_create_asset(self, spec: str) -> None:
        parts = spec.strip().split(None, 1)
        valid_kinds = ("workflow", "agent", "theme", "plugin", "skill", "workflows", "agents", "themes", "plugins", "skills")
        if len(parts) < 2 or parts[0].lower() not in valid_kinds:
            self.chat_items.append(
                "[dim]Usage: /create <workflow|agent|theme|plugin> <description>[/]\n"
                "[dim]Examples:[/]\n"
                "  /create workflow security audit pipeline with planner, auditor, and patcher\n"
                "  /create agent rust-perf focused on zero-copy lifetimes and criterion benchmarks\n"
                "  /create theme nord-frost icy cyan and deep slate palette\n"
                "  /create plugin todo-scanner tool and /todos command that finds TODO/FIXME comments"
            )
            return

        kind = parts[0].lower().rstrip("s")
        desc = parts[1].strip()
        agents, _ = load_agents_and_workflows()
        ag = agents.get(self.config.active_name) or AgentDef("default", "", "")
        _, base_url, api_key, model_name = self.resolve_endpoint(ag)
        headers = {"Content-Type": "application/json"}
        if api_key:
            headers["Authorization"] = f"Bearer {api_key}"

        doc_snippet = load_documentation(kind)

        if kind == "theme":
            schema_hint = (
                'Return ONLY valid JSON with keys: "name" (slug), "accent", "user", "ok", "warn", "err", '
                '"grad_start", "grad_end" (all 7-char #rrggbb hex strings), and optional "layout" object '
                '(keys: header_style, header_align, split_mode, split_ratio, panel_box, prompt_prefix).'
            )
        elif kind == "agent":
            avail_sk = list(load_skills().keys())
            schema_hint = (
                'Return ONLY valid JSON with keys: "name" (slug), "description" (1 line), '
                '"system_prompt" (detailed instructions), "model" ("" unless specified), '
                f'"skills" (subset of {json.dumps(avail_sk)}).'
            )
        elif kind == "plugin":
            schema_hint = (
                'Return ONLY valid JSON with keys: "name" (slug), "description" (1 line), and "code" '
                '(complete Python plugin source defining PLUGIN_META = {"name": ..., "version": "0.1.0", "description": ...} '
                'and def register(api): using api.register_tool(name, description, parameters, handler) and/or '
                'api.register_command(name, description, handler) and/or api.register_hook(event, handler, matcher="") and/or '
                'api.register_tab(name, title, render_fn, on_key=None)).'
            )
        elif kind == "skill":
            schema_hint = (
                'Return ONLY valid JSON with keys: "name" (slug), "description" (1 line), '
                'and "content" (Markdown skill instructions starting with YAML frontmatter: '
                '---\nname: <slug>\ndescription: ...\n---\n\n# Skill Title\n...)'
            )
        else:
            avail_ag = list(agents.keys()) or ["planner", "coder", "reviewer"]
            schema_hint = (
                'Return ONLY valid JSON with keys: "name" (slug), "description" (1 line), '
                '"steps" (list of {"id": "step_id", "agent": one of ' + json.dumps(avail_ag) + ', "instruction": "...", "when": "", "on_pass": "", "on_fail": "", "max_retries": 0}).'
            )

        self.render_prompt_view("", 0)
        spin_id = self._start_thinking_spinner(label=f"{kind}", verb="Generating")
        try:
            async with httpx.AsyncClient(timeout=90.0) as client:
                r = await client.post(
                    f"{base_url}/chat/completions",
                    headers=headers,
                    json={
                        "model": model_name,
                        "messages": [
                            {
                                "role": "system",
                                "content": (
                                    f"You are the Thule CLI asset architect generating a {kind} configuration.\n\n"
                                    f"--- OFFICIAL THULE {kind.upper()} SPECIFICATION & DOCUMENTATION ---\n"
                                    f"{doc_snippet}\n\n"
                                    f"--- FORMAT REQUIREMENTS ---\n"
                                    f"{schema_hint}\n"
                                    "Return ONLY the raw JSON object. No explanation, no markdown backticks, no code fences."
                                ),
                            },
                            {"role": "user", "content": desc},
                        ],
                        "temperature": 0.2,
                    },
                )
                r.raise_for_status()
                raw = r.json()["choices"][0]["message"]["content"]
                raw = re.sub(r"<think>.*?</think>", "", raw, flags=re.DOTALL).strip()
                m_obj = re.search(r"\{.*\}", raw, flags=re.DOTALL)
                if not m_obj:
                    raise ValueError("Model did not return a JSON object.")
                data = json.loads(m_obj.group(0))

            slug = re.sub(r"[^a-zA-Z0-9_-]+", "-", str(data.get("name") or f"custom-{kind}")).strip("-").lower()
            if kind == "theme":
                merged = DEFAULT_THEME.copy()
                for k in ("accent", "user", "ok", "warn", "err", "grad_start", "grad_end"):
                    v = str(data.get(k, "")).strip()
                    if re.match(r"^#[0-9a-fA-F]{6}$", v):
                        merged[k] = v
                if isinstance(data.get("layout"), dict):
                    merged["layout"] = sanitize_layout(data["layout"])
                merged["name"] = slug
                (THEMES_DIR / f"{slug}.json").write_text(json.dumps(merged, indent=2))
                self.config.theme = slug
                self.config.save()
                self.chat_items.append(f"[{self.colors['ok']}]Created & applied theme '{slug}'[/] ({merged['grad_start']} → {merged['grad_end']})")
            elif kind == "agent":
                new_ag = AgentDef(
                    name=slug,
                    description=str(data.get("description", desc)),
                    system_prompt=str(data.get("system_prompt", desc)),
                    model=str(data.get("model", "")),
                    skills=[s for s in (data.get("skills") or []) if s in load_skills()],
                    type="agent",
                )
                (AGENTS_DIR / f"{slug}.json").write_text(json.dumps(asdict(new_ag), indent=2))
                self.config.active_mode = "agent"
                self.config.active_name = slug
                self.config.save()
                self.messages.clear()
                self.chat_items.append(f"[{self.colors['ok']}]Created & activated agent '{slug}'[/] — {new_ag.description}")
            elif kind == "skill":
                slug = re.sub(r"[^a-zA-Z0-9_-]+", "-", str(data.get("name") or f"custom-{kind}")).strip("-").lower()
                desc = str(data.get("description", ""))
                body = str(data.get("content", ""))
                skill_dir = Path.cwd() / "skills" / slug
                skill_dir.mkdir(parents=True, exist_ok=True)
                if not body.startswith("---"):
                    body = f"---\nname: {slug}\ndescription: {desc}\n---\n\n" + body
                (skill_dir / "SKILL.md").write_text(body.strip() + "\n")
                invalidate_skills_cache()
                if slug not in self.config.active_skills:
                    self.config.active_skills.append(slug)
                    self.config.save()
                self.chat_items.append(f"[{self.colors['ok']}]Created & activated Claude-compatible skill '@{slug}'[/] ({skill_dir / 'SKILL.md'})")
            elif kind == "plugin":
                code_str = str(data.get("code", "")).strip()
                if not code_str:
                    raise ValueError("Generated plugin had empty code.")
                ast.parse(code_str)
                PLUGINS_DIR.mkdir(parents=True, exist_ok=True)
                p_file = PLUGINS_DIR / f"{slug}.py"
                p_file.write_text(code_str + "\n")
                if slug in self.config.disabled_plugins:
                    self.config.disabled_plugins.remove(slug)
                    self.config.save()
                PLUGIN_REGISTRY.reload(self.config.disabled_plugins)
                if slug in PLUGIN_REGISTRY.errors:
                    raise ValueError(f"Plugin load error: {PLUGIN_REGISTRY.errors[slug]}")
                t_cnt = sum(1 for t in PLUGIN_REGISTRY.tools.values() if t.plugin == slug)
                c_cnt = sum(1 for c in PLUGIN_REGISTRY.commands.values() if c.plugin == slug)
                self.chat_items.append(
                    f"[{self.colors['ok']}]Created & loaded plugin '{slug}'[/] ({t_cnt} tools, {c_cnt} commands)"
                )
            else:
                steps = [
                    WorkflowStep(agent=str(s.get("agent", "default")), instruction=str(s.get("instruction", "")))
                    for s in (data.get("steps") or [])
                    if isinstance(s, dict)
                ]
                if not steps:
                    raise ValueError("Generated workflow had no steps.")
                new_wf = WorkflowDef(name=slug, description=str(data.get("description", desc)), steps=steps, type="workflow")
                (AGENTS_DIR / f"{slug}.json").write_text(json.dumps(asdict(new_wf), indent=2))
                self.config.active_mode = "workflow"
                self.config.active_name = slug
                self.config.save()
                self.messages.clear()
                step_list = " → ".join(s.agent for s in steps)
                self.chat_items.append(f"[{self.colors['ok']}]Created & activated workflow '{slug}'[/] ({step_list})")
        except Exception as exc:
            self.chat_items.append(f"[{self.colors['err']}]Failed to generate {kind}: {exc}[/]")
        finally:
            await self._stop_thinking_spinner(spin_id)


    @_with_alt_screen_overlay(enable_mouse=True)
    def show_help_modal(self) -> None:
        self._ensure_sane_tty()

        all_cmds = self._all_slash_commands()
        builtin_set = {c for c, _ in self.SLASH_COMMANDS} | {
            "/mode", "/roadmap", "/verify", "/worktree", "/sidebar", "/eval", "/learn", "/artifacts", "/rewind", "/tasks", "/hooks", "/btw", "/redo", "/plugins", "/generate", "/docs"
        }
        plugin_set = set(PLUGIN_REGISTRY.commands.keys())

        rows: List[Dict[str, str]] = []
        for cmd, desc in all_cmds:
            if cmd in plugin_set:
                cat = "PLUGIN"
            elif cmd in builtin_set:
                cat = "CORE"
            else:
                cat = "CUSTOM"
            rows.append({"cmd": cmd, "cat": cat, "desc": desc})

        ref_items = [
            ("@<file>", "CONTEXT", "Attach file contents (supports @file.py#10-40 line ranges; Tab completes)"),
            ("@<skill>", "CONTEXT", "Inject a saved skill from ~/.local_ai_cli/Skills/ into the turn"),
            ("!<cmd>", "SHELL", "Run an immediate local shell command and attach output to context"),
            ("Tab", "KEY", "Autocomplete slash command / @file, or switch active agent/workflow"),
            ("Shift+Tab", "KEY", "Toggle between BUILD (read/write) and PLAN (read-only) modes"),
            ("Ctrl+P", "KEY", "Open the interactive Command Palette"),
            ("Ctrl+X <k>", "KEY", "Quick chords: n=new, l=sessions, c=compact, u=undo, r=redo, m=models, t=theme, d=diff, g=git, y=copy"),
            ("Esc", "KEY", "Interrupt active model generation or tool execution"),
            ("← / →", "KEY", "Switch top navigation tabs (PROMPT, AGENTS, ADVANCED, HISTORY, SETTINGS, plugin tabs)"),
            ("Terminal Scroll", "KEY", "Use terminal wheel, scrollbar, or Shift+PgUp/PgDn to scroll Prompt history"),
        ]
        for cmd, cat, desc in ref_items:
            rows.append({"cmd": cmd, "cat": cat, "desc": desc})

        idx = 0
        scroll = 0
        filter_q = ""
        filtering = False

        while True:
            filtered = (
                [
                    r for r in rows
                    if filter_q.lower() in r["cmd"].lower()
                    or filter_q.lower() in r["desc"].lower()
                    or filter_q.lower() in r["cat"].lower()
                ]
                if filter_q
                else rows
            )
            if not filtered:
                filtered = [{"cmd": "(no match)", "cat": "INFO", "desc": f"No commands matching '{filter_q}'"}]

            idx = idx % len(filtered)
            self.clear()
            self.render_header()

            w = max(64, self.console.width)
            h = max(16, self.console.height)
            # Locked header (3 rows) + title (1) + table chrome (4) + footer (2) = 10 fixed rows
            max_rows = max(4, h - 10)

            if idx < scroll:
                scroll = idx
            elif idx >= scroll + max_rows:
                scroll = idx - max_rows + 1
            scroll = max(0, min(scroll, max(0, len(filtered) - max_rows)))

            visible = filtered[scroll : scroll + max_rows]

            sub = f"filter: /{filter_q}_" if filtering else f"{len(all_cmds)} commands · {len(ref_items)} shortcuts"
            self.console.print(
                Align.center(
                    universal_gradient_text(
                        f"COMMAND & KEYBINDING REFERENCE  ({sub})",
                        self.colors,
                        max(0, (w - 52) // 2),
                        w,
                        bold=True,
                    )
                )
            )

            avail_w = max(56, w - 12)
            c1_w = max(14, int(avail_w * 0.22))
            c2_w = 10
            c3_w = max(24, avail_w - c1_w - c2_w)

            table = Table(
                box=self._table_box(),
                border_style=self._border_color(),
                header_style="bold",
                expand=False,
                padding=(0, 1),
            )
            table.add_column("", width=2, no_wrap=True)
            table.add_column("Command / Key", style="bold", width=c1_w, no_wrap=True, overflow="ellipsis")
            table.add_column("Type", width=c2_w, no_wrap=True, overflow="ellipsis")
            table.add_column("Description", width=c3_w, no_wrap=True, overflow="ellipsis")

            for off, item in enumerate(visible):
                real_i = scroll + off
                sel = real_i == idx
                ptr = ">" if sel else " "
                row_style = f"bold {self.colors['grad_start']}" if sel else ""
                cat_style = (
                    self.colors["ok"]
                    if item["cat"] == "PLUGIN"
                    else (self.colors["grad_end"] if item["cat"] == "CUSTOM" else "dim")
                )
                table.add_row(
                    ptr,
                    item["cmd"],
                    Text(item["cat"], style=cat_style),
                    item["desc"],
                    style=row_style,
                )

            self.console.print(Align.center(table))

            up_m = "▲ " if scroll > 0 else "  "
            dn_m = " ▼" if (scroll + max_rows) < len(filtered) else "  "
            page_str = f"{up_m}items {scroll + 1}–{scroll + len(visible)} of {len(filtered)}{dn_m}"

            sys.stdout.write(f"\033[{h - 1};1H\033[K")
            sys.stdout.flush()
            self.console.print(
                Align.center(
                    Text(
                        f"{page_str}   |   [↑/↓ or Scroll] Navigate   [PgUp/PgDn] Page   [/] Filter   [Esc / Enter] Close",
                        style="dim",
                    )
                ),
                end="",
            )


            key = read_key()
            if key == "RESIZE":
                continue
            if filtering:
                if key in ("ESC", "ENTER"):
                    filtering = False
                    if key == "ESC":
                        filter_q = ""
                        idx = 0
                        scroll = 0
                elif key == "BACKSPACE":
                    filter_q = filter_q[:-1]
                    idx = 0
                    scroll = 0
                elif len(key) == 1 and key.isprintable():
                    filter_q += key
                    idx = 0
                    scroll = 0
                continue

            if key in ("UP", "WHEEL_UP"):
                idx = (idx - 1) % len(filtered)
            elif key in ("DOWN", "WHEEL_DOWN"):
                idx = (idx + 1) % len(filtered)
            elif key == "PGUP":
                idx = max(0, idx - max_rows)
            elif key == "PGDN":
                idx = min(len(filtered) - 1, idx + max_rows)
            elif key == "/":
                filtering = True
                filter_q = ""
                idx = 0
                scroll = 0
            elif key in ("ESC", "ENTER", "q", "Q"):
                return

    @_with_alt_screen_overlay(enable_mouse=True)
    def show_changelog_modal(self, header_fn=None) -> None:
        self._ensure_sane_tty()

        h_fn = header_fn or self.render_header
        is_startup = header_fn is not None and header_fn == self.render_startup_banner
        scroll = 0

        while True:
            self.clear()
            h_fn()

            w = max(64, self.console.width)
            h = max(16, self.console.height)
            panel_w = min(max(60, w - 8), 108)
            inner_w = max(44, panel_w - 6)

            lines: List[Text] = []
            for r_idx, release in enumerate(CHANGELOG):
                if r_idx > 0:
                    lines.append(Text(""))
                hdr = Text()
                hdr.append(f"v{release['version']}", style=f"bold {self.colors['grad_start']}")
                hdr.append(f"  ({release['date']})", style="dim")
                hdr.append(f"  — {release['title']}", style="bold")
                lines.append(hdr)
                lines.append(Text("─" * min(inner_w, 72), style="dim"))

                for category, summary in release["changes"]:
                    cat_low = category.lower()
                    if cat_low == "fixed":
                        badge_style = f"bold {self.colors['warn']}"
                    elif cat_low == "added":
                        badge_style = f"bold {self.colors['ok']}"
                    else:
                        badge_style = f"bold {self.colors['grad_end']}"
                    prefix_label = f"  [{category}] "
                    wrap_w = max(24, inner_w - len(prefix_label))
                    wrapped = textwrap.wrap(summary, width=wrap_w) or [summary]
                    for w_i, chunk in enumerate(wrapped):
                        row_t = Text()
                        if w_i == 0:
                            row_t.append("  ")
                            row_t.append(f"[{category}]", style=badge_style)
                            row_t.append(f" {chunk}")
                        else:
                            row_t.append(" " * len(prefix_label) + chunk)
                        lines.append(row_t)

            if is_startup:
                header_rows = 12 if h < 30 else 16
            else:
                header_rows = 4
            max_lines = max(5, h - header_rows - 7)
            max_scroll = max(0, len(lines) - max_lines)
            scroll = max(0, min(scroll, max_scroll))
            visible = lines[scroll : scroll + max_lines]

            self.console.print(
                Align.center(
                    universal_gradient_text(
                        f"THULE CHANGELOG  (v{__version__} · {len(CHANGELOG)} releases)",
                        self.colors,
                        max(0, (w - 42) // 2),
                        w,
                        bold=True,
                    )
                )
            )

            body = Group(*visible) if visible else Text("No changelog entries.", style="dim")
            panel = Panel(
                body,
                box=self._table_box(),
                border_style=self._border_color(),
                width=panel_w,
                padding=(0, 2),
            )
            self.console.print(Align.center(panel))

            up_m = "▲ " if scroll > 0 else "  "
            dn_m = " ▼" if scroll < max_scroll else "  "
            end_line = min(len(lines), scroll + len(visible))
            page_str = f"{up_m}lines {scroll + 1}–{end_line} of {len(lines)}{dn_m}"

            sys.stdout.write(f"\033[{h - 1};1H\033[K")
            sys.stdout.flush()
            self.console.print(
                Align.center(
                    Text(
                        f"{page_str}   |   [↑/↓ or Scroll] Scroll   [PgUp/PgDn] Page   [Esc / Enter / q] Close",
                        style="dim",
                    )
                ),
                end="",
            )

            key = read_key()
            if key == "RESIZE":
                continue
            if key in ("UP", "WHEEL_UP"):
                scroll = max(0, scroll - 1)
            elif key in ("DOWN", "WHEEL_DOWN"):
                scroll = min(max_scroll, scroll + 1)
            elif key == "PGUP":
                scroll = max(0, scroll - max_lines)
            elif key == "PGDN":
                scroll = min(max_scroll, scroll + max_lines)
            elif key == "HOME":
                scroll = 0
            elif key == "END":
                scroll = max_scroll
            elif key in ("ESC", "ENTER", "q", "Q"):
                return

    def handle_slash_command(self, text: str) -> bool:
        cmd = text.split()[0].lower()
        if cmd == "/nudge":
            hint = text[len(cmd):].strip()
            nudge_prompt = (
                "Pause for a moment and critically second-guess your previous response and assumptions. "
                "Check for any subtle bugs, flawed logic, edge cases, or better approaches"
                + (f" (specifically: {hint})" if hint else "")
                + ", then continue with your corrected/refined answer."
            )
            if self.chat_items:
                self.chat_items.append(self._rule())
            self.chat_items.append(f"[bold {self.colors['warn']}]⟳ /nudge[/] [dim]{hint or 'second-guessing previous step...'}[/]")
            self.render_prompt_view("", 0)
            asyncio.run(self._run_prompt_interruptible(nudge_prompt, is_continuation=True))
            self.save_session()
            return True
        if cmd in ("/exit", "/quit", "/q"):
            raise KeyboardInterrupt
        if cmd in ("/clear", "/new"):
            self.chat_items.clear()
            self.messages.clear()
            self.scroll_offset = 0
            self._invalidate_prompt_screen()
            self.session_id = datetime.now().strftime("session-%Y%m%d-%H%M%S")
            return True
        if cmd == "/docs":
            topic = text[len(cmd):].strip() or "all"
            doc_text = load_documentation(topic)
            self.chat_items.append(f"[{self.colors['accent']}]--- Thule Documentation ({topic}) ---[/]\n" + doc_text)
            return True
        if cmd in ("/create", "/generate"):
            asyncio.run(self.ai_create_asset(text[len(cmd):].strip()))
            return True
        if cmd == "/mcp":
            self.active_tab = "mcp"
            return True
        if cmd == "/plugins":
            arg_str = text[len(cmd):].strip()
            parts_p = arg_str.split(None, 1) if arg_str else []
            sub = parts_p[0].lower() if parts_p else ""
            rest = parts_p[1].strip() if len(parts_p) > 1 else ""

            if sub in ("store", "manage", "browse"):
                with self._alt_screen_overlay(enable_mouse=True):
                    self.run_plugin_store(initial_section="manage" if sub == "manage" else None)
                return True
            if sub in ("config", "configure"):
                with self._alt_screen_overlay(enable_mouse=True):
                    self._run_configure_plugins(initial_slug=rest or None)
                return True
            if sub == "repo":
                if not rest:
                    self.chat_items.append(
                        f"[bold]Plugin Store Repo:[/] {self.config.plugin_store_repo or '(not set)'} "
                        f"[dim](branch: {self.config.plugin_store_branch or 'main'})[/]"
                    )
                else:
                    self.config.plugin_store_repo = rest
                    self.config.save()
                    self.chat_items.append(f"[{self.colors['ok']}]Plugin Store repo set to: {rest}[/]")
                return True
            if sub in ("check-updates", "updates"):
                ok_c, cat, msg_c = PLUGIN_STORE.fetch_catalog(
                    self.config.plugin_store_repo,
                    branch=self.config.plugin_store_branch,
                    token=self.config.plugin_store_token,
                    force=True,
                )
                if not ok_c:
                    self.chat_items.append(f"[{self.colors['err']}]{msg_c}[/]")
                    return True
                upds = PLUGIN_STORE.check_updates(cat)
                if not upds:
                    self.chat_items.append(f"[{self.colors['ok']}]All {len(PLUGIN_REGISTRY.plugins)} installed plugins are up to date.[/]")
                else:
                    ulines = [f"[bold {self.colors['warn']}]Available Plugin Updates ({len(upds)})[/]"]
                    for uslug, uinfo in upds.items():
                        ulines.append(f"  ● [bold]{uslug}[/]: {uinfo['reason']}")
                    ulines.append("[dim]Run /plugins update all or open Settings -> Plugin Store to update.[/]")
                    self.chat_items.append("\n".join(ulines))
                return True
            if sub == "install":
                if not rest:
                    self.chat_items.append(f"[{self.colors['warn']}]Usage: /plugins install <slug>[/]")
                    return True
                ok_c, cat, msg_c = PLUGIN_STORE.fetch_catalog(
                    self.config.plugin_store_repo,
                    branch=self.config.plugin_store_branch,
                    token=self.config.plugin_store_token,
                    force=True,
                )
                if not ok_c:
                    self.chat_items.append(f"[{self.colors['err']}]{msg_c}[/]")
                    return True
                entry = next((e for e in cat if e["slug"] == rest.lower()), None)
                if not entry:
                    self.chat_items.append(f"[{self.colors['err']}]Plugin '{rest}' not found in store catalog.[/]")
                    return True
                ok_i, msg_i = PLUGIN_STORE.install_plugin(
                    entry,
                    self.config.plugin_store_repo,
                    branch=self.config.plugin_store_branch,
                    token=self.config.plugin_store_token,
                )
                PLUGIN_REGISTRY.reload(self.config.disabled_plugins)
                col = self.colors["ok"] if ok_i else self.colors["err"]
                self.chat_items.append(f"[{col}]{msg_i}[/]")
                return True
            if sub == "update":
                ok_c, cat, msg_c = PLUGIN_STORE.fetch_catalog(
                    self.config.plugin_store_repo,
                    branch=self.config.plugin_store_branch,
                    token=self.config.plugin_store_token,
                    force=True,
                )
                if not ok_c:
                    self.chat_items.append(f"[{self.colors['err']}]{msg_c}[/]")
                    return True
                upds = PLUGIN_STORE.check_updates(cat)
                targets = list(upds.keys()) if (not rest or rest.lower() == "all") else [rest.lower()]
                if not targets:
                    self.chat_items.append(f"[{self.colors['ok']}]No plugin updates available.[/]")
                    return True
                out_lines: List[str] = []
                for tslug in targets:
                    entry = (upds.get(tslug) or {}).get("entry") or next((e for e in cat if e["slug"] == tslug), None)
                    if not entry:
                        out_lines.append(f"[{self.colors['err']}]Plugin '{tslug}' not found in store.[/]")
                        continue
                    ok_u, msg_u = PLUGIN_STORE.update_plugin(
                        tslug,
                        entry,
                        self.config.plugin_store_repo,
                        branch=self.config.plugin_store_branch,
                        token=self.config.plugin_store_token,
                        disabled_plugins=self.config.disabled_plugins,
                    )
                    out_lines.append(f"[{self.colors['ok'] if ok_u else self.colors['err']}]{msg_u}[/]")
                self.chat_items.append("\n".join(out_lines))
                return True
            if sub == "uninstall":
                if not rest:
                    self.chat_items.append(f"[{self.colors['warn']}]Usage: /plugins uninstall <slug>[/]")
                    return True
                ok_u, msg_u = PLUGIN_STORE.uninstall_plugin(rest.lower(), disabled_plugins=self.config.disabled_plugins)
                if rest.lower() in self.config.disabled_plugins:
                    self.config.disabled_plugins.remove(rest.lower())
                    self.config.save()
                self.chat_items.append(f"[{self.colors['ok'] if ok_u else self.colors['err']}]{msg_u}[/]")
                return True
            if sub in ("enable", "disable") and rest:
                slug_t = rest.lower()
                if sub == "disable" and slug_t not in self.config.disabled_plugins:
                    self.config.disabled_plugins.append(slug_t)
                elif sub == "enable" and slug_t in self.config.disabled_plugins:
                    self.config.disabled_plugins.remove(slug_t)
                self.config.save()
                PLUGIN_REGISTRY.reload(self.config.disabled_plugins)
                self.chat_items.append(f"[{self.colors['ok']}]{sub.capitalize()}d plugin '{slug_t}'.[/]")
                return True

            PLUGIN_REGISTRY.reload(self.config.disabled_plugins)
            if not PLUGIN_REGISTRY.plugins:
                if self.chat_items:
                    self.chat_items.append(self._rule())
                self.chat_items.append(
                    f"[dim]No plugins installed in {PLUGINS_DIR} or .thule/Plugins. "
                    f"Open Settings -> Plugin Store or run /plugins store.[/]"
                )
            else:
                lines = ["[bold]Loaded Thule Plugins[/] [dim](run /plugins store to manage, install & configure)[/]"]
                for slug, meta in PLUGIN_REGISTRY.plugins.items():
                    st = "ON" if meta.get("enabled") else "OFF"
                    ver = meta.get("version", "0.1.0")
                    auth = meta.get("author", "Unknown")
                    err = f" [red](ERR: {PLUGIN_REGISTRY.errors[slug]})[/]" if slug in PLUGIN_REGISTRY.errors else ""
                    lines.append(f"  [{st}] [bold]{meta.get('name', slug)}[/] [dim]({slug} v{ver} by {auth})[/] — {meta.get('description', '')}{err}")
                self.chat_items.append("\n".join(lines))
            return True
        if cmd in PLUGIN_REGISTRY.commands:
            spec = PLUGIN_REGISTRY.commands[cmd]
            arg_str = text[len(cmd):].strip()
            try:
                api = PLUGIN_REGISTRY.get_api(spec.plugin)
                sig = inspect.signature(spec.handler)
                n_p = len(sig.parameters)
                if n_p >= 3:
                    out = spec.handler(arg_str, api, self)
                elif n_p == 2:
                    out = spec.handler(arg_str, api)
                else:
                    out = spec.handler(arg_str)
                if asyncio.iscoroutine(out):
                    out = asyncio.run(out)
                if out:
                    self.chat_items.append(f"[{self.colors['ok']}]{cmd}[/]\n{out}")
            except Exception as exc:
                self.chat_items.append(f"[{self.colors['err']}]{cmd} error: {exc}[/]")
            return True
        if cmd == "/connect":
            self.run_setup()
            return True
        if cmd == "/diff":
            self.show_git_diff()
            return True
        if cmd == "/git":
            self.show_git_status()
            return True
        if cmd == "/commit":
            asyncio.run(self.ai_git_commit())
            return True
        if cmd == "/map":
            self.show_repo_map()
            return True
        if cmd in ("/thinking", "/think"):
            arg = text[len(cmd):].strip().lower()
            if arg in THINKING_LEVELS:
                self.config.thinking_level = arg
                self.config.save()
                self.chat_items.append(f"[{self.colors['ok']}]Thinking level set to: [bold]{arg.upper()}[/][/]")
                return True
            opts = [
                f"1. off     — Disable reasoning/thinking tokens {'(current)' if self.config.thinking_level == 'off' else ''}",
                f"2. low     — Fast, lightweight reasoning {'(current)' if self.config.thinking_level == 'low' else ''}",
                f"3. medium  — Balanced step-by-step reasoning {'(current)' if self.config.thinking_level == 'medium' else ''}",
                f"4. high    — Deep multi-step verification & edge-case analysis {'(current)' if self.config.thinking_level == 'high' else ''}",
            ]
            pick = self.select_menu("Select Thinking Level (/thinking):", opts, header_fn=self.render_header)
            if 0 <= pick < len(THINKING_LEVELS):
                chosen_t = THINKING_LEVELS[pick]
                self.config.thinking_level = chosen_t
                self.config.save()
                self.chat_items.append(f"[{self.colors['ok']}]Thinking level set to: [bold]{chosen_t.upper()}[/][/]")
            return True
        if cmd == "/copy":
            arg = text[len(cmd):].strip().lower()
            if arg.isdigit():
                self.copy_last_response(code_only=True, block_index=int(arg))
            else:
                self.copy_last_response(code_only=(arg in ("code", "blocks", "block")))
            return True
        if cmd == "/fork":
            fork_name = text[len(cmd):].strip()
            new_id = self.fork_current_session(fork_name)
            self.chat_items.append(
                f"[{self.colors['ok']}]Forked session -> [bold]{self.session_name}[/] ({new_id}) with {len(self.messages)} messages.[/]"
            )
            return True
        if cmd == "/context":
            ctx_info = self.get_context_usage_info()
            total_tok = ctx_info["used_tokens"]
            ctx_cap = ctx_info["num_ctx"]
            pct = ctx_info["pct_used"]
            sys_tok = _estimate_message_tokens(self.messages[0]) if self.messages and self.messages[0].get("role") == "system" else 0
            chat_tok = sum(_estimate_message_tokens(m) for m in self.messages if m.get("role") in ("user", "assistant"))
            tool_tok = sum(_estimate_message_tokens(m) for m in self.messages if m.get("role") == "tool")
            mem_chars = (len(GLOBAL_MEMORY_FILE.read_text()) if GLOBAL_MEMORY_FILE.exists() else 0) + (
                len((Path.cwd() / "THULE.md").read_text()) if (Path.cwd() / "THULE.md").exists() else 0
            )
            bar_w = 28
            filled = min(bar_w, int((total_tok / ctx_cap) * bar_w))
            bar = ("█" * filled) + ("░" * (bar_w - filled))
            self.chat_items.append(
                f"[bold {self.colors['grad_start']}]Context Window Inspector[/]  [dim](session: {self.session_name} / {self.session_id})[/]\n"
                f"  Usage:   [{self.colors['accent']}]{bar}[/] [bold]{total_tok:,}[/] / {ctx_cap:,} tok ({pct}%)\n"
                f"  System:  ~{sys_tok:,} tok   |   Chat: ~{chat_tok:,} tok   |   Tool outputs: ~{tool_tok:,} tok\n"
                f"  Session totals: prompt={self.prompt_tokens:,} · completion={self.completion_tokens:,}\n"
                f"  Memory:  {mem_chars:,} chars   |   Checkpoints: {len(self.checkpoints)}   |   Queued images: {len(self.pending_images)}"
            )
            return True
        if cmd == "/memory":
            arg = text[len(cmd):].strip()
            local_mem = Path.cwd() / "THULE.md"
            if arg.startswith("add "):
                fact = arg[4:].strip()
                if fact:
                    GLOBAL_MEMORY_FILE.parent.mkdir(parents=True, exist_ok=True)
                    with open(GLOBAL_MEMORY_FILE, "a", encoding="utf-8") as mf:
                        mf.write(f"\n- {fact}")
                    self.chat_items.append(f"[{self.colors['ok']}]Saved to global memory ({GLOBAL_MEMORY_FILE}):[/] {fact}")
                return True
            if arg.startswith("local "):
                fact = arg[6:].strip()
                if fact:
                    with open(local_mem, "a", encoding="utf-8") as mf:
                        mf.write(f"\n- {fact}")
                    self.chat_items.append(f"[{self.colors['ok']}]Saved to project memory ({local_mem}):[/] {fact}")
                return True
            if arg == "edit":
                cur_txt = local_mem.read_text() if local_mem.exists() else "# Project Memory (THULE.md)\n"
                edited = self.open_external_editor(cur_txt)
                if edited:
                    local_mem.write_text(edited + "\n")
                    self.chat_items.append(f"[{self.colors['ok']}]Updated {local_mem}[/]")
                return True
            chunks = []
            if GLOBAL_MEMORY_FILE.exists() and GLOBAL_MEMORY_FILE.read_text().strip():
                chunks.append(f"[bold {self.colors['grad_start']}]Global Memory ({GLOBAL_MEMORY_FILE})[/]\n{GLOBAL_MEMORY_FILE.read_text().strip()}")
            if local_mem.exists() and local_mem.read_text().strip():
                chunks.append(f"[bold {self.colors['grad_end']}]Project Memory ({local_mem})[/]\n{local_mem.read_text().strip()}")
            if not chunks:
                self.chat_items.append("[dim]No memory recorded yet. Use `/memory add <fact>`, `/memory local <fact>`, or `/memory edit`.[/]")
            else:
                self.chat_items.append("\n\n".join(chunks))
            return True
        if cmd == "/web":
            raw_arg = text[len(cmd):].strip()
            parts = raw_arg.split(None, 1) if raw_arg else []
            sub = parts[0].lower() if parts else ""
            val = parts[1].strip() if len(parts) > 1 else ""
            prov = self.config.provider
            mod = self.config.model
            pkey = self._active_profile_key(prov, mod)

            def _web_status_block() -> str:
                eff_m, eff_r = self._effective_web_search_policy(prov, mod)
                tr = self._resolve_web_transport()
                mode_banner = (
                    "OPTION 1 — PRIVACY MODE (SearXNG / Proxy + Query Gatekeeper)"
                    if self.config.web_search_privacy
                    else "OPTION 3 — DEFAULT MODE (Brave/Tavily API w/ DDG fallback + per-profile policy)"
                )
                abl_flag = "YES (auto-protected)" if is_abliterated_model(mod) else "no"
                override_v = self.config.web_search_profile_modes.get(pkey, "(inherit)")
                key_disp = "***set***" if (self.config.web_search_api_key or os.environ.get("BRAVE_API_KEY") or os.environ.get("TAVILY_API_KEY")) else "(none — using DDG fallback)"
                lines = [
                    f"[bold {self.colors['grad_start']}]Web Search Status[/]",
                    f"  Profile Mode:   [bold]{mode_banner}[/]",
                    f"  Enabled:        {'ON' if self.config.web_search_enabled else 'OFF'}",
                    f"  Active Model:   {pkey}  [dim](abliterated detected: {abl_flag})[/]",
                    f"  Effective Rule: [bold]{eff_m.upper()}[/]  [dim]({eff_r})[/]",
                    f"  Model Override: {override_v}  [dim](global default: {self.config.web_search_mode})[/]",
                    f"  Backend Route:  {tr['label']}  [dim](configured: {self.config.web_search_backend})[/]",
                    f"  API Key:        {key_disp}",
                    f"  SearXNG URL:    {self.config.web_search_searxng_url or os.environ.get('SEARXNG_URL', '') or '(not set)'}",
                    f"  Proxy:          {self.config.web_search_proxy or os.environ.get('THULE_WEB_PROXY', '') or '(not set)'}",
                    f"  Gatekeeper LLM: {self.config.web_search_gatekeeper_model or '(built-in heuristics only)'}",
                    f"  Eagerness:      {self.config.web_search_eagerness.upper()}",
                ]
                if not tr["ready"]:
                    lines.append(f"  [{self.colors['warn']}]! {tr['error']}[/]")
                return "\n".join(lines)

            if sub == "status":
                self.chat_items.append(_web_status_block())
                return True
            if sub == "privacy":
                if val.lower() in ("on", "true", "1", "enable"):
                    self.config.web_search_privacy = True
                elif val.lower() in ("off", "false", "0", "disable"):
                    self.config.web_search_privacy = False
                else:
                    self.config.web_search_privacy = not self.config.web_search_privacy
                self.config.save()
                tr = self._resolve_web_transport()
                state = "ON (Option 1: SearXNG/Proxy + Query Gatekeeper)" if self.config.web_search_privacy else "OFF (Option 3: Default Hosted API / DDG + Per-Profile Policy)"
                self.chat_items.append(f"[{self.colors['ok']}]Web Search Privacy Mode: [bold]{state}[/][/]")
                if self.config.web_search_privacy and not tr["ready"]:
                    self.chat_items.append(f"[{self.colors['warn']}]! {tr['error']}[/]")
                return True
            if sub in ("on", "enable"):
                self.config.web_search_enabled = True
                self.config.save()
                self.chat_items.append(f"[{self.colors['ok']}]Web search & web_fetch enabled.[/]")
                return True
            if sub in ("off", "disable"):
                self.config.web_search_enabled = False
                self.config.save()
                self.chat_items.append(f"[{self.colors['warn']}]Web search & web_fetch disabled.[/]")
                return True
            if sub == "mode":
                m_val = val.lower()
                if m_val in ("auto", "filtered", "ask", "off"):
                    self.config.web_search_mode = m_val
                    self.config.save()
                    self.chat_items.append(f"[{self.colors['ok']}]Global web search mode set to [bold]{m_val.upper()}[/].[/]")
                else:
                    self.chat_items.append(f"[{self.colors['warn']}]Usage: /web mode <auto|filtered|ask|off>[/]")
                return True
            if sub == "model":
                m_val = val.lower()
                if m_val in ("reset", "clear", "inherit"):
                    self.config.web_search_profile_modes.pop(pkey, None)
                    self.config.save()
                    self.chat_items.append(f"[{self.colors['ok']}]Cleared per-model web search override for {pkey}.[/]")
                elif m_val in ("auto", "filtered", "ask", "off"):
                    self.config.web_search_profile_modes[pkey] = m_val
                    self.config.save()
                    save_profile(pkey, self.config.provider, self.config.base_url, self.config.model, self.config.api_key, web_search_mode=m_val)
                    self.chat_items.append(f"[{self.colors['ok']}]Web search policy for [bold]{pkey}[/] set to [bold]{m_val.upper()}[/].[/]")
                else:
                    self.chat_items.append(f"[{self.colors['warn']}]Usage: /web model <auto|filtered|ask|off|reset>[/]")
                return True
            if sub == "backend":
                b_val = val.lower()
                if b_val in ("auto", "brave", "tavily", "searxng", "ddg"):
                    self.config.web_search_backend = b_val
                    self.config.save()
                    self.chat_items.append(f"[{self.colors['ok']}]Default web search backend set to [bold]{b_val.upper()}[/].[/]")
                else:
                    self.chat_items.append(f"[{self.colors['warn']}]Usage: /web backend <auto|brave|tavily|searxng|ddg>[/]")
                return True
            if sub == "eagerness":
                e_val = val.lower()
                if e_val in ("low", "medium", "high"):
                    self.config.web_search_eagerness = e_val
                    self.config.save()
                    self.chat_items.append(f"[{self.colors['ok']}]Web search eagerness set to [bold]{e_val.upper()}[/].[/]")
                else:
                    self.chat_items.append(f"[{self.colors['warn']}]Usage: /web eagerness <low|medium|high>[/]")
                return True
            if sub == "searxng":
                self.config.web_search_searxng_url = "" if val.lower() in ("clear", "none") else val.rstrip("/")
                self.config.save()
                self.chat_items.append(f"[{self.colors['ok']}]SearXNG URL: {self.config.web_search_searxng_url or '(cleared)'}[/]")
                return True
            if sub == "proxy":
                self.config.web_search_proxy = "" if val.lower() in ("clear", "none") else val
                self.config.save()
                self.chat_items.append(f"[{self.colors['ok']}]Web search proxy: {self.config.web_search_proxy or '(cleared)'}[/]")
                return True
            if sub == "key":
                self.config.web_search_api_key = "" if val.lower() in ("clear", "none") else val
                self.config.save()
                self.chat_items.append(f"[{self.colors['ok']}]Web search API key {'cleared' if not self.config.web_search_api_key else 'saved'}.[/]")
                return True
            if sub == "gatekeeper":
                self.config.web_search_gatekeeper_model = "" if val.lower() in ("clear", "none") else val
                self.config.save()
                self.chat_items.append(f"[{self.colors['ok']}]Gatekeeper model: {self.config.web_search_gatekeeper_model or '(heuristics only)'}[/]")
                return True
            if sub == "test":
                test_q = val or "python httpx socks proxy"
                res = asyncio.run(self._tool_web_search(test_q, max_results=3))
                self.chat_items.append(res)
                return True

            # Interactive /web menu
            eff_m, _ = self._effective_web_search_policy(prov, mod)
            tr = self._resolve_web_transport()
            opts = [
                f"1. Toggle Privacy Mode (Option 1)   — currently {'ON (SearXNG/Proxy + Gatekeeper)' if self.config.web_search_privacy else 'OFF (Option 3 Default)'}",
                f"2. Default Backend (Option 3)       — currently {self.config.web_search_backend.upper()} (active: {tr['label']})",
                f"3. Set Brave / Tavily API Key       — currently {'***set***' if self.config.web_search_api_key else '(none)'}",
                f"4. Set SearXNG URL (Option 1)       — currently {self.config.web_search_searxng_url or '(not set)'}",
                f"5. Set SOCKS5/Tor/VPN Proxy         — currently {self.config.web_search_proxy or '(not set)'}",
                f"6. Set Policy for Active Model      — {pkey}: {eff_m.upper()}",
                f"7. Set Search Eagerness             — currently {self.config.web_search_eagerness.upper()}",
                f"8. Set Gatekeeper Guard Model       — currently {self.config.web_search_gatekeeper_model or '(heuristics only)'}",
                f"9. Show Detailed Web Search Status",
            ]
            pick = self.select_menu("Web Search & Privacy Configuration (/web):", opts, header_fn=self.render_header)
            if pick == 0:
                self.config.web_search_privacy = not self.config.web_search_privacy
                self.config.save()
                tr2 = self._resolve_web_transport()
                self.chat_items.append(f"[{self.colors['ok']}]Privacy Mode: {'ON (Option 1)' if self.config.web_search_privacy else 'OFF (Option 3 Default)'}[/]")
                if self.config.web_search_privacy and not tr2["ready"]:
                    self.chat_items.append(f"[{self.colors['warn']}]! {tr2['error']}[/]")
            elif pick == 1:
                bks = ["auto", "brave", "tavily", "searxng", "ddg"]
                b_pick = self.select_menu("Select Default Backend:", [f"{b.upper()} {'(current)' if b == self.config.web_search_backend else ''}".strip() for b in bks], header_fn=self.render_header)
                if 0 <= b_pick < len(bks):
                    self.config.web_search_backend = bks[b_pick]
                    self.config.save()
                    self.chat_items.append(f"[{self.colors['ok']}]Default web search backend: {self.config.web_search_backend.upper()}[/]")
            elif pick == 2:
                self.config.web_search_api_key = self._prompt_line_field("Brave or Tavily API Key (tvly-... or Brave token; blank to clear)", self.config.web_search_api_key, mask=True)
                self.config.save()
                self.chat_items.append(f"[{self.colors['ok']}]Web search API key updated.[/]")
            elif pick == 3:
                self.config.web_search_searxng_url = self._prompt_line_field("SearXNG Base URL (e.g. https://searx.example.com)", self.config.web_search_searxng_url).rstrip("/")
                self.config.save()
                self.chat_items.append(f"[{self.colors['ok']}]SearXNG URL: {self.config.web_search_searxng_url or '(cleared)'}[/]")
            elif pick == 4:
                self.config.web_search_proxy = self._prompt_line_field("Proxy URL (e.g. socks5h://127.0.0.1:9050 for Tor)", self.config.web_search_proxy)
                self.config.save()
                self.chat_items.append(f"[{self.colors['ok']}]Web proxy: {self.config.web_search_proxy or '(cleared)'}[/]")
            elif pick == 5:
                m_opts = ["auto", "filtered", "ask", "off", "reset (inherit)"]
                m_pick = self.select_menu(f"Web Search Policy for {pkey}:", m_opts, header_fn=self.render_header)
                if 0 <= m_pick <= 3:
                    self.config.web_search_profile_modes[pkey] = m_opts[m_pick]
                    self.config.save()
                    save_profile(pkey, self.config.provider, self.config.base_url, self.config.model, self.config.api_key, web_search_mode=m_opts[m_pick])
                    self.chat_items.append(f"[{self.colors['ok']}]Policy for {pkey}: {m_opts[m_pick].upper()}[/]")
                elif m_pick == 4:
                    self.config.web_search_profile_modes.pop(pkey, None)
                    self.config.save()
                    self.chat_items.append(f"[{self.colors['ok']}]Reset policy override for {pkey}.[/]")
            elif pick == 6:
                e_opts = ["high", "medium", "low"]
                e_pick = self.select_menu("Web Search Eagerness:", [f"{e.upper()} {'(current)' if e == self.config.web_search_eagerness else ''}".strip() for e in e_opts], header_fn=self.render_header)
                if 0 <= e_pick < len(e_opts):
                    self.config.web_search_eagerness = e_opts[e_pick]
                    self.config.save()
                    self.chat_items.append(f"[{self.colors['ok']}]Web search eagerness: {self.config.web_search_eagerness.upper()}[/]")
            elif pick == 7:
                self.config.web_search_gatekeeper_model = self._prompt_line_field("Optional local guard model (e.g. qwen2.5:3b; blank for heuristics only)", self.config.web_search_gatekeeper_model)
                self.config.save()
                self.chat_items.append(f"[{self.colors['ok']}]Gatekeeper model: {self.config.web_search_gatekeeper_model or '(heuristics only)'}[/]")
            elif pick == 8:
                self.chat_items.append(_web_status_block())
            return True
        if cmd == "/permissions":
            arg = text[len(cmd):].strip().lower()
            modes = ["ask", "auto-edit", "yolo"]
            if arg in modes:
                self.config.permission_mode = arg
                self.config.auto_approve = arg in ("auto-edit", "yolo")
                self.config.save()
                self.chat_items.append(f"[{self.colors['ok']}]Permission mode set to: [bold]{arg.upper()}[/][/]")
                return True
            if arg == "reset":
                self.config.always_allow.clear()
                self.config.permission_mode = "ask"
                self.config.auto_approve = False
                self.config.save()
                self.chat_items.append(f"[{self.colors['warn']}]Reset permission mode to ASK and cleared always-allow rules.[/]")
                return True
            opts = [
                f"1. ask        — Prompt before edits & shell commands {'(current)' if self.config.permission_mode == 'ask' else ''}",
                f"2. auto-edit  — Auto-approve file edits; prompt on shell {'(current)' if self.config.permission_mode == 'auto-edit' else ''}",
                f"3. yolo       — Auto-approve all file edits & shell commands {'(current)' if self.config.permission_mode == 'yolo' else ''}",
                f"4. Clear {len(self.config.always_allow)} persisted always-allow rule(s)",
            ]
            pick = self.select_menu("Permission Policy (/permissions):", opts, header_fn=self.render_header)
            if 0 <= pick <= 2:
                chosen_m = modes[pick]
                self.config.permission_mode = chosen_m
                self.config.auto_approve = chosen_m in ("auto-edit", "yolo")
                self.config.save()
                self.chat_items.append(f"[{self.colors['ok']}]Permission mode: [bold]{chosen_m.upper()}[/][/]")
            elif pick == 3:
                self.config.always_allow.clear()
                self.config.save()
                self.chat_items.append(f"[{self.colors['warn']}]Cleared always-allow rules.[/]")
            return True
        if cmd == "/mode":
            arg_m = text[len(cmd):].strip().lower()
            if arg_m in EXECUTION_MODES:
                self.config.execution_mode = arg_m
                self.config.save()
                self.chat_items.append(f"[{self.colors['ok']}]Execution mode: {arg_m.upper()}[/]")
            elif arg_m:
                self.chat_items.append(f"[{self.colors['err']}]Unknown mode '{arg_m}'. Choose: {', '.join(EXECUTION_MODES)}[/]")
            else:
                nxt = self._cycle_execution_mode()
                self.chat_items.append(f"[{self.colors['ok']}]Execution mode: {nxt.upper()}[/]")
            return True
        if cmd in ("/rewind", "/checkpoints"):
            self.rewind_checkpoint()
            return True
        if cmd == "/artifacts":
            self.browse_artifacts()
            return True
        if cmd in ("/tasks", "/roadmap"):
            arg_str = text[len(cmd):].strip()
            if arg_str:
                sub_parts = arg_str.split(None, 1)
                sub = sub_parts[0].lower()
                rest = sub_parts[1].strip() if len(sub_parts) > 1 else ""
                if sub == "clear":
                    self.tasks.clear()
                    self._tasks_finalized = False
                    self.save_session()
                    self.chat_items.append(f"[{self.colors['ok']}]Cleared roadmap for session {self.session_id}.[/]")
                    return True
                if sub == "add" and rest:
                    self.tasks.append({"title": rest, "status": "pending"})
                    self._tasks_finalized = False
                    self.save_session()
                    self.chat_items.append(Group(*self._format_step_checklist_lines(final=False)))
                    return True
                status_aliases = {
                    "done": "done",
                    "wip": "in_progress",
                    "in_progress": "in_progress",
                    "skip": "skipped",
                    "skipped": "skipped",
                    "fail": "failed",
                    "failed": "failed",
                    "pending": "pending",
                }
                if sub in status_aliases and rest.isdigit():
                    s_idx = int(rest) - 1
                    if 0 <= s_idx < len(self.tasks):
                        self.tasks[s_idx]["status"] = status_aliases[sub]
                        self._tasks_finalized = all(
                            t.get("status") in ("done", "skipped", "failed") for t in self.tasks
                        )
                        self.save_session()
                        self.chat_items.append(Group(*self._format_step_checklist_lines(final=self._tasks_finalized)))
                        return True
                    self.chat_items.append(f"[{self.colors['err']}]Step #{rest} out of range (1..{len(self.tasks)}).[/]")
                    return True
                self.chat_items.append(
                    "[dim]Usage: /roadmap | /roadmap add <step> | /roadmap done|wip|skip|fail|pending <#> | /roadmap clear[/]"
                )
                return True
            if not self.tasks:
                self.chat_items.append("[dim]No roadmap steps in this session yet. Use /roadmap add <step> or ask the model to plan.[/]")
            else:
                self.chat_items.append(Group(*self._format_step_checklist_lines(final=True)))
            return True
        if cmd == "/hooks":
            hk = load_hooks()
            summary = ", ".join(f"{k}:{len(v)}" for k, v in hk.items())
            self.chat_items.append(
                f"[bold]Lifecycle Hooks[/] ({summary})\n"
                f"[dim]Global: {HOOKS_FILE} | Project: {Path.cwd() / '.thule' / 'hooks.json'}[/]"
            )
            return True
        if cmd == "/btw":
            q = text[len(cmd):].strip()
            asyncio.run(self.ask_btw_side_question(q))
            return True
        if cmd == "/redo":
            if not self.redo_stack:
                self.chat_items.append("[dim]Nothing to redo.[/]")
            else:
                restored = self.redo_stack.pop()
                self.messages.extend(restored["messages"])
                self.chat_items.extend(restored["chat"])
                for f_st in restored.get("files", []):
                    target = (Path.cwd() / f_st["path"]).resolve()
                    if f_st["after_existed"]:
                        target.parent.mkdir(parents=True, exist_ok=True)
                        target.write_text(f_st["after_content"])
                    else:
                        target.unlink(missing_ok=True)
                    if f_st.get("checkpoint"):
                        self.checkpoints.append(f_st["checkpoint"])
                self.chat_items.append(f"[{self.colors['ok']}]Redid last turn.[/]")
                self.save_session()
            return True
        if cmd == "/help":
            self.show_help_modal()
            return True
        if cmd in ("/changelog", "/changes"):
            self.show_changelog_modal()
            return True
        if cmd in ("/paste", "/image", "/img"):
            p_arg = text[len(cmd):].strip()
            if p_arg.lower() == "clear":
                cleared = len(self.pending_images)
                self.pending_images.clear()
                self.pending_image_names.clear()
                self.chat_items.append(f"[{self.colors['ok']}]Cleared {cleared} queued image(s).[/]")
                return True
            if p_arg:
                raw_p = Path(p_arg.strip("'\"")).expanduser()
                target = raw_p.resolve() if raw_p.is_absolute() else (Path.cwd() / raw_p).resolve()
                if target.is_dir():
                    imgs = sorted(p for p in target.iterdir() if _is_image_file(p))
                    if not imgs:
                        self.chat_items.append(f"[{self.colors['warn']}]No supported images found in {target}.[/]")
                        return True
                    added = 0
                    for ip in imgs[:12]:
                        if self._attach_image_file(ip, announce=False):
                            added += 1
                    extra = f" (showing first 12 of {len(imgs)})" if len(imgs) > 12 else ""
                    self.chat_items.append(
                        f"[{self.colors['ok']}]Attached {added} image(s) from {target.name}/{extra} ({len(self.pending_images)} queued for next prompt).[/]"
                    )
                    return True
                if target.is_file():
                    self._attach_image_file(target, source_label="image")
                    return True
                self.chat_items.append(f"[{self.colors['err']}]Image or folder not found: {p_arg}[/]")
                return True
            pasted = _try_paste_clipboard_image()
            if pasted:
                raw_payload = pasted[10:] if pasted.startswith("PASTE_IMG:") else pasted[6:]
                paths = [Path(ln.strip().lstrip("@")) for ln in raw_payload.splitlines() if ln.strip()]
                attached_any = False
                for ip in paths:
                    if ip.is_file() and self._attach_image_file(ip, source_label="clipboard"):
                        attached_any = True
                if not attached_any:
                    self.chat_items.append(f"[{self.colors['warn']}]Clipboard image could not be loaded.[/]")
            else:
                self.chat_items.append(f"[{self.colors['warn']}]No image found on clipboard.[/]")
            return True
        if cmd in ("/models", "/model"):
            arg_m = text[len(cmd):].strip()
            if arg_m:
                applied = self._apply_provider_model(arg_m)
                self.chat_items.append(f"[{self.colors['ok']}]Active model switched to [bold]{applied}[/][/]")
            else:
                self.switch_model_picker()
            return True
        if cmd in ("/sessions", "/resume", "/session"):
            sub_raw = text[len(cmd):].strip()
            if not sub_raw:
                self.browse_sessions()
                return True
            sub_parts = sub_raw.split(None, 1)
            sub = sub_parts[0].lower()
            sarg = sub_parts[1].strip() if len(sub_parts) > 1 else ""
            if sub == "new":
                self.save_session()
                self.chat_items.clear()
                self.messages.clear()
                self.checkpoints.clear()
                self.scroll_offset = 0
                self._invalidate_prompt_screen()
                self.session_id = datetime.now().strftime("session-%Y%m%d-%H%M%S")
                self.session_name = sarg or "session"
                self.chat_items.append(f"[{self.colors['ok']}]Started new session: [bold]{self.session_name}[/] ({self.session_id})[/]")
            elif sub == "rename" and sarg:
                self.session_name = sarg
                self.save_session()
                self.chat_items.append(f"[{self.colors['ok']}]Renamed session to [bold]{sarg}[/].[/]")
            elif sub == "fork":
                nid = self.fork_current_session(sarg)
                self.chat_items.append(f"[{self.colors['ok']}]Forked session -> [bold]{self.session_name}[/] ({nid})[/]")
            elif sub == "delete" and sarg:
                deleted = 0
                for f in SESSIONS_DIR.glob("*.json"):
                    if f.stem == sarg or sarg in f.stem:
                        f.unlink(missing_ok=True)
                        deleted += 1
                self.chat_items.append(f"[{self.colors['warn']}]Deleted {deleted} session file(s) matching '{sarg}'.[/]")
            elif sub in ("load", "resume") and sarg:
                if self.load_session_by_id(sarg):
                    self.chat_items.append(f"[{self.colors['ok']}]Resumed session {self.session_id}.[/]")
                else:
                    self.chat_items.append(f"[{self.colors['err']}]Session '{sarg}' not found.[/]")
            else:
                self.browse_sessions()
            return True
        if cmd == "/verify":
            arg_v = text[len(cmd):].strip().lower()
            if arg_v == "init":
                v_path = Path.cwd() / ".thule" / "verify.json"
                v_path.parent.mkdir(parents=True, exist_ok=True)
                if not v_path.exists():
                    v_path.write_text(json.dumps({"commands": ["python3 -m py_compile *.py"]}, indent=2))
                self.chat_items.append(f"[{self.colors['ok']}]Verification config ready: {v_path}[/]")
            else:
                self.run_verify_gate(add_to_chat=True)
            return True
        if cmd == "/worktree":
            self.handle_worktree_command(text[len(cmd):].strip())
            return True
        if cmd == "/topbar":
            self.config.sticky_topbar = not getattr(self.config, "sticky_topbar", False)
            self.config.save()
            self.scroll_offset = 0
            self._enter_main_screen()
            self._invalidate_prompt_screen()
            st = "ON" if self.config.sticky_topbar else "OFF"
            self.chat_items.append(f"[{self.colors['ok']}]Sticky topbar & accelerated scroll: {st}[/]")
            return True
        if cmd == "/sidebar":
            self.config.show_sidebar = not getattr(self.config, "show_sidebar", True)
            self.config.save()
            st = "ON" if self.config.show_sidebar else "OFF"
            self.chat_items.append(f"[{self.colors['ok']}]Right sidebar: {st} (Ctrl+B to toggle)[/]")
            return True
        if cmd == "/eval":
            prompt_arg = text[len(cmd):].strip()
            if not prompt_arg:
                prompt_arg = next(
                    (_message_content_to_text(m.get("content"), include_image_placeholders=False).strip() for m in reversed(self.messages) if m.get("role") == "user" and m.get("content")),
                    "",
                )
            if not prompt_arg:
                self.chat_items.append("[dim]Usage: /eval <prompt> (or run after at least one user message).[/]")
            else:
                self._run_async_blocking(self.run_eval_benchmark(prompt_arg))
            return True
        if cmd == "/learn":
            slug_arg = text[len(cmd):].strip()
            self._run_async_blocking(self.learn_skill_from_session(slug_arg))
            return True
        if cmd == "/theme":
            targ = text[len(cmd):].strip().lower()
            if targ == "edit":
                self.open_theme_editor(self.config.theme)
            elif targ and targ in load_themes():
                self.config.theme = targ
                self.config.save()
                self.console = Console(theme=self._rich_theme())
                self._invalidate_prompt_screen()
                self.chat_items.append(f"[{self.colors['ok']}]Theme switched to {targ}[/]")
            else:
                self.switch_theme_picker()
            return True
        if cmd == "/auto":
            self.config.auto_approve = not self.config.auto_approve
            self.config.save()
            state = "ON" if self.config.auto_approve else "OFF"
            self.chat_items.append(f"[{self.colors['ok']}]Auto-approve tools: {state}[/]")
            return True
        if cmd in ("/ref", "/docs-skills", "/self-ref"):
            self.config.auto_docs_skills = not self.config.auto_docs_skills
            self.config.save()
            state = "ON" if self.config.auto_docs_skills else "OFF"
            self.chat_items.append(f"[{self.colors['ok']}]AI on-demand docs & skills lookup: {state}[/]")
            return True
        if cmd == "/undo":
            turns = int(text[len(cmd):].strip()) if text[len(cmd):].strip().isdigit() else 1
            turns = max(1, min(20, turns))
            reverted_count = 0
            for _ in range(turns):
                popped_msgs: List[Dict[str, Any]] = []
                while self.messages and self.messages[-1].get("role") != "user":
                    popped_msgs.insert(0, self.messages.pop())
                if self.messages and self.messages[-1].get("role") == "user":
                    popped_msgs.insert(0, self.messages.pop())
                popped_chat = [self.chat_items.pop()] if self.chat_items else []
                reverted_files: List[Dict[str, Any]] = []
                while self.checkpoints and self.checkpoints[-1].get("msg_len", 0) >= len(self.messages):
                    cp = self.checkpoints.pop()
                    target = (Path.cwd() / cp["path"]).resolve()
                    after_existed = target.is_file()
                    after_content = target.read_text(errors="replace") if after_existed else ""
                    if cp["existed"]:
                        target.parent.mkdir(parents=True, exist_ok=True)
                        target.write_text(Path(cp["snapshot"]).read_text(errors="replace"))
                    else:
                        target.unlink(missing_ok=True)
                    reverted_files.append({
                        "path": cp["path"],
                        "after_existed": after_existed,
                        "after_content": after_content,
                        "checkpoint": cp,
                    })
                reverted_count += len(reverted_files)
                if popped_msgs or popped_chat or reverted_files:
                    self.redo_stack.append({"messages": popped_msgs, "chat": popped_chat, "files": reverted_files})
            f_note = f" and reverted {reverted_count} file edit(s)" if reverted_count else ""
            self.chat_items.append(f"[{self.colors['warn']}]Undid {turns} turn(s){f_note} (/redo to restore).[/]")
            self.save_session()
            return True
        if cmd == "/compact":
            arg = text[len(cmd):].strip()
            self._run_async_blocking(self.compact_session(instructions=arg))
            return True
        if cmd == "/init":
            self.init_agents_md()
            return True
        if cmd == "/export":
            self.export_session_md(text[len(cmd):].strip())
            return True
        if cmd == "/editor":
            draft = self.open_external_editor()
            if draft:
                if self.chat_items:
                    self.chat_items.append(self._rule())
                self.chat_items.append(f"[{self.colors['grad_start']}]>[/] {draft}")
                self.render_prompt_view("", 0)
                asyncio.run(self._run_prompt_interruptible(draft))
            return True
        if cname in ("skill", "skills"):
            parts_sk = text.split(None, 2)
            sub_sk = parts_sk[1].lower() if len(parts_sk) > 1 else "list"
            arg_sk = parts_sk[2].strip().lstrip("@").lower() if len(parts_sk) > 2 else ""
            if sub_sk == "reload":
                invalidate_skills_cache()
                smap = load_skills(force=True)
                self.chat_items.append(f"[{self.colors['ok']}]Reloaded {len(smap)} Agent Skills.[/]")
                return True
            smap = load_skills()
            if sub_sk == "create" and arg_sk:
                slug = re.sub(r"[^a-z0-9-]+", "-", arg_sk).strip("-")
                sdir = Path.cwd() / ".agents" / "skills" / slug
                (sdir / "references").mkdir(parents=True, exist_ok=True)
                (sdir / "scripts").mkdir(parents=True, exist_ok=True)
                sfile = sdir / "SKILL.md"
                if not sfile.exists():
                    sfile.write_text(
                        f"---\nname: {slug}\ndescription: Describe when the agent should use {slug}.\nargument-hint: \"[target]\"\n---\n\n# {slug}\n\nInstructions for {slug}. Target: `$ARGUMENTS`\n",
                        encoding="utf-8",
                    )
                invalidate_skills_cache()
                self.chat_items.append(f"[{self.colors['ok']}]Created Claude/Antigravity skill:[/] {sfile}")
                return True
            if sub_sk in ("enable", "on") and arg_sk in smap:
                if arg_sk not in self.config.active_skills:
                    self.config.active_skills.append(arg_sk)
                    self.config.save()
                self.chat_items.append(f"[{self.colors['ok']}]Enabled skill:[/] @{arg_sk}")
                return True
            if sub_sk in ("disable", "off") and arg_sk:
                if arg_sk in self.config.active_skills:
                    self.config.active_skills.remove(arg_sk)
                    self.config.save()
                    self.chat_items.append(f"[{self.colors['ok']}]Disabled skill:[/] @{arg_sk}")
                else:
                    self.chat_items.append(f"[dim]Skill @{arg_sk} is not currently pinned active.[/]")
                return True
            if sub_sk == "toggle" and arg_sk in smap:
                if arg_sk in self.config.active_skills:
                    self.config.active_skills.remove(arg_sk)
                    st_lbl = "disabled"
                else:
                    self.config.active_skills.append(arg_sk)
                    st_lbl = "enabled"
                self.config.save()
                self.chat_items.append(f"[{self.colors['ok']}]Skill @{arg_sk} {st_lbl}.[/]")
                return True
            if sub_sk == "info" and arg_sk in smap:
                sk = smap[arg_sk]
                flags = []
                if not sk.user_invocable:
                    flags.append("model-only")
                if sk.disable_model_invocation:
                    flags.append("manual-only")
                if sk.context_mode == "fork":
                    flags.append(f"fork:{sk.subagent_type}")
                if sk.model_override:
                    flags.append(f"model:{sk.model_override}")
                if sk.effort_override:
                    flags.append(f"effort:{sk.effort_override}")
                if sk.paths_glob:
                    flags.append(f"paths:{','.join(sk.paths_glob)}")
                self.chat_items.append(
                    f"[bold]{sk.name}[/] [{sk.scope}] ({sk.path})\n"
                    f"Description: {sk.description}\n"
                    f"Flags: {', '.join(flags) or 'default (inline, user+model)'}\n"
                    f"Allowed tools: {', '.join(sk.allowed_tools) or 'all'} | Resources: {', '.join(sk.resources) or 'none'}"
                )
                return True
            lines_sk = [f"[bold]Loaded Agent Skills ({len(smap)}):[/] [dim](use /skill info|enable|disable|create|reload)[/]"]
            for sk in sorted(smap.values(), key=lambda x: (0 if x.scope == "project" else 1, x.name)):
                on_tag = f" [{self.colors['ok']}]ON[/]" if sk.name in self.config.active_skills else ""
                scope_tag = f" [dim][{sk.scope}][/]"
                res_tag = f" [dim](+{len(sk.resources)} files)[/]" if sk.resources else ""
                inv_tag = " [dim](manual)[/]" if sk.disable_model_invocation else (" [dim](model-only)[/]" if not sk.user_invocable else "")
                lines_sk.append(f"  [bold]/{sk.name}[/]{on_tag}{scope_tag}{inv_tag}{res_tag} — {sk.description[:95]}")
            self.chat_items.append("\n".join(lines_sk))
            return True

        _smap = load_skills()
        if cname in _smap and _smap[cname].user_invocable:
            sk = _smap[cname]
            arg_str = text[len(cmd):].strip()
            rendered = render_skill_body(sk, arg_str, session_id=self.session_id, allow_shell=self.config.auto_approve)
            base_hint = f"\n\nSkill base directory: `{sk.base_dir}`" if sk.base_dir else ""
            res_hint = f" (resources: {', '.join(sk.resources[:25])})" if sk.resources else ""
            tools_hint = f"\nAllowed tools for this skill: {', '.join(sk.allowed_tools)}" if sk.allowed_tools else ""
            if self.chat_items:
                self.chat_items.append(self._rule())
            self.chat_items.append(f"[{self.colors['grad_start']}]>[/] /{cname} {arg_str}".strip())
            self.render_prompt_view("", 0)
            prompt_payload = f"[Invoked Skill: @{sk.name}]\n{rendered}{base_hint}{res_hint}{tools_hint}"
            prev_think = self.config.thinking_level
            prev_model = self.config.model
            try:
                if sk.effort_override and sk.effort_override in ("off", "low", "medium", "high"):
                    self.config.thinking_level = sk.effort_override
                if sk.context_mode == "fork":
                    agents, _ = load_agents_and_workflows()
                    sub_ag = agents.get(sk.subagent_type) or agents.get("reviewer") or AgentDef(
                        name=sk.subagent_type, description=sk.description, system_prompt="You are a focused subagent."
                    )
                    if sk.model_override:
                        sub_ag = AgentDef(**{**asdict(sub_ag), "model": sk.model_override})
                    sys_fork = self.build_system_prompt(sub_ag, [])
                    if sk.allowed_tools:
                        sys_fork += f"\n\n--- SKILL TOOL RESTRICTION ---\nRestrict your tool usage to: {', '.join(sk.allowed_tools)}."
                    sub_convo = [
                        {"role": "system", "content": sys_fork},
                        {"role": "user", "content": prompt_payload},
                    ]
                    res_out = asyncio.run(self.run_single_agent(sub_ag, sub_convo, label=f"skill:{sk.name}"))
                    self.messages.append({"role": "user", "content": f"/{cname} {arg_str}".strip()})
                    self.messages.append({"role": "assistant", "content": res_out})
                else:
                    if sk.model_override:
                        self.config.model = sk.model_override
                    asyncio.run(self._run_prompt_interruptible(prompt_payload))
            finally:
                self.config.thinking_level = prev_think
                self.config.model = prev_model
            self.save_session()
            return True

        custom_cmds = load_custom_commands()
        cname = cmd.lstrip("/")
        if cname in custom_cmds:
            arg_str = text[len(cmd):].strip()
            expanded = custom_cmds[cname].replace("$ARGUMENTS", arg_str)
            if self.chat_items:
                self.chat_items.append(self._rule())
            self.chat_items.append(f"[{self.colors['grad_start']}]>[/] /{cname} {arg_str}".strip())
            self.render_prompt_view("", 0)
            asyncio.run(self._run_prompt_interruptible(expanded))
            self.save_session()
            return True
        return False

    # --------------------------------------------------------------------------
    # 3. PROMPT TAB (LIVE SLASH + @FILE AUTOCOMPLETE, GHOST PREDICTION & HISTORY)
    # --------------------------------------------------------------------------
    SLASH_COMMANDS: List[tuple[str, str]] = [
        ("/help", "Show all slash commands & keybindings"),
        ("/changelog", "View Thule release history and recent changes"),
        ("/docs", "Read Thule documentation (agents, themes, workflows, plugins, etc.)"),
        ("/mcp", "Open MCP Servers tab (Obsidian, Roblox, stdio JSON-RPC tools)"),
        ("/create", "AI-generate a workflow, agent, theme, or plugin"),
        ("/generate", "Alias for /create (workflow, agent, theme, plugin)"),
        ("/connect", "Open endpoint & provider landing setup"),
        ("/models", "Switch / discover available models from endpoint"),
        ("/diff", "View colored unstaged git diff"),
        ("/git", "View git status & recent commits"),
        ("/commit", "Generate AI commit message & commit changes"),
        ("/map", "Show compact repository file & symbol map"),
        ("/copy", "Code Block Copy Selector & response copier (/copy [code|<n>])"),
        ("/fork", "Fork current conversation into a new independent session"),
        ("/context", "Inspect token usage, context window budget & attachments"),
        ("/memory", "View or add persistent global/project memory (/memory add|local)"),
        ("/permissions", "Manage tool approval policy (ask / auto-edit / yolo)"),
        ("/web", "Configure web search, privacy mode (SearXNG/proxy + gatekeeper) & API"),
        ("/paste", "Paste clipboard image or attach image/folder (/paste [path|clear])"),
        ("/sessions", "Manage sessions (browse, new, rename, fork, delete)"),
        ("/new", "Start a new clean session"),
        ("/undo", "Undo the last prompt & assistant response"),
        ("/compact", "Summarize older turns to compact context"),
        ("/auto", "Toggle auto-approve for file edits & commands"),
        ("/ref", "Toggle AI on-demand docs & skills lookup"),
        ("/verify", "Run verification gate checks"),
        ("/worktree", "Manage shadow git worktree sandbox"),
        ("/topbar", "Toggle sticky topbar & accelerated viewport scroll"),
        ("/sidebar", "Toggle right sidebar"),
        ("/eval", "Benchmark prompt across models/profiles"),
        ("/learn", "Extract project skill from session"),
        ("/theme", "Open theme studio & editor"),
        ("/init", "Generate AGENTS.md project context in current directory"),
        ("/export", "Export current conversation to Markdown"),
        ("/editor", "Compose multi-line prompt in $EDITOR"),
        ("/clear", "Clear current chat view and reset session"),
        ("/exit", "Exit Thule Local AI CLI"),
    ]

    def _all_slash_commands(self) -> List[tuple[str, str]]:
        extra = [
            ("/mode", "Toggle Plan (read-only) vs Build execution mode"),
            ("/artifacts", "Review generated Markdown artifacts"),
            ("/rewind", "Rewind file edits to a saved checkpoint"),
            ("/roadmap", "View/manage per-session roadmap"),
            ("/tasks", "Alias for /roadmap"),
            ("/hooks", "Inspect lifecycle hooks"),
            ("/btw", "Ask an ephemeral side question"),
            ("/redo", "Restore last undone turn"),
            ("/nudge", "Halt AI mid-thought, ask it to second-guess itself, and continue"),
        ]
        plugin_cmds = [(k, v.description[:75]) for k, v in PLUGIN_REGISTRY.commands.items()]
        skill_cmds = [
            (f"/{s.name}", f"[skill] {s.argument_hint + ' — ' if s.argument_hint else ''}{s.description[:75]}")
            for s in sorted(load_skills().values(), key=lambda x: x.name)
            if s.user_invocable
        ]
        custom = [(f"/{k}", v.splitlines()[0][:55]) for k, v in load_custom_commands().items()] + skill_cmds + plugin_cmds + [("/skills", "Manage Agent Skills (list, info, enable, disable, create, reload)"), ("/skill", "Alias for /skills"), ("/plugins", "List and reload installed Python plugins")]
        seen = set()
        merged: List[tuple[str, str]] = []
        for item in extra + self.SLASH_COMMANDS + custom:
            if item[0] not in seen:
                seen.add(item[0])
                merged.append(item)
        return merged

    def _slash_matches(self, buf: str) -> List[tuple[str, str]]:
        if not buf.startswith("/"):
            return []
        if " " in buf:
            parts = buf.split(" ")
            if len(parts) == 2 and parts[0].lower() in ("/create", "/generate"):
                sub_prefix = parts[1].lower()
                sub_opts = [
                    (f"{parts[0]} workflow", "Generate & activate a multi-step agent workflow"),
                    (f"{parts[0]} agent", "Generate & activate a specialized AI agent"),
                    (f"{parts[0]} skill", "Generate & activate a Claude/Antigravity SKILL.md package"),
                    (f"{parts[0]} theme", "Generate & apply a hex/gradient TUI theme"),
                    (f"{parts[0]} plugin", "Generate & hot-load a Python tool/command plugin"),
                ]
                return [(cmd, desc) for cmd, desc in sub_opts if parts[1].lower() == "" or cmd.split(" ", 1)[1].startswith(sub_prefix)]
            if len(parts) == 2 and parts[0].lower() in ("/skill", "/skills"):
                sub_prefix = parts[1].lower()
                sub_opts = [
                    (f"{parts[0]} list", "List all discovered project & global skills"),
                    (f"{parts[0]} info", "Show metadata, flags, and resources for a skill"),
                    (f"{parts[0]} enable", "Pin a skill active globally"),
                    (f"{parts[0]} disable", "Unpin an active skill"),
                    (f"{parts[0]} toggle", "Toggle a skill's global active state"),
                    (f"{parts[0]} create", "Scaffold a new SKILL.md package in .agents/skills/"),
                    (f"{parts[0]} reload", "Rescan all skill directories immediately"),
                ]
                return [(cmd, desc) for cmd, desc in sub_opts if sub_prefix == "" or cmd.split(" ", 1)[1].startswith(sub_prefix)]
            if len(parts) == 2 and parts[0].lower() == "/web":
                sub_prefix = parts[1].lower()
                sub_opts = [
                    ("/web status", "Show active web search mode, backend, proxy & model policy"),
                    ("/web privacy", "Toggle Privacy Mode (Option 1: SearXNG/proxy + Gatekeeper)"),
                    ("/web mode", "Set global policy: auto | filtered | ask | off"),
                    ("/web model", "Set per-model policy: auto | filtered | ask | off | reset"),
                    ("/web backend", "Set Default Mode backend: auto | brave | tavily | searxng | ddg"),
                    ("/web eagerness", "Set lookup frequency: high | medium | low"),
                    ("/web searxng", "Set remote SearXNG URL for Privacy Mode"),
                    ("/web proxy", "Set SOCKS5/Tor/VPN proxy URL for Privacy Mode"),
                    ("/web key", "Set Brave or Tavily Search API key"),
                    ("/web gatekeeper", "Set optional local guard LLM for Query Gatekeeper"),
                    ("/web test", "Run a live test search with current settings"),
                ]
                return [(cmd, desc) for cmd, desc in sub_opts if sub_prefix == "" or cmd.split(" ", 1)[1].startswith(sub_prefix)]
            return []
        prefix = buf.lower()
        return [(cmd, desc) for cmd, desc in self._all_slash_commands() if cmd.startswith(prefix)]

    def _at_file_matches(self, buf: str) -> List[str]:
        m = re.search(r"(?:^|\s)@([a-zA-Z0-9_./-]*)$", buf)
        if not m:
            return []
        frag = m.group(1).lower()
        hits: List[str] = []
        # Include matching skills first so @<skill> autocompletes seamlessly
        for s_name in sorted(load_skills().keys()):
            if not frag or frag in s_name.lower():
                hits.append(s_name)
                if len(hits) >= 4:
                    break
        cwd_s = str(Path.cwd())
        now = time.monotonic()
        cache = getattr(self, "_workspace_files_cache", None)
        if cache is None or cache[0] != cwd_s or (now - cache[1]) >= 3.0:
            ignore = {".git", "node_modules", "__pycache__", ".venv", "venv", "target", "dist", "build"}
            all_files: List[str] = []
            for root, dirs, files in os.walk(Path.cwd()):
                dirs[:] = [d for d in sorted(dirs) if d not in ignore and not d.startswith(".")]
                for f in sorted(files):
                    if f.startswith("."):
                        continue
                    all_files.append(str(Path(root, f).relative_to(Path.cwd())))
                    if len(all_files) >= 4000:
                        break
                if len(all_files) >= 4000:
                    break
            self._workspace_files_cache = (cwd_s, now, all_files)
        else:
            all_files = cache[2]
        for rel in all_files:
            if not frag or frag in rel.lower():
                if rel not in hits:
                    hits.append(rel)
                if len(hits) >= 8:
                    return hits
        return hits

    def _slash_prediction(self, buf: str) -> str:
        matches = self._slash_matches(buf)
        if matches:
            top_cmd = matches[0][0]
            return top_cmd[len(buf):] if len(top_cmd) > len(buf) else ""
        m = re.search(r"(?:^|\s)@([a-zA-Z0-9_./-]*)$", buf)
        if m:
            frag = m.group(1)
            f_hits = self._at_file_matches(buf)
            if f_hits and f_hits[0].lower().startswith(frag.lower()) and len(f_hits[0]) > len(frag):
                return f_hits[0][len(frag):]
        return ""

    def _input_visual_rows(self, buf: str, cursor: int) -> int:
        w = max(20, self.console.width)
        ghost = self._slash_prediction(buf) if cursor == len(buf) else ""
        rows = sum(max(1, ((2 + len(ln)) // w) + 1) for ln in (buf + ghost).split("\n"))
        return max(1, rows)

    def _redraw_input_line(self, buf: str, cursor: int) -> None:
        self.render_prompt_view(buf, cursor)

    def _format_spinner_lines(self, hide_plain_thinking: bool = False) -> List[Text]:
        if not self._active_spinners:
            return []
        frames = ["⠟", "⠯", "⠷", "⠾", "⠽", "⠻"]
        dots = [".", "..", "..."]
        c = self.colors
        accent = c.get("accent", DEFAULT_THEME["accent"])
        multi = len(self._active_spinners) > 1
        out: List[Text] = []
        for entry in self._active_spinners:
            verb = entry.get("verb") or "Thinking"
            prog = entry.get("progress")
            if hide_plain_thinking and prog is None and verb == "Thinking":
                continue
            tick = entry["tick"]
            frame = frames[tick % len(frames)]
            dot = dots[(tick // 2) % len(dots)]
            t = Text(no_wrap=True)
            t.append(frame, style=f"bold {accent}")
            if prog is not None:
                pct = max(0.0, min(1.0, float(prog)))
                bar_w = 20
                filled = int(round(pct * bar_w))
                empty = bar_w - filled
                pct_int = int(round(pct * 100))
                t.append(f" {verb}  [", style="")
                if filled > 0:
                    t.append_text(universal_gradient_text("█" * filled, c, 0, bar_w, bold=False))
                if empty > 0:
                    t.append("░" * empty, style="dim")
                t.append(f"] {pct_int:>3}%", style=f"bold {c.get('grad_end', accent)}")
                detail = entry.get("progress_detail") or entry.get("label") or ""
                if detail:
                    t.append(f"  ({detail})", style="dim")
            else:
                t.append(f" {verb}{dot}")
                if entry.get("label") and (multi or verb != "Thinking"):
                    t.append(f" ({entry['label']})", style="dim")
            out.append(t)
        return out

    @staticmethod
    def _describe_tool_activity(fn_name: str, args: Dict[str, Any]) -> str:
        p = str(args.get("path") or args.get("file_path") or args.get("filename") or "").strip()
        p_name = Path(p).name if p else ""
        if fn_name == "read_file":
            return f"Reading {p_name}..." if p_name else "Reading file..."
        if fn_name == "view_image":
            return f"Viewing {p_name}..." if p_name else "Viewing images..."
        if fn_name in ("edit_file", "fuzzy_edit_file"):
            return f"Editing {p_name}..." if p_name else "Editing file..."
        if fn_name == "write_file":
            return f"Writing {p_name}..." if p_name else "Writing file..."
        if fn_name == "search_files":
            return "Searching files..."
        if fn_name == "list_files":
            return "Listing files..."
        if fn_name == "run_shell_command":
            return "Running command..."
        if fn_name == "web_search":
            return "Searching web..."
        if fn_name == "web_fetch":
            return "Fetching web page..."
        if fn_name == "delegate_subagent":
            return f"Running @{args.get('agent_name', 'subagent')}..."
        if fn_name == "create_artifact":
            return "Writing artifact..."
        if fn_name == "manage_tasks":
            return ""
        if fn_name == "compact_context":
            return "Compacting context..."
        if fn_name == "get_context_usage":
            return "Checking context usage..."
        return f"Running {fn_name}..."

    def _format_step_checklist_lines(self, max_width: int = 120, final: bool = False) -> List[Text]:
        """Render multi-step checklist in Antigravity style:
        ⣿ 0/4 steps · Reading file...
         └  ● Add live model picker setting type
            ○ Wire BookRip models list and handoff
            ○ Create text translate plugin
            ○ Update docs and run end-to-end tests
        """
        if not self.tasks:
            return []
        c = self.colors
        total = len(self.tasks)
        done_c = sum(1 for t in self.tasks if t.get("status") == "done")
        all_done = all(t.get("status") in ("done", "skipped", "failed") for t in self.tasks)
        has_failed = any(t.get("status") == "failed" for t in self.tasks)

        frames = ["⣿", "⠟", "⠯", "⠷", "⠾", "⠽", "⠻"]
        tick = self._active_spinners[0]["tick"] if self._active_spinners else int(time.time() * 8)
        lead_glyph = (
            ("✗" if has_failed else "✓")
            if (final or all_done)
            else frames[tick % len(frames)]
        )
        lead_style = (
            f"bold {c['err']}" if (final or all_done) and has_failed
            else (f"bold {c['ok']}" if (final or all_done) else "dim")
        )

        activity = ""
        if final or all_done:
            activity = "Failed" if has_failed else "Done"
        else:
            if self._step_activity:
                activity = self._step_activity
            elif self._active_spinners:
                v = self._active_spinners[0].get("verb") or "Thinking"
                activity = v if v.endswith("...") else f"{v}..."
            else:
                activity = "Working..."

        hdr = Text(no_wrap=True)
        hdr.append(f"{lead_glyph}  ", style=lead_style)
        hdr.append(f"{done_c}/{total} steps", style="dim")
        if activity:
            hdr.append(f" · {activity}", style="dim")
        hdr.truncate(max_width, overflow="ellipsis")

        lines: List[Text] = [hdr]
        for idx, t in enumerate(self.tasks):
            st = str(t.get("status") or "pending").lower()
            title = str(t.get("title") or "").strip()
            row = Text(no_wrap=True)
            if idx == 0:
                row.append(" └  ", style="dim")
            else:
                row.append("    ", style="dim")

            if st == "in_progress":
                row.append("● ", style=f"bold {c['warn']}")
                row.append(title, style=c["warn"])
            elif st == "done":
                row.append("✓ ", style=f"bold {c['ok']}")
                row.append(title, style="dim")
            elif st == "failed":
                row.append("✗ ", style=f"bold {c['err']}")
                row.append(title, style=c["err"])
            elif st == "skipped":
                row.append("– ", style="dim")
                row.append(title, style="dim")
            else:
                row.append("○ ", style="dim")
                row.append(title, style="")

            row.truncate(max_width, overflow="ellipsis")
            lines.append(row)
        return lines


    def _format_tool_indicator(
        self,
        verb: str,
        subject: str,
        meta: str = "",
        failed: bool = False,
        expandable: bool = False,
    ) -> Text:
        """Render a bulleted tool activity line matching the active theme:
        ● Verb subject (meta) (ctrl+o to expand)
        """
        bullet_color = self.colors.get("grad_end", self.colors.get("accent", DEFAULT_THEME["accent"]))
        verb_color = (
            self.colors.get("error", "#ff5555")
            if failed
            else self.colors.get("accent", self.colors.get("grad_start", DEFAULT_THEME["accent"]))
        )
        t = Text()
        t.append("● ", style=f"bold {bullet_color}")
        t.append(verb, style=f"bold {verb_color}")
        if subject:
            t.append(f" {subject}")
        if meta:
            t.append(f" ({meta})", style="dim")
        if expandable:
            t.append(" (ctrl+o to expand)", style="dim")
        return t

    def _append_tool_activity(
        self,
        verb: str,
        target: str = "",
        failed: bool = False,
        detail: str = "",
    ) -> None:
        """Append or coalesce consecutive tool indicators into:
        ● Ran 4 commands (1 failed)
        ● Edited 1 file (configuration.md)
        ● Read 3 files (a.py, b.py, c.py)
        """
        entry = {
            "_tool_activity": True,
            "verb": verb,
            "items": [(target, failed, detail)],
            "expanded": False,
        }
        if (
            self.chat_items
            and isinstance(self.chat_items[-1], dict)
            and self.chat_items[-1].get("_tool_activity")
            and self.chat_items[-1].get("verb") == verb
        ):
            self.chat_items[-1]["items"].append((target, failed, detail))
        else:
            self.chat_items.append(entry)
        if getattr(self, "active_tab", "") == "prompt" and getattr(self, "_active_spinners", None):
            self._render_active_spinners()

    def _render_tool_activity_entry(self, entry: dict) -> Any:
        verb = entry.get("verb", "Ran")
        items = entry.get("items", [])
        count = len(items)
        fail_count = sum(1 for _, f, _ in items if f)
        has_detail = any(bool(d) for _, _, d in items)
        targets = [t for t, _, _ in items if t]

        noun_map = {
            "Ran": ("command", "commands"),
            "Read": ("file", "files"),
            "Edited": ("file", "files"),
            "Wrote": ("file", "files"),
            "Deleted": ("file", "files"),
            "Listed": ("directory", "directories"),
            "Searched": ("query", "queries"),
            "Fetched": ("URL", "URLs"),
        }
        singular, plural = noun_map.get(verb, ("item", "items"))
        noun = singular if count == 1 else plural
        subject = f"{count} {noun}"

        meta_parts = []
        if verb == "Ran":
            if fail_count:
                meta_parts.append(f"{fail_count} failed")
            elif count == 1 and targets:
                cmd_preview = targets[0].strip().splitlines()[0]
                if len(cmd_preview) > 48:
                    cmd_preview = cmd_preview[:45] + "..."
                meta_parts.append(cmd_preview)
        else:
            if targets:
                shown = ", ".join(targets[:3])
                if len(targets) > 3:
                    shown += f", +{len(targets) - 3} more"
                meta_parts.append(shown)
            if fail_count:
                meta_parts.append(f"{fail_count} failed")

        expanded = bool(entry.get("expanded"))
        header = self._format_tool_indicator(
            verb=verb,
            subject=subject,
            meta="; ".join(meta_parts),
            failed=(fail_count == count and count > 0),
            expandable=(has_detail and not expanded),
        )
        if not (expanded and has_detail):
            return header
        blocks: List[Any] = [header]
        for tgt, is_fail, det in items:
            if not det:
                continue
            st_col = self.colors.get("err", "#ef4444") if is_fail else "dim"
            blocks.append(Text.from_markup(f"  [{st_col}]↳ {tgt or verb}:[/]"))
            blocks.append(Padding(Text("\n".join(str(det).strip().splitlines()[:24]), style="dim"), (0, 0, 0, 4)))
        return Group(*blocks)


    def _active_profile_key(self, provider: str = "", model: str = "") -> str:
        prov = (provider or self.config.provider or "").strip().lower()
        mod = (model or self.config.model or "").strip()
        return f"{prov}:{mod}" if prov else mod

    def _effective_web_search_policy(self, provider: str = "", model: str = "") -> tuple[str, str]:
        """
        Resolve effective web search policy for the active model/profile.
        Returns (mode, reason) where mode is one of 'auto', 'filtered', 'ask', 'off'.
        - Option 3 (Default, web_search_privacy=False): 'auto' for normal models, 'ask' for
          detected abliterated/uncensored models unless explicitly overridden per profile.
        - Option 1 (Privacy Mode, web_search_privacy=True): 'filtered' (Query Gatekeeper)
          unless globally or per-profile set to 'ask' or 'off'.
        """
        if not self.config.web_search_enabled or self.config.web_search_mode == "off":
            return "off", "disabled in config"
        prov = (provider or self.config.provider or "").strip().lower()
        mod = (model or self.config.model or "").strip()
        key_full = self._active_profile_key(prov, mod)
        overrides = self.config.web_search_profile_modes or {}
        override = (overrides.get(key_full) or overrides.get(mod) or "").strip().lower()
        if override == "off":
            return "off", f"per-model override ({key_full})"

        abliterated = is_abliterated_model(mod)
        global_mode = (self.config.web_search_mode or "auto").strip().lower()
        if global_mode not in ("auto", "filtered", "ask", "off"):
            global_mode = "auto"

        if self.config.web_search_privacy:
            # Option 1: Privacy Mode uses Query Gatekeeper ('filtered') by default
            if override in ("ask", "filtered", "auto"):
                if override == "auto":
                    return "filtered", f"privacy mode gatekeeper ({key_full})"
                return override, f"per-model override in privacy mode ({key_full})"
            if global_mode == "ask":
                return "ask", "global ask mode (privacy mode)"
            return "filtered", "privacy mode (remote/proxied + query gatekeeper)"

        # Option 3: Default Mode
        if override in ("auto", "filtered", "ask"):
            return override, f"per-model override ({key_full})"
        if abliterated:
            return "ask", f"abliterated/uncensored model detected ({mod}); enable /web privacy or set /web model auto"
        return global_mode, "default mode"

    def _resolve_web_transport(self) -> Dict[str, Any]:
        """Resolve active search backend, credentials, SearXNG endpoint, and proxy."""
        privacy = bool(self.config.web_search_privacy)
        searxng_url = (self.config.web_search_searxng_url or os.environ.get("SEARXNG_URL", "")).strip().rstrip("/")
        proxy = (self.config.web_search_proxy or os.environ.get("THULE_WEB_PROXY", "")).strip()
        cfg_key = (self.config.web_search_api_key or "").strip()
        env_brave = os.environ.get("BRAVE_API_KEY", "").strip()
        env_tavily = os.environ.get("TAVILY_API_KEY", "").strip()
        pref = (self.config.web_search_backend or "auto").strip().lower()

        if privacy:
            # Option 1: Never fail open to unproxied local search
            if searxng_url:
                return {
                    "privacy": True,
                    "backend": "searxng",
                    "searxng_url": searxng_url,
                    "proxy": proxy,
                    "api_key": "",
                    "ready": True,
                    "error": "",
                    "label": "private/searxng+proxy" if proxy else "private/searxng",
                }
            if proxy:
                return {
                    "privacy": True,
                    "backend": "ddg",
                    "searxng_url": "",
                    "proxy": proxy,
                    "api_key": "",
                    "ready": True,
                    "error": "",
                    "label": "private/proxy+ddg",
                }
            return {
                "privacy": True,
                "backend": "none",
                "searxng_url": "",
                "proxy": "",
                "api_key": "",
                "ready": False,
                "error": (
                    "Privacy Mode (Option 1) is enabled, but neither a SearXNG URL nor a SOCKS5/HTTP proxy is configured. "
                    "Refusing to search directly from your local IP. Run `/web searxng <url>` or `/web proxy socks5h://127.0.0.1:9050` "
                    "(or `/web privacy off` to switch back to Default Mode)."
                ),
                "label": "private/unconfigured",
            }

        # Option 3: Default Mode (Brave / Tavily -> SearXNG -> DDG fallback)
        if pref == "tavily":
            key = cfg_key or env_tavily
            if key:
                return {"privacy": False, "backend": "tavily", "searxng_url": "", "proxy": "", "api_key": key, "ready": True, "error": "", "label": "tavily"}
            return {"privacy": False, "backend": "ddg", "searxng_url": "", "proxy": "", "api_key": "", "ready": True, "error": "", "label": "ddg (tavily key missing)"}
        if pref == "brave":
            key = cfg_key or env_brave
            if key:
                return {"privacy": False, "backend": "brave", "searxng_url": "", "proxy": "", "api_key": key, "ready": True, "error": "", "label": "brave"}
            return {"privacy": False, "backend": "ddg", "searxng_url": "", "proxy": "", "api_key": "", "ready": True, "error": "", "label": "ddg (brave key missing)"}
        if pref == "searxng":
            if searxng_url:
                return {"privacy": False, "backend": "searxng", "searxng_url": searxng_url, "proxy": "", "api_key": "", "ready": True, "error": "", "label": "searxng"}
            return {"privacy": False, "backend": "ddg", "searxng_url": "", "proxy": "", "api_key": "", "ready": True, "error": "", "label": "ddg (searxng url missing)"}
        if pref == "ddg":
            return {"privacy": False, "backend": "ddg", "searxng_url": "", "proxy": "", "api_key": "", "ready": True, "error": "", "label": "ddg"}

        # pref == "auto"
        if cfg_key.startswith("tvly-") or (not cfg_key and env_tavily):
            return {"privacy": False, "backend": "tavily", "searxng_url": "", "proxy": "", "api_key": cfg_key or env_tavily, "ready": True, "error": "", "label": "tavily"}
        if cfg_key or env_brave:
            return {"privacy": False, "backend": "brave", "searxng_url": "", "proxy": "", "api_key": cfg_key or env_brave, "ready": True, "error": "", "label": "brave"}
        if searxng_url:
            return {"privacy": False, "backend": "searxng", "searxng_url": searxng_url, "proxy": "", "api_key": "", "ready": True, "error": "", "label": "searxng"}
        return {"privacy": False, "backend": "ddg", "searxng_url": "", "proxy": "", "api_key": "", "ready": True, "error": "", "label": "ddg"}

    @staticmethod
    def _make_web_httpx_client(proxy: str = "", timeout: float = 15.0) -> httpx.AsyncClient:
        kwargs: Dict[str, Any] = {"timeout": timeout, "follow_redirects": True}
        p = (proxy or "").strip()
        if p:
            if p.lower().startswith("socks"):
                try:
                    import socksio  # noqa: F401
                except ImportError as exc:
                    raise RuntimeError(
                        'SOCKS5/Tor proxy requires the socksio package. Install it with: pip install "httpx[socks]"'
                    ) from exc
            kwargs["proxy"] = p
        return httpx.AsyncClient(**kwargs)

    async def _run_query_gatekeeper(self, text: str, kind: str = "search") -> tuple[str, str]:
        """
        Gatekeeper for Privacy Mode / 'filtered' web policy.
        Runs fast local heuristics first, plus optional local guard model if configured.
        Returns ('ALLOW', '') or ('REVIEW', '<reason>').
        """
        verdict, reason = gatekeeper_check_heuristic(text, kind=kind)
        if verdict != "ALLOW":
            return verdict, reason

        guard_model = (self.config.web_search_gatekeeper_model or "").strip()
        if not guard_model:
            return "ALLOW", ""

        # Optional lightweight local guard model check (Ollama / configured base_url)
        guard_url = "http://localhost:11434/v1/chat/completions"
        guard_headers = {"Content-Type": "application/json"}
        if ":" in guard_model and guard_model.split(":", 1)[0].lower() in LOCAL_PROVIDERS:
            prov_g, mod_g = guard_model.split(":", 1)
            preset = next((p for p in PROVIDER_PRESETS if p["id"] == prov_g.lower()), None)
            if preset:
                guard_url = f"{preset['url'].rstrip('/')}/chat/completions"
            guard_model = mod_g.strip()
        elif self.config.provider in LOCAL_PROVIDERS:
            guard_url = f"{self.config.base_url.rstrip('/')}/chat/completions"

        prompt = (
            "You are a strict web-query safety gatekeeper for an AI coding assistant.\n"
            f"Inspect this outgoing web {kind} request: {text!r}\n"
            "Reply ALLOW if it is a normal technical, programming, documentation, news, or general factual lookup "
            "that contains no leaked secrets/API keys/personal info and no harmful/illegal/NSFW intent.\n"
            "Otherwise reply REVIEW: <brief reason>."
        )
        try:
            async with httpx.AsyncClient(timeout=8.0) as client:
                resp = await client.post(
                    guard_url,
                    headers=guard_headers,
                    json={
                        "model": guard_model,
                        "messages": [{"role": "user", "content": prompt}],
                        "temperature": 0.0,
                        "max_tokens": 48,
                        "stream": False,
                    },
                )
                resp.raise_for_status()
                data = resp.json()
                ans = (data.get("choices", [{}])[0].get("message", {}).get("content") or "").strip()
                first_line = ans.splitlines()[0].strip() if ans else ""
                if first_line.upper().startswith("ALLOW"):
                    return "ALLOW", ""
                return "REVIEW", first_line or "flagged by guard model"
        except Exception as exc:
            return "REVIEW", f"gatekeeper model ({guard_model}) unavailable: {exc}"

    async def _web_search_tavily(self, query: str, max_results: int, api_key: str, topic: str = "general", proxy: str = "") -> str:
        payload: Dict[str, Any] = {
            "api_key": api_key,
            "query": query,
            "max_results": max_results,
            "search_depth": "basic",
            "include_answer": True,
        }
        if topic == "news":
            payload["topic"] = "news"
        async with self._make_web_httpx_client(proxy=proxy, timeout=18.0) as client:
            resp = await client.post("https://api.tavily.com/search", json=payload)
            resp.raise_for_status()
            data = resp.json()
        results: List[str] = []
        answer = (data.get("answer") or "").strip()
        if answer:
            results.append(f"Summary: {answer}")
        for item in (data.get("results") or [])[:max_results]:
            title = (item.get("title") or "").strip()
            href = (item.get("url") or "").strip()
            snippet = (item.get("content") or "").strip()[:500]
            if title and href:
                results.append(f"- {title}\n  URL: {href}\n  Snippet: {snippet}")
        if not results:
            return f"No web results found for: {query}"
        return f"Web search results [tavily] for '{query}':\n\n" + "\n\n".join(results)

    async def _web_search_brave(self, query: str, max_results: int, api_key: str, topic: str = "general", proxy: str = "") -> str:
        endpoint = "https://api.search.brave.com/res/v1/news/search" if topic == "news" else "https://api.search.brave.com/res/v1/web/search"
        headers = {
            "Accept": "application/json",
            "X-Subscription-Token": api_key,
        }
        async with self._make_web_httpx_client(proxy=proxy, timeout=15.0) as client:
            resp = await client.get(endpoint, params={"q": query, "count": max_results}, headers=headers)
            resp.raise_for_status()
            data = resp.json()
        raw_items = (data.get("results") if topic == "news" else data.get("web", {}).get("results")) or []
        results: List[str] = []
        for item in raw_items[:max_results]:
            title = (item.get("title") or "").strip()
            href = (item.get("url") or "").strip()
            snippet = (item.get("description") or "").strip()[:500]
            if title and href:
                results.append(f"- {title}\n  URL: {href}\n  Snippet: {snippet}")
        if not results:
            return f"No web results found for: {query}"
        return f"Web search results [brave] for '{query}':\n\n" + "\n\n".join(results)

    async def _web_search_searxng(self, query: str, max_results: int, searxng_url: str, topic: str = "general", proxy: str = "") -> str:
        params: Dict[str, Any] = {"q": query, "format": "json"}
        if topic == "news":
            params["categories"] = "news"
        elif topic == "docs":
            params["categories"] = "it,general"
        headers = {
            "Accept": "application/json",
            "User-Agent": "ThuleCLI/1.0",
        }
        async with self._make_web_httpx_client(proxy=proxy, timeout=18.0) as client:
            resp = await client.get(f"{searxng_url.rstrip('/')}/search", params=params, headers=headers)
            resp.raise_for_status()
            data = resp.json()
        results: List[str] = []
        for item in (data.get("results") or [])[:max_results]:
            title = (item.get("title") or "").strip()
            href = (item.get("url") or "").strip()
            snippet = (item.get("content") or "").strip()[:500]
            engine = (item.get("engine") or "").strip()
            eng_tag = f" ({engine})" if engine else ""
            if title and href:
                results.append(f"- {title}{eng_tag}\n  URL: {href}\n  Snippet: {snippet}")
        if not results:
            return f"No web results found for: {query}"
        tag = "private/searxng+proxy" if proxy else "searxng"
        return f"Web search results [{tag}] for '{query}':\n\n" + "\n\n".join(results)

    async def _web_search_ddg(self, query: str, max_results: int, proxy: str = "") -> str:
        import html
        import urllib.parse

        url = "https://html.duckduckgo.com/html/"
        headers = {
            "User-Agent": "Mozilla/5.0 (X11; Linux x86_64) AppleWebKit/537.36 Chrome/128.0 Safari/537.36",
            "Referer": "https://html.duckduckgo.com/",
        }
        async with self._make_web_httpx_client(proxy=proxy, timeout=15.0) as client:
            resp = await client.post(url, data={"q": query}, headers=headers)
            resp.raise_for_status()
            body = resp.text

        blocks = re.findall(
            r'<a[^>]*class="result__a"[^>]*href="([^"]+)"[^>]*>(.*?)</a>.*?'
            r'(?:<a[^>]*class="result__snippet"[^>]*>(.*?)</a>|<div[^>]*class="result__snippet"[^>]*>(.*?)</div>)',
            body,
            flags=re.DOTALL | re.IGNORECASE,
        )
        results = []
        for raw_href, raw_title, snip_a, snip_b in blocks:
            title = html.unescape(re.sub(r"<[^>]+>", "", raw_title)).strip()
            snippet = html.unescape(re.sub(r"<[^>]+>", "", snip_a or snip_b or "")).strip()
            href = html.unescape(raw_href)
            if "uddg=" in href:
                parsed = urllib.parse.parse_qs(urllib.parse.urlparse(href).query)
                if "uddg" in parsed:
                    href = parsed["uddg"][0]
            if title and href:
                results.append(f"- {title}\n  URL: {href}\n  Snippet: {snippet}")
            if len(results) >= max_results:
                break

        if not results:
            return f"No web results found for: {query}"
        tag = "private/proxy+ddg" if proxy else "ddg"
        return f"Web search results [{tag}] for '{query}':\n\n" + "\n\n".join(results)

    async def _tool_web_search(self, query: str, max_results: int = 5, topic: str = "general") -> str:
        """Search the web using the configured transport (Default Option 3 or Privacy Mode Option 1)."""
        q = (query or "").strip()
        if not q:
            return "Error: empty search query."
        max_results = max(1, min(int(max_results or 5), 10))
        topic_clean = (topic or "general").strip().lower()
        if topic_clean not in ("general", "news", "docs"):
            topic_clean = "general"

        tr = self._resolve_web_transport()
        if not tr["ready"]:
            return f"Error: {tr['error']}"

        backend = tr["backend"]
        proxy = tr["proxy"]
        try:
            if backend == "tavily":
                return await self._web_search_tavily(q, max_results, tr["api_key"], topic=topic_clean, proxy=proxy)
            if backend == "brave":
                return await self._web_search_brave(q, max_results, tr["api_key"], topic=topic_clean, proxy=proxy)
            if backend == "searxng":
                return await self._web_search_searxng(q, max_results, tr["searxng_url"], topic=topic_clean, proxy=proxy)
            return await self._web_search_ddg(q, max_results, proxy=proxy)
        except Exception as exc:
            # In Default Mode (not Privacy Mode), gracefully fall back from hosted API to DDG if API fails
            if not tr["privacy"] and backend in ("brave", "tavily"):
                try:
                    fb = await self._web_search_ddg(q, max_results)
                    return f"(Note: {backend} search failed: {exc}; fell back to DuckDuckGo)\n\n{fb}"
                except Exception:
                    pass
            return f"Web search failed ({tr['label']}): {exc}"

    async def _tool_web_fetch(self, url: str, max_chars: int = 8000) -> str:
        """Fetch a public HTTP/HTTPS web page and return clean readable text/Markdown."""
        u = (url or "").strip()
        ok_url, reason = _is_safe_public_url(u)
        if not ok_url:
            return f"Error: blocked URL ({reason})."
        max_chars = max(500, min(int(max_chars or 8000), 20000))
        tr = self._resolve_web_transport()
        proxy = tr["proxy"] if tr["privacy"] else ""
        headers = {
            "User-Agent": "Mozilla/5.0 (X11; Linux x86_64) AppleWebKit/537.36 Chrome/128.0 Safari/537.36",
            "Accept": "text/html,application/xhtml+xml,text/plain,text/markdown,application/json;q=0.9,*/*;q=0.5",
        }
        try:
            async with self._make_web_httpx_client(proxy=proxy, timeout=18.0) as client:
                resp = await client.get(u, headers=headers)
                resp.raise_for_status()
                ctype = (resp.headers.get("content-type") or "").lower()
                if any(b in ctype for b in ("image/", "video/", "audio/", "application/pdf", "application/octet-stream", "application/zip")):
                    return f"Error: unsupported binary content-type '{ctype}' for {u}"
                raw_text = resp.text
        except Exception as exc:
            return f"Web fetch failed ({u}): {exc}"

        if "html" in ctype or "<html" in raw_text[:400].lower():
            body = html_to_readable_text(raw_text, max_chars=max_chars)
        else:
            body = raw_text.strip()
            if len(body) > max_chars:
                body = body[:max_chars].rstrip() + f"\n\n[... truncated at {max_chars:,} chars ...]"
        if not body:
            return f"Fetched {u}, but no readable text content was extracted."
        route_tag = " [private/proxy]" if proxy else ""
        return f"Fetched content from {u}{route_tag}:\n\n{body}"

    def _prompt_header_signature(self, width: int) -> Tuple[Any, ...]:
        done_t = sum(1 for t in self.tasks if t.get("status") == "done")
        return (
            self.config.theme,
            self.config.active_mode,
            self.config.active_name,
            self.config.provider,
            self.config.model,
            self.config.execution_mode,
            bool(self.config.auto_approve),
            tuple(self.config.active_skills),
            tuple(get_all_tabs()),
            self.active_tab,
            getattr(self, "_tab_scroll_offset", 0),
            len(self.tasks),
            done_t,
            len(self.checkpoints),
            width,
        )

    @staticmethod
    def _chat_item_snapshot(item: Any) -> Optional[Tuple[Any, ...]]:
        if isinstance(item, dict) and item.get("_tool_activity"):
            return (id(item), len(item.get("items", [])), bool(item.get("expanded")))
        return None

    @staticmethod
    def _normalize_ansi_crlf(text: str) -> str:
        return text.replace("\r\n", "\n").replace("\n", "\r\n")

    def _render_header_to_ansi(self, width: int) -> str:
        temp_console = Console(
            width=max(20, width),
            height=max(8, self.console.height),
            force_terminal=True,
            color_system=self.console.color_system,
        )
        orig_console = self.console
        try:
            self.console = temp_console
            with temp_console.capture() as cap:
                self.render_header()
            return self._normalize_ansi_crlf(cap.get())
        finally:
            self.console = orig_console

    def _render_item_to_ansi(self, item: Any, width: int) -> str:
        renderable = (
            self._render_tool_activity_entry(item)
            if isinstance(item, dict) and item.get("_tool_activity")
            else item
        )
        temp_console = Console(width=max(20, width), force_terminal=True, color_system=self.console.color_system, theme=self._rich_theme())
        with temp_console.capture() as cap:
            try:
                temp_console.print(renderable)
            except Exception:
                temp_console.print(Text(str(renderable)))
        return self._normalize_ansi_crlf(cap.get())

    def _render_single_line_ansi(self, renderable: Any, width: int) -> str:
        temp_console = Console(width=max(10, width), force_terminal=True, color_system=self.console.color_system, theme=self._rich_theme())
        with temp_console.capture() as cap:
            temp_console.print(renderable, end="", overflow="crop", no_wrap=True)
        raw = cap.get().replace("\r\n", "\n")
        return raw.split("\n", 1)[0]

    def _wrap_input_for_zone(
        self, buf: str, cursor: int, row_w: int, max_rows: int
    ) -> Tuple[List[str], int, int]:
        cursor = max(0, min(len(buf), cursor))
        ghost = self._slash_prediction(buf) if cursor == len(buf) else ""
        logical_lines = buf.split("\n")
        visual_rows: List[str] = []
        cursor_row = 0
        cursor_col = 3
        abs_idx = 0

        first_pref = str(self.layout.get("prompt_prefix", "> ") or "> ")
        for l_idx, ln in enumerate(logical_lines):
            pref = first_pref if l_idx == 0 else "· "
            row_chars: List[str] = [pref]
            cur_w = cell_len(pref)
            for ch in ln:
                cw = cell_len(ch)
                if cur_w + cw > row_w and cur_w > 0:
                    visual_rows.append("".join(row_chars))
                    row_chars = []
                    cur_w = 0
                if abs_idx == cursor:
                    cursor_row = len(visual_rows)
                    cursor_col = cur_w + 1
                row_chars.append(ch)
                cur_w += cw
                abs_idx += 1
            if abs_idx == cursor:
                cursor_row = len(visual_rows)
                cursor_col = cur_w + 1
            if l_idx == len(logical_lines) - 1 and ghost:
                rem = max(0, row_w - cur_w)
                if rem > 0:
                    g_fit = Text(ghost)
                    g_fit.truncate(rem, overflow="crop")
                    if g_fit.plain:
                        row_chars.append(f"\033[2m{g_fit.plain}\033[0m")
            visual_rows.append("".join(row_chars))
            abs_idx += 1

        if not visual_rows:
            visual_rows = [first_pref]
            cursor_row = 0
            cursor_col = cell_len(first_pref) + 1
        elif buf == "" and len(visual_rows) == 1 and not ghost:
            ph = "Ask anything, @file, or /command..."
            rem = max(0, row_w - cell_len(first_pref))
            if rem > 4:
                p_fit = Text(ph)
                p_fit.truncate(rem, overflow="ellipsis")
                visual_rows[0] = f"{first_pref}\033[2m{p_fit.plain}\033[0m"

        if max_rows > 0 and len(visual_rows) > max_rows:
            win_start = max(0, min(cursor_row - max_rows + 1, len(visual_rows) - max_rows))
            if cursor_row < win_start:
                win_start = cursor_row
            visual_rows = visual_rows[win_start : win_start + max_rows]
            cursor_row -= win_start

        return visual_rows, cursor_row, cursor_col

    def _render_sidebar_lines(self, side_w: int, num_rows: int) -> List[str]:
        c = self.colors
        muted = self._muted_color()
        ctx = self.get_context_usage_info()
        mcp_cnt = len(getattr(MCP_MANAGER, "servers", {}) or {})
        plug_cnt = max(0, len(PLUGIN_REGISTRY.plugins) - len(self.config.disabled_plugins))
        mod_files: List[str] = []
        seen_mod: set = set()
        for cp in reversed(getattr(self, "checkpoints", [])):
            p = str(cp.get("path", "")).strip()
            if p and p not in seen_mod:
                seen_mod.add(p)
                mod_files.append(p)
        mod_cnt = len(mod_files)
        cp_cnt = len(getattr(self, "checkpoints", []))

        agents, _ = load_agents_and_workflows()
        if self.config.active_mode == "workflow":
            role_lbl = f"workflow:{self.config.active_name}"
            target_info = f"{self.config.provider}/{self.config.model}"
        else:
            ag = agents.get(self.config.active_name)
            if ag:
                prov, _, _, mod = self.resolve_endpoint(ag)
                target_info = f"{prov}/{mod}"
            else:
                target_info = f"{self.config.provider}/{self.config.model}"
            role_lbl = f"agent:{self.config.active_name}"
        skills_str = ",".join(self.config.active_skills) if self.config.active_skills else "none"
        think_lvl = str(getattr(self.config, "thinking_level", "off") or "off")

        # Mini segmented context usage bar (OpenCode style)
        pct = max(0, min(100, int(ctx.get("pct_used", 0))))
        bar_w = max(10, min(18, side_w - 8))
        filled = int(round((pct / 100.0) * bar_w))
        bar_col = c["err"] if pct >= 90 else (c["warn"] if pct >= 75 else c["accent"])
        ctx_bar = f"[{bar_col}]{'▮' * filled}[/][{muted}]{'▯' * (bar_w - filled)}[/]"

        mcp_names = list((getattr(MCP_MANAGER, "servers", {}) or {}).keys())
        raw_entries: List[str] = [
            f"[bold]{self.session_name or self.session_id[:16]}[/]  {self._mode_badge_markup()}",
            f"[{c['user']}]{target_info}[/]",
            f"[{muted}]{role_lbl} · think:{think_lvl}[/]",
            "",
            f"[bold]Context[/]",
            f"[{muted}]{ctx['used_tokens']:,} tokens ({pct}% used)[/]",
            f"{ctx_bar}",
            "",
            f"[bold]MCP[/]",
        ]
        if mcp_names:
            for m_name in mcp_names[:4]:
                raw_entries.append(f"[{c['ok']}]•[/] {m_name} [{muted}]Connected[/]")
            if len(mcp_names) > 4:
                raw_entries.append(f"[{muted}]  +{len(mcp_names) - 4} more[/]")
        else:
            raw_entries.append(f"[{muted}]No MCP servers[/]")
        raw_entries.append(f"[{muted}]plugins {plug_cnt} · skills {skills_str}[/]")

        if self.tasks:
            done_c = sum(1 for t in self.tasks if t.get("status") == "done")
            raw_entries.append("")
            raw_entries.append(f"[bold]Roadmap[/] [{muted}]({done_c}/{len(self.tasks)})[/]")
            for t in self.tasks[: max(1, num_rows - len(raw_entries) - 3)]:
                st = t.get("status", "pending")
                title = str(t.get("title", "")).strip()
                if st == "done":
                    raw_entries.append(f"[{c['ok']}]✓[/] [{muted}]{title}[/]")
                elif st == "in_progress":
                    raw_entries.append(f"[{c['warn']}]●[/] {title}")
                elif st == "failed":
                    raw_entries.append(f"[{c['err']}]✗[/] {title}")
                else:
                    raw_entries.append(f"[{muted}]○ {title}[/]")

        if mod_files and len(raw_entries) + 4 < num_rows:
            raw_entries.append("")
            raw_entries.append(f"[bold]Modified[/] [{muted}]({mod_cnt})[/]")
            for mp in mod_files[: min(5, max(1, num_rows - len(raw_entries) - 3))]:
                raw_entries.append(f"[{c['ok']}]M[/] [{muted}]{Path(mp).name}[/]")

        footer_entries: List[str] = []
        if num_rows - len(raw_entries) >= 3:
            cwd_disp = str(Path.cwd()).replace(str(Path.home()), "~")
            footer_entries = [
                f"[{muted}]{cwd_disp}[/]",
                f"[{c['ok']}]•[/] [bold]Thule[/] [{muted}]{__version__}[/]",
            ]

        out: List[str] = []
        top_count = max(0, num_rows - len(footer_entries))
        for idx_r in range(top_count):
            if idx_r < len(raw_entries) and raw_entries[idx_r]:
                t = Text.from_markup(raw_entries[idx_r])
                t.truncate(side_w, overflow="ellipsis")
                out.append(self._render_single_line_ansi(t, side_w))
            else:
                out.append("")
        for f_entry in footer_entries:
            t = Text.from_markup(f_entry)
            t.truncate(side_w, overflow="ellipsis")
            out.append(self._render_single_line_ansi(t, side_w))
        return out[:num_rows]

    def _build_dynamic_zone(
        self,
        current_input: str,
        cursor: int,
        width: int,
        height: int,
        include_stream: bool = True,
        with_sidebar: bool = True,
    ) -> Tuple[List[str], int, int]:
        use_sidebar = with_sidebar and bool(getattr(self.config, "show_sidebar", True)) and width >= 100
        side_w = min(34, max(26, width // 4)) if use_sidebar else 0
        main_w = (width - side_w - 3) if use_sidebar else width
        row_w = max(16, main_w - 1)
        max_zone_rows = max(4, height - 1)

        # 1. Input rows (bounded so the dynamic zone always fits inside the viewport)
        max_in_rows = max(1, max_zone_rows - 2)
        input_lines, in_cur_row, in_cur_col = self._wrap_input_for_zone(
            current_input, cursor, row_w, max_in_rows
        )
        self._last_input_visual_rows = len(input_lines)

        # 2. Autocomplete dropdown rows (fitted within remaining zone budget)
        ac_budget = max(0, max_zone_rows - 2 - len(input_lines))
        ac_lines: List[str] = []
        matches = self._slash_matches(current_input)
        file_matches = [] if matches else self._at_file_matches(current_input)
        if matches and ac_budget >= 2:
            ac_lines.append(self._render_single_line_ansi(Text("  Tab/→ to complete · Enter to run", style="dim"), row_w))
            for idx, (cmd, desc) in enumerate(matches[: min(8, ac_budget - 1)]):
                t = Text("  ")
                t.append(f"{cmd:<11}", style="bold" if idx == 0 else "dim")
                t.append(f" — {desc}", style="dim")
                t.truncate(row_w, overflow="ellipsis")
                ac_lines.append(self._render_single_line_ansi(t, row_w))
        elif file_matches and ac_budget >= 2:
            ac_lines.append(self._render_single_line_ansi(Text("  Tab to attach @file", style="dim"), row_w))
            for idx, rel in enumerate(file_matches[: min(6, ac_budget - 1)]):
                t = Text(f"  @{rel}", style="bold" if idx == 0 else "dim")
                t.truncate(row_w, overflow="ellipsis")
                ac_lines.append(self._render_single_line_ansi(t, row_w))

        # 3. Rule + OpenCode-style composer metadata & footer
        is_oc_style = (self.layout.get("header_style") == "opencode" or self.layout.get("chat_style") == "cli")
        rule_line = self._render_single_line_ansi(self._rule(), main_w)
        cwd_short = Path.cwd().name
        git_info = get_git_summary()
        git_seg = f" ({git_info})" if git_info else ""
        ctx_pct = self.get_context_usage_info()["pct_used"]
        if ctx_pct >= 95:
            ctx_badge = f"[bold {self.colors['err']}]ctx:{ctx_pct}% (!)[/]"
        elif ctx_pct >= 85:
            ctx_badge = f"[bold {self.colors['warn']}]ctx:{ctx_pct}% (!)[/]"
        else:
            ctx_badge = f"[dim]ctx:{ctx_pct}%[/]"
        mode_badge = self._mode_badge_markup()
        roadmap_seg = ""
        if self.tasks:
            done_r = sum(1 for t in self.tasks if t.get("status") == "done")
            roadmap_seg = f"[dim] · roadmap:{done_r}/{len(self.tasks)}[/]"
        img_seg = ""
        if self.pending_images:
            n_img = len(self.pending_images)
            img_seg = f" [bold {self.colors['ok']}]· {n_img} image{'s' if n_img != 1 else ''} attached[/]"
        scroll_seg = f"[{self.colors['warn']}] · ↑{self.scroll_offset}L[/]" if (getattr(self.config, "sticky_topbar", False) and self.scroll_offset > 0) else ""
        if is_oc_style:
            em = self.config.execution_mode.lower()
            bar_c = self.colors["warn"] if em == "plan" else (self.colors["grad_end"] if em == "auto" else self.colors["accent"])
            think_s = f" · {self.config.thinking_level}" if self.config.thinking_level != "off" else ""
            meta_t = Text.from_markup(
                f"[{bar_c}]┃[/] {mode_badge}  [bold]{self.config.model}[/] [dim]{self.config.provider}{think_s}[/]{img_seg}"
            )
            meta_t.truncate(row_w, overflow="ellipsis")
            meta_line = self._render_single_line_ansi(meta_t, row_w)
            left_s = f"[dim]{cwd_short}{git_seg} · [/]{ctx_badge}{roadmap_seg}{scroll_seg}"
            right_s = "[dim]tab agents  shift+tab mode  ctrl+p commands[/]"
            lt = Text.from_markup(left_s)
            rt = Text.from_markup(right_s)
            if lt.cell_len + rt.cell_len + 2 <= row_w:
                gap = " " * (row_w - lt.cell_len - rt.cell_len)
                status_text = Text.from_markup(f"{left_s}{gap}{right_s}")
            else:
                status_text = Text.from_markup(f"{left_s}  {right_s}")
            status_text.truncate(row_w, overflow="ellipsis")
            status_line = self._render_single_line_ansi(status_text, row_w)
            composer_prefix_rows = [rule_line]
            composer_suffix_rows = [meta_line, status_line]
        else:
            status_text = Text.from_markup(
                f"{mode_badge}[dim] · {cwd_short}{git_seg} · [/]{ctx_badge}{roadmap_seg}{img_seg}{scroll_seg}[dim] · Shift+Tab mode · / commands · Esc interrupt[/]"
            )
            status_text.truncate(row_w, overflow="ellipsis")
            status_line = self._render_single_line_ansi(status_text, row_w)
            composer_prefix_rows = [rule_line, status_line]
            composer_suffix_rows = []

        # 4. Live multi-step checklist, spinners/progress bars, and streaming preview above divider
        above_budget = max(0, max_zone_rows - (2 + len(input_lines) + len(ac_lines)))
        has_active_tasks = bool(self.tasks) and (
            not self._tasks_finalized
            and (
                bool(self._active_spinners)
                or any(t.get("status") in ("in_progress", "pending") for t in self.tasks)
            )
        )
        sp_rendered: List[str] = []
        if has_active_tasks and above_budget > 0:
            for cl_t in self._format_step_checklist_lines(max_width=row_w)[:above_budget]:
                cl_t.truncate(row_w, overflow="crop")
                sp_rendered.append(self._render_single_line_ansi(cl_t, row_w))
        rem_sp_budget = max(0, above_budget - len(sp_rendered))
        for sp_t in self._format_spinner_lines(hide_plain_thinking=has_active_tasks)[:rem_sp_budget]:
            sp_t.truncate(row_w, overflow="crop")
            sp_rendered.append(self._render_single_line_ansi(sp_t, row_w))

        stream_rendered: List[str] = []
        stream_budget = max(0, above_budget - len(sp_rendered))
        if include_stream and self._streaming_block is not None and stream_budget > 0:
            temp_console = Console(width=row_w, force_terminal=True, color_system=self.console.color_system, theme=self._rich_theme())
            with temp_console.capture() as cap:
                temp_console.print(self._streaming_block)
            s_raw = cap.get().replace("\r\n", "\n").splitlines()
            s_clean: List[str] = []
            for sl in s_raw:
                t = Text.from_ansi(sl)
                t.truncate(row_w, overflow="crop")
                s_clean.append(self._render_single_line_ansi(t, row_w))
            if len(s_clean) > stream_budget:
                if stream_budget >= 2:
                    hidden = len(s_clean) - (stream_budget - 1)
                    note = Text(
                        f"… streaming ({hidden} earlier lines; full response commits on completion) …",
                        style="dim",
                    )
                    note.truncate(row_w, overflow="ellipsis")
                    stream_rendered = [self._render_single_line_ansi(note, row_w)] + s_clean[-(stream_budget - 1):]
                else:
                    stream_rendered = s_clean[-1:]
            else:
                stream_rendered = s_clean

        zone_lines = stream_rendered + sp_rendered + composer_prefix_rows + input_lines + composer_suffix_rows + ac_lines
        if use_sidebar:
            side_lines = self._render_sidebar_lines(side_w, len(zone_lines))
            sep = self._render_single_line_ansi(Text(" │ ", style=self._border_color()), 3)
            combined_zone: List[str] = []
            for z_ln, s_ln in zip(zone_lines, side_lines):
                zt = Text.from_ansi(z_ln)
                zt.truncate(main_w, overflow="crop")
                pad = max(0, main_w - zt.cell_len)
                combined_zone.append(f"{z_ln}{' ' * pad}{sep}{s_ln}")
            zone_lines = combined_zone
        cursor_row_in_zone = len(stream_rendered) + len(sp_rendered) + len(composer_prefix_rows) + in_cur_row
        cursor_col_1based = max(1, min(main_w, in_cur_col))
        return zone_lines, cursor_row_in_zone, cursor_col_1based

    def _erase_dynamic_zone_seq(self) -> str:
        if self._zone_total_rows <= 0:
            return ""
        up = f"\033[{self._zone_cursor_row}A" if self._zone_cursor_row > 0 else ""
        return f"{up}\r\033[J"

    def _render_item_lines_cached(self, item: Any, width: int) -> List[str]:
        snap = self._chat_item_snapshot(item)
        key = (id(item), width, self.config.theme, snap)
        cached = self._chat_line_cache.get(key)
        if cached is not None:
            return cached
        raw = self._render_item_to_ansi(item, width)
        lines = raw.split("\r\n")
        if lines and lines[-1] == "":
            lines.pop()
        if len(self._chat_line_cache) > 600:
            self._chat_line_cache.clear()
        self._chat_line_cache[key] = lines
        return lines

    def _scroll_step(self, direction: int, base: int = 1) -> int:
        now = time.monotonic()
        dt = now - self._last_scroll_ts
        if direction == self._last_scroll_dir and dt < 0.16:
            self._scroll_accel_level = min(8.0, self._scroll_accel_level + (1.4 if dt < 0.06 else 0.8))
        else:
            self._scroll_accel_level = 0.0
        self._last_scroll_ts = now
        self._last_scroll_dir = direction
        return base + int(self._scroll_accel_level * 1.5)

    def _format_user_chat_item(self, content: str) -> Any:
        if self.layout.get("header_style") == "opencode" or self.layout.get("chat_style") == "cli":
            ts = datetime.now().strftime("%I:%M %p").lstrip("0")
            bar_c = self.colors.get("user", self.colors["accent"])
            return Group(
                Text.assemble(("┃ ", f"bold {bar_c}"), (str(content), "bold")),
                Text.assemble(("┃ ", f"bold {bar_c}"), (ts, "dim")),
            )
        return Text.assemble(("▌ ", f"bold {self.colors['user']}"), (str(content), "bold"))

    def _render_empty_chat_welcome(self, chat_w: int, chat_h: int) -> List[str]:
        if chat_h < 3:
            return []
        muted = self._muted_color()
        pairs = [
            ("/help", "list slash commands", "@file", "attach workspace file"),
            ("/models", "switch model or provider", "Tab", "switch agent / workflow"),
            ("Shift+Tab", "toggle build / plan mode", "Ctrl+P", "open command palette"),
        ]
        guide_texts: List[Text] = []
        if chat_w >= 72:
            for k1, d1, k2, d2 in pairs:
                t = Text(no_wrap=True)
                t.append(f"{k1:<11}", style=f"bold {muted}")
                t.append(f"{d1:<28}", style="")
                t.append(f"{k2:<9}", style=f"bold {muted}")
                t.append(d2, style="")
                guide_texts.append(t)
        else:
            for k1, d1, k2, d2 in pairs:
                for k, d in ((k1, d1), (k2, d2)):
                    t = Text(no_wrap=True)
                    t.append(f"{k:<11}", style=f"bold {muted}")
                    t.append(d, style="")
                    guide_texts.append(t)

        block_w = max((gt.cell_len for gt in guide_texts), default=0)
        left_pad = " " * max(0, (chat_w - block_w) // 2)
        top_pad = max(0, (chat_h - len(guide_texts)) // 2)

        out: List[str] = [""] * top_pad
        for gt in guide_texts:
            if len(out) >= chat_h:
                break
            row = Text(left_pad, no_wrap=True)
            row.append_text(gt)
            row.truncate(chat_w, overflow="ellipsis")
            out.append(self._render_single_line_ansi(row, chat_w))
        return out

    def render_prompt_view(self, current_input: str = "", cursor: int = 0, force_full: bool = False) -> None:
        sticky = bool(getattr(self.config, "sticky_topbar", False))
        if self._in_alt_screen and not sticky:
            return
        if not current_input and getattr(self, "_live_buf", ""):
            current_input = self._live_buf
            cursor = getattr(self, "_live_cursor", len(current_input))

        width = max(20, self.console.width)
        height = max(8, self.console.height)

        if sticky:
            use_sidebar = bool(getattr(self.config, "show_sidebar", True)) and width >= 100
            side_w = min(34, max(26, width // 4)) if use_sidebar else 0
            main_w = (width - side_w - 3) if use_sidebar else width
            chat_w = max(20, main_w - 1)

            zone_lines, cursor_row_in_zone, cursor_col = self._build_dynamic_zone(
                current_input, cursor, main_w, height, include_stream=False, with_sidebar=False
            )
            hdr_lines = self._render_header_to_ansi(width).rstrip("\r\n").split("\r\n")
            chat_h = max(1, height - len(hdr_lines) - len(zone_lines))
            all_chat_lines: List[str] = []
            if not self.chat_items and self._streaming_block is None:
                all_chat_lines.extend(self._render_empty_chat_welcome(chat_w, chat_h))
            else:
                for item in self.chat_items:
                    all_chat_lines.extend(self._render_item_lines_cached(item, chat_w))
                if self._streaming_block is not None:
                    stream_raw = self._render_item_to_ansi(self._streaming_block, chat_w)
                    stream_lines = stream_raw.split("\r\n")
                    if stream_lines and stream_lines[-1] == "":
                        stream_lines.pop()
                    all_chat_lines.extend(stream_lines)

            max_scroll = max(0, len(all_chat_lines) - chat_h)
            self.scroll_offset = max(0, min(self.scroll_offset, max_scroll))
            self._last_max_scroll = max_scroll
            self._last_chat_h = chat_h
            end_idx = len(all_chat_lines) - self.scroll_offset
            start_idx = max(0, end_idx - chat_h)
            vis_chat = all_chat_lines[start_idx:end_idx]
            if len(vis_chat) < chat_h:
                vis_chat = vis_chat + ([""] * (chat_h - len(vis_chat)))

            body_lines = vis_chat + zone_lines
            if use_sidebar:
                side_lines = self._render_sidebar_lines(side_w, len(body_lines))
                sep_track = self._render_single_line_ansi(Text(" │ ", style=self._border_color()), 3)
                sep_thumb = self._render_single_line_ansi(Text(" ┃ ", style=self.colors["accent"]), 3)
                thumb_start = -1
                thumb_end = -1
                if max_scroll > 0 and len(all_chat_lines) > 0:
                    thumb_h = max(1, int(round((chat_h / len(all_chat_lines)) * chat_h)))
                    ratio = 1.0 - (self.scroll_offset / max_scroll)
                    thumb_start = int(round(ratio * max(0, chat_h - thumb_h)))
                    thumb_end = thumb_start + thumb_h
                combined_body: List[str] = []
                for row_idx, (b_ln, s_ln) in enumerate(zip(body_lines, side_lines)):
                    bt = Text.from_ansi(b_ln)
                    if bt.cell_len > main_w:
                        bt.truncate(main_w, overflow="crop")
                        b_ln = self._render_single_line_ansi(bt, main_w)
                    pad = max(0, main_w - bt.cell_len)
                    sep = sep_thumb if (thumb_start <= row_idx < thumb_end) else sep_track
                    combined_body.append(f"{b_ln}{' ' * pad}{sep}{s_ln}")
                body_lines = combined_body

            frame_lines = hdr_lines + body_lines
            frame_lines = frame_lines[:height]
            cur_row_1based = max(1, min(height, len(hdr_lines) + len(vis_chat) + cursor_row_in_zone + 1))
            out = (
                "\033[?2026h\033[?25l\033[H"
                + "\033[K\r\n".join(frame_lines)
                + "\033[K\033[J"
                + f"\033[{cur_row_1based};{cursor_col}H\033[?25h\033[?2026l"
            )
            _write_stdout_all(out)
            self._committed_chat_count = len(self.chat_items)
            self._prompt_screen_initialized = True
            self._prompt_needs_full_redraw = False
            self._last_prompt_width = width
            return

        zone_lines, cursor_row_in_zone, cursor_col = self._build_dynamic_zone(
            current_input, cursor, width, height
        )

        header_sig = self._prompt_header_signature(width)

        committed_mutated = (
            self._committed_chat_count > 0
            and self._committed_chat_count <= len(self.chat_items)
            and self._chat_item_snapshot(self.chat_items[self._committed_chat_count - 1]) != self._committed_last_snapshot
        )
        needs_full = (
            force_full
            or self._prompt_needs_full_redraw
            or not self._prompt_screen_initialized
            or width != self._last_prompt_width
            or header_sig != self._prompt_header_sig
            or len(self.chat_items) < self._committed_chat_count
            or committed_mutated
        )

        parts: List[str] = ["\033[?2026h\033[?25l"]
        if needs_full:
            # Clear visible display + scrollback buffer so everything before Thule stays hidden,
            # then emit header + all committed chat items into the terminal's native scrollback.
            parts.append("\033[H\033[2J\033[3J")
            parts.append(self._render_header_to_ansi(width))
            for item in self.chat_items:
                parts.append(self._render_item_to_ansi(item, width))
            self._committed_chat_count = len(self.chat_items)
            self._committed_last_snapshot = (
                self._chat_item_snapshot(self.chat_items[-1]) if self.chat_items else None
            )
            self._prompt_header_sig = header_sig
            self._last_prompt_width = width
            self._prompt_screen_initialized = True
            self._prompt_needs_full_redraw = False
        else:
            parts.append(self._erase_dynamic_zone_seq())
            if len(self.chat_items) > self._committed_chat_count:
                for item in self.chat_items[self._committed_chat_count:]:
                    parts.append(self._render_item_to_ansi(item, width))
                self._committed_chat_count = len(self.chat_items)
                self._committed_last_snapshot = (
                    self._chat_item_snapshot(self.chat_items[-1]) if self.chat_items else None
                )

        parts.append("\033[K\r\n".join(zone_lines))
        parts.append("\033[K\033[J")
        up = (len(zone_lines) - 1) - cursor_row_in_zone
        if up > 0:
            parts.append(f"\033[{up}A")
        parts.append(f"\033[{cursor_col}G\033[?25h\033[?2026l")

        self._zone_cursor_row = cursor_row_in_zone
        self._zone_total_rows = len(zone_lines)
        _write_stdout_all("".join(parts))

    def _update_input(self, prev_buf: str, new_buf: str, cursor: int) -> None:
        self.render_prompt_view(new_buf, cursor)


    def run_prompt_tab(self) -> None:
        buf = ""
        cursor = 0
        hist_idx = len(self.prompt_history)
        saved_draft = ""
        self._enter_main_screen()
        self.render_prompt_view(buf, cursor)

        while self.active_tab == "prompt":
            key = read_key()
            if not key:
                continue
            if key == "RESIZE":
                self.render_prompt_view(buf, cursor, force_full=True)
                continue
            prev_buf = buf
            if key == "LEFT":
                if buf == "":
                    self.switch_tab(-1)
                    return
                if cursor > 0:
                    cursor -= 1
                    self._redraw_input_line(buf, cursor)
            elif key == "RIGHT":
                if buf == "":
                    self.switch_tab(1)
                    return
                if cursor == len(buf) and self._slash_prediction(buf):
                    buf += self._slash_prediction(buf)
                    cursor = len(buf)
                    self._update_input(prev_buf, buf, cursor)
                elif cursor < len(buf):
                    cursor += 1
                    self._redraw_input_line(buf, cursor)
            elif key == "HOME" or key == "CTRL_A":
                cursor = 0
                self._redraw_input_line(buf, cursor)
            elif key == "END" or key == "CTRL_E":
                cursor = len(buf)
                self._redraw_input_line(buf, cursor)
            elif key == "CTRL_U":
                buf = buf[cursor:]
                cursor = 0
                self._update_input(prev_buf, buf, cursor)
            elif key == "CTRL_K":
                buf = buf[:cursor]
                self._update_input(prev_buf, buf, cursor)
            elif key == "CTRL_W":
                left = buf[:cursor].rstrip()
                cut = left.rfind(" ") + 1
                buf = buf[:cut] + buf[cursor:]
                cursor = cut
                self._update_input(prev_buf, buf, cursor)
            elif key in ("WHEEL_UP", "WHEEL_DOWN", "PGUP", "PGDN"):
                if getattr(self.config, "sticky_topbar", False):
                    max_sc = getattr(self, "_last_max_scroll", 100000)
                    page_step = max(4, getattr(self, "_last_chat_h", 12) - 2)
                    if key == "WHEEL_UP":
                        self.scroll_offset = min(max_sc, self.scroll_offset + self._scroll_step(1, base=1))
                    elif key == "WHEEL_DOWN":
                        self.scroll_offset = max(0, self.scroll_offset - self._scroll_step(-1, base=1))
                    elif key == "PGUP":
                        self.scroll_offset = min(max_sc, self.scroll_offset + page_step)
                    elif key == "PGDN":
                        self.scroll_offset = max(0, self.scroll_offset - page_step)
                    self.render_prompt_view(buf, cursor)
                continue
            elif key.startswith("MOUSE_CLICK:") and getattr(self.config, "sticky_topbar", False):
                parts_m = key.split(":")
                if len(parts_m) == 4 and parts_m[1] == "0":
                    act = self._handle_global_mouse_click(int(parts_m[2]), int(parts_m[3]))
                    if act and act.startswith("TAB:"):
                        return
                continue
            elif key == "UP":
                if self.prompt_history and hist_idx > 0:
                    if hist_idx == len(self.prompt_history):
                        saved_draft = buf
                    hist_idx -= 1
                    buf = self.prompt_history[hist_idx]
                    cursor = len(buf)
                    self._update_input(prev_buf, buf, cursor)
            elif key == "DOWN":
                if hist_idx < len(self.prompt_history):
                    hist_idx += 1
                    buf = saved_draft if hist_idx == len(self.prompt_history) else self.prompt_history[hist_idx]
                    cursor = len(buf)
                    self._update_input(prev_buf, buf, cursor)
            elif key == "SHIFT_TAB":
                nxt = self._cycle_execution_mode()
                self.chat_items.append(f"[{self.colors['ok']}]Switched to {nxt.upper()} mode[/]")
                self.render_prompt_view(buf, cursor)
            elif key == "CTRL_X":
                chord = read_key()
                chord_map = {
                    "n": "/new",
                    "l": "/sessions",
                    "c": "/compact",
                    "u": "/undo",
                    "r": "/redo",
                    "m": "/models",
                    "t": "/theme",
                    "e": "/editor",
                    "a": "/artifacts",
                    "x": "/export",
                    "d": "/diff",
                    "g": "/git",
                    "y": "/copy",
                }
                if chord in chord_map:
                    self.handle_slash_command(chord_map[chord])
                    self.render_prompt_view(buf, cursor)
            elif key == "TAB":
                pred = self._slash_prediction(buf)
                f_hits = self._at_file_matches(buf)
                if pred:
                    buf += pred
                    cursor = len(buf)
                    self._update_input(prev_buf, buf, cursor)
                elif f_hits:
                    buf = re.sub(r"@([a-zA-Z0-9_./-]*)$", f"@{f_hits[0]} ", buf)
                    cursor = len(buf)
                    self._update_input(prev_buf, buf, cursor)
                else:
                    self.quick_select_agent_or_workflow()
                    self.render_prompt_view(buf, cursor)
            elif key == "CTRL_O":
                for item in reversed(self.chat_items):
                    if isinstance(item, dict) and item.get("_tool_activity") and any(bool(d) for _, _, d in item.get("items", [])):
                        item["expanded"] = not bool(item.get("expanded"))
                        self._prompt_needs_full_redraw = True
                        self.render_prompt_view(buf, cursor)
                        break
            elif key == "CTRL_Y":
                self.copy_last_response()
                self.render_prompt_view(buf, cursor)
            elif key == "CTRL_G":
                draft = self.open_external_editor(initial_text=buf)
                if draft:
                    buf = draft
                    cursor = len(buf)
                self.render_prompt_view(buf, cursor)
            elif key in ("SHIFT_ENTER", "ALT_ENTER"):
                buf = buf[:cursor] + "\n" + buf[cursor:]
                cursor += 1
                self._update_input(prev_buf, buf, cursor)
            elif key == "CTRL_B":
                self.config.show_sidebar = not getattr(self.config, "show_sidebar", True)
                self.config.save()
                self.render_prompt_view(buf, cursor)
            elif key == "CTRL_P":
                chosen = self.open_command_palette()
                if chosen:
                    self.handle_slash_command(chosen)
                self.render_prompt_view(buf, cursor)
            elif key == "ENTER":
                text = buf.strip()
                matches = self._slash_matches(text)
                if len(matches) == 1:
                    text = matches[0][0]
                buf = ""
                cursor = 0
                self.scroll_offset = 0
                if not text and not self.pending_images:
                    self.render_prompt_view(buf, cursor)
                    continue

                if text and (not self.prompt_history or self.prompt_history[-1] != text):
                    self.prompt_history.append(text)
                hist_idx = len(self.prompt_history)

                if text.startswith("!") and len(text) > 1:
                    sh_cmd = text[1:].strip()
                    out = asyncio.run(self.execute_shell(sh_cmd))
                    self.chat_items.append(f"[{self.colors['ok']}]! {sh_cmd}[/]\n[dim]{out[:1800]}[/]")
                    self.messages.append({"role": "user", "content": f"Ran shell command `{sh_cmd}`:\n```\n{out[:4000]}\n```"})
                    self.save_session()
                    self.render_prompt_view(buf, cursor)
                    continue

                if text.startswith("/") and self.handle_slash_command(text):
                    self.render_prompt_view(buf, cursor)
                    continue

                if self.chat_items:
                    self.chat_items.append(self._rule())
                queued_badge = ""
                if self.pending_images:
                    names_s = ", ".join(self.pending_image_names[:3])
                    if len(self.pending_image_names) > 3:
                        names_s += f" +{len(self.pending_image_names) - 3}"
                    queued_badge = f" [{len(self.pending_images)} image(s): {names_s}]" if names_s else f" [{len(self.pending_images)} image(s)]"
                display_prompt = (text + queued_badge).strip()
                self.chat_items.append(self._format_user_chat_item(display_prompt))
                self.render_prompt_view("", 0)
                asyncio.run(self._run_prompt_interruptible(text))
                self.save_session()
                buf = getattr(self, "_live_buf", "")
                cursor = getattr(self, "_live_cursor", len(buf))
                self._live_buf = ""
                self._live_cursor = 0
                self.render_prompt_view(buf, cursor)
            elif key == "BACKSPACE":
                if cursor > 0:
                    buf = buf[: cursor - 1] + buf[cursor:]
                    cursor -= 1
                    if not _has_pending_key_input():
                        self._update_input(prev_buf, buf, cursor)
            elif key == "DEL":
                if cursor < len(buf):
                    buf = buf[:cursor] + buf[cursor + 1 :]
                    if not _has_pending_key_input():
                        self._update_input(prev_buf, buf, cursor)
            elif key.startswith("PASTE_IMG:"):
                raw_paths = [Path(ln.strip()) for ln in key[10:].splitlines() if ln.strip()]
                attached_any = False
                for img_p in raw_paths:
                    if self._attach_image_file(img_p, source_label="clipboard"):
                        attached_any = True
                if attached_any:
                    self.render_prompt_view(buf, cursor)
                continue
            elif key.startswith("PASTE:"):
                clip_txt = key[6:].replace("\r\n", "\n").replace("\r", "\n")
                pasted_imgs = _extract_image_paths_from_text(clip_txt)
                if pasted_imgs:
                    for img_p in pasted_imgs:
                        self._attach_image_file(img_p, source_label="pasted")
                    self.render_prompt_view(buf, cursor)
                    continue
                buf = buf[:cursor] + clip_txt + buf[cursor:]
                cursor += len(clip_txt)
                if not _has_pending_key_input():
                    self._update_input(prev_buf, buf, cursor)
            elif len(key) == 1 and key.isprintable():
                buf = buf[:cursor] + key + buf[cursor:]
                cursor += 1
                if not _has_pending_key_input():
                    self._update_input(prev_buf, buf, cursor)

    # --------------------------------------------------------------------------
    # 4. SYSTEM PROMPT & @FILE / @SKILL CONTEXT COMPOSITION
    # --------------------------------------------------------------------------
    def build_system_prompt(self, agent: AgentDef, inline_skills: List[str]) -> str:
        all_skills = load_skills()
        combined_skill_names: List[str] = []
        for s in agent.skills + self.config.active_skills + inline_skills:
            if s in all_skills and s not in combined_skill_names:
                combined_skill_names.append(s)

        prov_eff, _, _, mod_eff = self.resolve_endpoint(agent)
        eff_web_mode, _ = self._effective_web_search_policy(prov_eff, mod_eff)
        today_str = datetime.now().strftime("%Y-%m-%d")

        if eff_web_mode == "off":
            web_tools_line = ""
            web_policy_block = ""
        else:
            approval_note = " (requires user approval for this model)" if eff_web_mode == "ask" else " (automatic)"
            web_tools_line = f", `web_search`{approval_note}, and `web_fetch`{approval_note}"
            eagerness = (self.config.web_search_eagerness or "high").strip().lower()
            if eagerness == "high":
                web_policy_block = (
                    "\n--- PROACTIVE WEB RESEARCH POLICY (HIGH) ---\n"
                    f"- Today's date is {today_str}. Your training knowledge may be outdated.\n"
                    "- Use `web_search` PROACTIVELY and OFTEN before answering whenever a request involves:\n"
                    "  * recent events, releases, changelogs, pricing, news, or anything from 2024 onward,\n"
                    "  * library/framework APIs, package versions, CLI flags, config schemas, or documentation,\n"
                    "  * error messages, stack traces, CVEs, bugs, or troubleshooting,\n"
                    "  * factual claims, benchmarks, specs, or comparisons you are not 100% certain about.\n"
                    "- When `web_search` returns a relevant documentation or reference URL, call `web_fetch` to read "
                    "the actual page content instead of guessing from short snippets.\n"
                    "- Prefer verifying with a quick `web_search` over speculating from memory."
                )
            elif eagerness == "medium":
                web_policy_block = (
                    "\n--- WEB RESEARCH POLICY (MEDIUM) ---\n"
                    f"- Today's date is {today_str}. Use `web_search` when up-to-date facts, docs, package versions, "
                    "or verification are needed, and use `web_fetch` to inspect authoritative pages returned by search."
                )
            else:
                web_policy_block = (
                    "\n--- WEB RESEARCH POLICY (LOW) ---\n"
                    f"- Today's date is {today_str}. Use `web_search` and `web_fetch` when explicitly asked or when "
                    "current external documentation is strictly necessary."
                )

        parts = [
            agent.system_prompt,
            f"\nCurrent date: {today_str}",
            f"Workspace root: {Path.cwd()}",
            (
                "\n--- WORKSPACE & TOOL RULES ---\n"
                "- You have direct access to workspace and web tools: `list_files`, `search_files`, `read_file`, `view_image`, "
                f"`edit_file`, `write_file`, `run_shell_command`{web_tools_line}.\n"
                "- Always invoke tools via structured tool/function calls — NEVER write bare tool names like `web_search some query` as plain text output.\n"
                "- NEVER ask the user to paste or provide project files or code. Read files directly with `read_file`.\n"
                "- To visually inspect an image file or images inside a folder/directory, call `view_image(path='...')` (or `read_file` on an image file). You can pass a folder path to `view_image` to view multiple images in that folder directly.\n"
                "- Do not repeatedly call `list_files` on the same directory once you have the file list; "
                "read the relevant files and deliver a concrete, thorough answer.\n"
                "- You may invoke `run_shell_command` to run tests, linters, builds, or git commands; "
                "every shell command is presented to the user for manual acceptance before execution.\n"
                "- Use `create_artifact` to save structured Markdown plans, code reviews, or architecture docs.\n"
                "- MULTI-STEP CHECKLIST (`manage_tasks`): Whenever a user request requires 3 or more distinct steps (multi-file edits, staged builds, research + implementation + verification), call `manage_tasks` at the start with the full ordered list of concise imperative steps (2-6 words each, marking step 1 `in_progress` and the rest `pending`). Update `manage_tasks` each time a step finishes (`done` -> next `in_progress`), and mark all steps `done` before your final reply. Use `delegate_subagent` for isolated sub-investigations.\n"
                "- CONTEXT MANAGEMENT: Your live context window usage is shown in `[Runtime Context Usage: ...]` at the end of the system prompt (and you can inspect a detailed breakdown with `get_context_usage`). You may call `compact_context` (equivalent to `/compact`) whenever context usage is getting high or you want to summarize older turns and free up space.\n"
                "- Use `get_documentation` and `get_skill` whenever you need to check Thule specs, guidelines, or domain skills during a task.\n"
                "- When asked to generate or create an agent, workflow, theme, plugin, or skill, consult Thule documentation (via `get_documentation` or reading `docs/`) and use `create_agent`, `create_workflow`, `create_theme`, `create_plugin`, or `create_skill` (which creates Claude-compatible `SKILL.md` packages). Always adhere strictly to the schema, lifecycle, and best practices.\n"
                "- PLUGIN SDK: Plugins are Python files in `~/.local_ai_cli/Plugins/<name>.py` (or `<name>/plugin.py` packages) defining `PLUGIN_META = {\"name\": ..., \"version\": \"0.1.0\", \"author\": ..., \"description\": ...}` "
                "and `def register(api):` which supports `api.register_tool(..., halts_generation=False)`, `api.register_setting(...)`, `api.register_command(...)`, "
                "`api.register_hook(...)`, `api.register_tab(...)`, `api.register_workflow_step_type(...)`, `api.register_workflow_condition(...)`, `api.register_workflow_hook(...)`, and `api.register_workflow(...)`."
            ),
        ]
        if web_policy_block:
            parts.append(web_policy_block)
        if self.config.execution_mode == "auto":
            eff_mode = self._effective_execution_mode()
            parts.append(
                f"\n--- AUTO MODE ACTIVE (current sub-mode: {eff_mode.upper()}) ---\n"
                "You are in AUTO execution mode, which switches between 'plan' (read-only analysis/planning), "
                "'build' (file edits and shell commands), and 'default' (balanced). "
                "Call `set_execution_mode(mode='plan'|'build'|'default', reason='...')` whenever the task "
                "requires switching between planning and building."
            )
        if self._effective_execution_mode() == "plan":
            parts.append(
                "\n--- PLAN MODE ACTIVE (READ-ONLY) ---\n"
                "You are currently in PLAN mode. File edits, file writes, and shell commands are disabled. "
                "Inspect the codebase thoroughly with `list_files`, `search_files`, and `read_file`, then save "
                "a detailed implementation plan artifact via `create_artifact`."
            )
        seen_docs: set[Path] = set()
        cur_dir = Path.cwd().resolve()
        home_dir = Path.home().resolve()
        walk_dirs: List[Path] = []
        while True:
            walk_dirs.append(cur_dir)
            if (cur_dir / ".git").exists() or cur_dir == home_dir or cur_dir.parent == cur_dir:
                break
            cur_dir = cur_dir.parent
        if GLOBAL_MEMORY_FILE.is_file():
            try:
                gmem = GLOBAL_MEMORY_FILE.read_text()[:4000].strip()
                if gmem:
                    parts.append(f"\n--- GLOBAL USER MEMORY ({GLOBAL_MEMORY_FILE}) ---\n{gmem}")
            except Exception:
                pass
        for d in reversed(walk_dirs):
            for candidate in (d / "THULE.md", d / ".thule" / "instructions.md", d / "AGENTS.md"):
                if candidate.is_file():
                    rp = candidate.resolve()
                    if rp not in seen_docs:
                        seen_docs.add(rp)
                        try:
                            rel_lbl = candidate.relative_to(Path.cwd().resolve()) if Path.cwd().resolve() in candidate.parents else candidate
                            parts.append(f"\n--- PROJECT INSTRUCTIONS ({rel_lbl}) ---\n{candidate.read_text()[:4000]}")
                        except Exception:
                            pass

        if combined_skill_names:
            parts.append("\n--- ACTIVE SKILLS ---")
            for sname in combined_skill_names:
                sk = all_skills[sname]
                rendered_sk = render_skill_body(sk, session_id=self.session_id, allow_shell=self.config.auto_approve)
                base_note = f"\nSkill base directory: {sk.base_dir}" if sk.base_dir else ""
                res_note = (
                    f"\nAvailable resources (via `get_skill_resource` or `read_file` relative to base dir): {', '.join(sk.resources[:30])}"
                    if sk.resources
                    else ""
                )
                tools_note = f"\nAllowed tools: {', '.join(sk.allowed_tools)}" if sk.allowed_tools else ""
                parts.append(f"\n[{sk.name}] ({sk.path}){base_note}{tools_note}\n{rendered_sk}{res_note}")
        if self.config.auto_docs_skills:
            catalog = [
                s for s in sorted(all_skills.values(), key=lambda x: (0 if x.scope == "project" else 1, x.name))
                if not s.disable_model_invocation and s.name not in combined_skill_names
            ]
            # Progressive disclosure catalog (Claude Code / Antigravity style, ~16KB budget)
            cat_entries: List[str] = []
            cat_chars = 0
            for s in catalog:
                line = f"- {s.name} ({s.path}): {s.full_trigger_description}"
                if cat_chars + len(line) > 16000 and cat_entries:
                    cat_entries.append(f"- ... ({len(catalog) - len(cat_entries)} more skills; call `get_skill(name='list')` to inspect all)")
                    break
                cat_entries.append(line)
                cat_chars += len(line) + 1
            catalog_lines = "\n".join(cat_entries) if cat_entries else "- (no additional skills)"
            parts.append(
                "\n<skills>\n"
                "If a skill below seems relevant to the current task, you MUST load its full instructions via "
                "`get_skill(name='<slug>')` (or read its SKILL.md directly with `read_file`) BEFORE proceeding. "
                "Supporting files inside a skill folder can be read with `get_skill_resource(skill_name, resource_path)`.\n\n"
                "Available skills:\n"
                f"{catalog_lines}\n"
                "</skills>\n"
                "- Call `get_documentation(topic=...)` for Thule specs: agents, themes, workflows, plugins, hooks, commands, skills, configuration."
            )
        plugin_additions = PLUGIN_REGISTRY.get_prompt_additions(agent, inline_skills, self)
        if plugin_additions:
            parts.append("\n--- PLUGIN CONTEXT ---\n" + "\n\n".join(plugin_additions))
        t_lvl = (getattr(self.config, "thinking_level", "medium") or "medium").lower()
        if t_lvl == "off":
            parts.append("\nReasoning depth: OFF — respond directly and concisely without internal deliberation.")
        elif t_lvl == "low":
            parts.append("\nReasoning depth: LOW — perform brief verification only before answering.")
        elif t_lvl == "high":
            parts.append("\nReasoning depth: HIGH — think thoroughly step-by-step, verify edge cases, and validate invariants before acting.")
        return "\n".join(parts)

    def _attach_image_file(
        self,
        img_path: Path,
        source_label: str = "image",
        announce: bool = True,
    ) -> bool:
        block, meta, err = _load_image_for_vision(img_path)
        if err or block is None:
            if announce:
                self.chat_items.append(f"[{self.colors['err']}]{markup_escape(err or 'Failed to attach image')}[/]")
            return False
        self.pending_images.append(block)
        self.pending_image_names.append(img_path.name)
        if announce:
            dims = f"{meta['width']}x{meta['height']}, " if meta.get("width") and meta.get("height") else ""
            kb = max(1, int(meta.get("bytes", 0) // 1024))
            self.chat_items.append(
                f"[{self.colors['ok']}]Attached {source_label}: {markup_escape(img_path.name)} "
                f"({dims}{kb} KB) — {len(self.pending_images)} queued for next prompt[/]"
            )
        return True

    def resolve_mentions(self, text: str) -> tuple[str, List[str], List[Dict[str, Any]]]:
        available_skills = load_skills()
        found_skills: List[str] = []
        attached_files: List[str] = []
        attached_images: List[Dict[str, Any]] = []

        for raw_tok in re.findall(r"@([~a-zA-Z0-9_./#-]+)", text):
            line_range = None
            token = raw_tok
            if "#" in raw_tok:
                token, rng = raw_tok.split("#", 1)
                m_rng = re.match(r"^(\d+)(?:-(\d+))?$", rng)
                if m_rng:
                    s_ln = int(m_rng.group(1))
                    e_ln = int(m_rng.group(2) or s_ln)
                    line_range = (s_ln, e_ln)
            if token in available_skills and token not in found_skills:
                found_skills.append(token)
                continue
            candidate = Path(token).expanduser().resolve() if token.startswith(("/", "~")) else (Path.cwd() / token).resolve()
            if not candidate.is_file() and not candidate.is_dir():
                for hit in Path.cwd().rglob(f"*{Path(token).name}*"):
                    if hit.is_file() and ".git" not in hit.parts and "node_modules" not in hit.parts:
                        candidate = hit
                        token = str(hit.relative_to(Path.cwd()))
                        break
            if candidate.is_file() and _is_image_file(candidate):
                block, meta, err = _load_image_for_vision(candidate)
                if block is not None:
                    attached_images.append(block)
                    dims = f" ({meta['width']}x{meta['height']})" if meta.get("width") else ""
                    self.chat_items.append(f"[dim]attached image @{candidate.name}{dims}[/]")
                elif err:
                    self.chat_items.append(f"[{self.colors['warn']}]{markup_escape(err)}[/]")
                continue
            if candidate.is_file() and candidate.stat().st_size < 180_000:
                try:
                    lines = candidate.read_text(errors="replace").splitlines()
                    if line_range:
                        s_ln = max(1, line_range[0])
                        e_ln = min(len(lines), line_range[1])
                        slice_txt = "\n".join(f"{i:>4} | {lines[i-1]}" for i in range(s_ln, e_ln + 1))
                        attached_files.append(f"--- Attached File: {token} (lines {s_ln}-{e_ln}) ---\n{slice_txt}")
                        self.chat_items.append(f"[dim]attached @{token}#{s_ln}-{e_ln}[/]")
                    else:
                        content = "\n".join(lines)
                        attached_files.append(f"--- Attached File: {token} ---\n{content}")
                        self.chat_items.append(f"[dim]attached @{token} ({len(lines)} lines)[/]")
                except Exception:
                    pass

        # Path-scoped skill activation (Claude Code `paths:` frontmatter)
        path_tokens = set(re.findall(r"@([a-zA-Z0-9_./-]+)", text))
        path_tokens.update(re.findall(r"(?:^|[\s`'\"(])([a-zA-Z0-9_./-]+\.[a-zA-Z0-9]{1,8})(?:$|[\s`'\"),:;])", text))
        if path_tokens:
            for s_slug, s_def in available_skills.items():
                if s_def.paths_glob and not s_def.disable_model_invocation and s_slug not in found_skills:
                    for p_tok in path_tokens:
                        if any(fnmatch.fnmatch(p_tok, pat) or fnmatch.fnmatch(Path(p_tok).name, pat) for pat in s_def.paths_glob):
                            found_skills.append(s_slug)
                            break
        if attached_files:
            text = f"{text}\n\n" + "\n\n".join(attached_files)
        return text, found_skills, attached_images

    # --------------------------------------------------------------------------
    # 5. TOOL APPROVAL & EXECUTION (FILES, SEARCH, DIFFS, SHELL)
    # --------------------------------------------------------------------------
    def ask_approval(self, label: str, allow_key: str, force_manual: bool = False) -> str:
        if self.config.permission_mode == "yolo":
            return "auto"
        if not force_manual and (self.config.auto_approve or self.config.permission_mode == "auto-edit" or allow_key in self.config.always_allow):
            return "auto"

        options = (
            [
                "1. Accept & Run command (Enter / y)",
                "2. Deny command (Esc / n)",
            ]
            if force_manual
            else [
                "1. Allow once (Enter / y)",
                f'2. Always allow "{allow_key}" in this workspace',
                "3. Deny (Esc / n)",
            ]
        )

        self._pause_esc_watcher = True
        saved_spinners = list(getattr(self, "_active_spinners", []))
        if hasattr(self, "_active_spinners"):
            self._active_spinners.clear()
        self._ensure_sane_tty()
        idx = 0
        try:
            with self._alt_screen_overlay(enable_mouse=False):
                while True:
                    self._ensure_sane_tty()
                    sys.stdout.write("\033[H\033[J\033[?25l")
                    sys.stdout.flush()
                    self.render_header()
                    w = self.console.width
                    kind = "MANUAL COMMAND APPROVAL REQUIRED" if force_manual else "PERMISSION REQUESTED"
                    self.console.print(f"\n[bold {self.colors['warn']}]{kind}[/]")
                    self.console.print(f"[bold]{label}[/]\n")
                    for i, opt in enumerate(options):
                        if i == idx:
                            self.console.print(universal_gradient_text(f"> {opt}", self.colors, 0, w, bold=True))
                        else:
                            self.console.print(f"  {opt}")
                    self.console.print("\n[dim][Up/Down to move · Enter or 'y' to accept · Esc or 'n' to deny][/]")

                    key = read_key()
                    if key == "RESIZE":
                        continue
                    if key == "UP":
                        idx = (idx - 1) % len(options)
                    elif key == "DOWN":
                        idx = (idx + 1) % len(options)
                    elif key in ("y", "Y"):
                        return "once"
                    elif key in ("n", "N", "ESC"):
                        return "deny"
                    elif key == "ENTER":
                        if force_manual:
                            return "once" if idx == 0 else "deny"
                        if idx == 0:
                            return "once"
                        if idx == 1:
                            if allow_key not in self.config.always_allow:
                                self.config.always_allow.append(allow_key)
                                self.config.save()
                            return "always"
                        return "deny"
        finally:
            if hasattr(self, "_active_spinners"):
                self._active_spinners.extend(saved_spinners)
            self._pause_esc_watcher = False
            if getattr(self, "active_tab", "") == "prompt" and hasattr(self, "render_prompt_view"):
                self.render_prompt_view("", 0)

    def ask_hunk_approval(self, rel_path: str, old_text: str, new_text: str, label: str = "") -> Tuple[str, str]:
        if self.config.permission_mode == "yolo":
            return "auto", new_text
        if self.config.auto_approve or self.config.permission_mode == "auto-edit" or "edit_file" in self.config.always_allow:
            return "auto", new_text
        if old_text == new_text:
            return "auto", new_text

        old_lines = old_text.splitlines(keepends=True)
        new_lines = new_text.splitlines(keepends=True)
        sm = difflib.SequenceMatcher(None, old_lines, new_lines)
        groups = list(sm.get_grouped_opcodes(3))
        if len(groups) <= 1:
            dec = self.ask_approval(label or f"edit_file: {rel_path}", "edit_file")
            return dec, new_text

        options = [
            "1. Allow all hunks (Enter / y)",
            f"2. Review hunk-by-hunk ({len(groups)} hunks) (h)",
            '3. Always allow "edit_file" in this workspace',
            "4. Deny (Esc / n)",
        ]
        self._pause_esc_watcher = True
        saved_spinners = list(getattr(self, "_active_spinners", []))
        if hasattr(self, "_active_spinners"):
            self._active_spinners.clear()
        self._ensure_sane_tty()
        idx = 0
        choice = "deny"
        try:
            with self._alt_screen_overlay(enable_mouse=False):
                while True:
                    self._ensure_sane_tty()
                    sys.stdout.write("\033[H\033[J\033[?25l")
                    sys.stdout.flush()
                    self.render_header()
                    w = self.console.width
                    self.console.print(f"\n[bold {self.colors['warn']}]PERMISSION REQUESTED[/]")
                    self.console.print(f"[bold]{label or rel_path}[/]  [dim]({len(groups)} hunks)[/]\n")
                    for i, opt in enumerate(options):
                        if i == idx:
                            self.console.print(universal_gradient_text(f"> {opt}", self.colors, 0, w, bold=True))
                        else:
                            self.console.print(f"  {opt}")
                    self.console.print("\n[dim][Up/Down · Enter/y allow · h hunk-by-hunk · Esc/n deny][/]")
                    key = read_key()
                    if key == "RESIZE":
                        continue
                    if key == "UP":
                        idx = (idx - 1) % len(options)
                    elif key == "DOWN":
                        idx = (idx + 1) % len(options)
                    elif key in ("y", "Y"):
                        choice = "once"
                        break
                    elif key in ("h", "H"):
                        choice = "hunks"
                        break
                    elif key in ("n", "N", "ESC"):
                        choice = "deny"
                        break
                    elif key == "ENTER":
                        choice = ("once", "hunks", "always", "deny")[idx]
                        break

                if choice == "hunks":
                    accepted_groups: List[bool] = []
                    apply_rest = False
                    aborted = False
                    for h_i, grp in enumerate(groups, 1):
                        if apply_rest:
                            accepted_groups.append(True)
                            continue
                        i1 = grp[0][1]
                        i2 = grp[-1][2]
                        j1 = grp[0][3]
                        j2 = grp[-1][4]
                        h_old = "".join(old_lines[i1:i2])
                        h_new = "".join(new_lines[j1:j2])
                        while True:
                            self._ensure_sane_tty()
                            sys.stdout.write("\033[H\033[J\033[?25l")
                            sys.stdout.flush()
                            self.render_header()
                            self.console.print(self._render_diff_block(f"Hunk {h_i}/{len(groups)} · {rel_path}", h_old, h_new, max_rows=36))
                            self.console.print("\n[dim][y] apply hunk  [n] skip hunk  [a] apply remaining  [q/Esc] abort[/]")
                            hk = read_key()
                            if hk == "RESIZE":
                                continue
                            if hk in ("y", "Y", "ENTER"):
                                accepted_groups.append(True)
                                break
                            if hk in ("n", "N"):
                                accepted_groups.append(False)
                                break
                            if hk in ("a", "A"):
                                apply_rest = True
                                accepted_groups.append(True)
                                break
                            if hk in ("q", "Q", "ESC"):
                                aborted = True
                                break
                        if aborted:
                            return "deny", old_text
                    if not any(accepted_groups):
                        return "deny", old_text
                    rebuilt: List[str] = []
                    cur_old = 0
                    for grp, keep in zip(groups, accepted_groups):
                        g_i1 = grp[0][1]
                        g_i2 = grp[-1][2]
                        g_j1 = grp[0][3]
                        g_j2 = grp[-1][4]
                        rebuilt.extend(old_lines[cur_old:g_i1])
                        if keep:
                            rebuilt.extend(new_lines[g_j1:g_j2])
                        else:
                            rebuilt.extend(old_lines[g_i1:g_i2])
                        cur_old = g_i2
                    rebuilt.extend(old_lines[cur_old:])
                    return "once", "".join(rebuilt)
        finally:
            self._pause_esc_watcher = False
            if hasattr(self, "_active_spinners") and saved_spinners:
                self._active_spinners.extend(saved_spinners)
                self._render_active_spinners()
            self._invalidate_prompt_screen()

        if choice == "always":
            if "edit_file" not in self.config.always_allow:
                self.config.always_allow.append("edit_file")
                self.config.save()
        return choice, new_text


    @staticmethod
    def _truncate_head_tail(text: str, head_bytes: int = 4096, tail_bytes: int = 8192) -> str:
        raw = text.encode("utf-8", errors="replace")
        if len(raw) <= head_bytes + tail_bytes:
            return text
        omitted = len(raw) - (head_bytes + tail_bytes)
        return (
            raw[:head_bytes].decode("utf-8", errors="ignore")
            + f"\n\n[... {omitted:,} bytes truncated ...]\n\n"
            + raw[-tail_bytes:].decode("utf-8", errors="ignore")
        )

    def _resolve_workspace_path(self, rel: str, action: str = "access") -> tuple[Path, bool]:
        raw_p = Path(rel).expanduser()
        fp = raw_p.resolve() if raw_p.is_absolute() else (Path.cwd() / raw_p).resolve()
        ws = Path.cwd().resolve()
        base = BASE_DIR.resolve()
        if fp == ws or ws in fp.parents or fp == base or base in fp.parents:
            return fp, True
        decision = self.ask_approval(
            f"OUTSIDE WORKSPACE ({action} {rel} -> {fp})",
            "outside_workspace",
            force_manual=True,
        )
        return fp, decision in ("once", "always", "auto")
    def _run_post_edit_diagnostics(self, fp: Path) -> str:
        if not getattr(self.config, "auto_verify_on_edit", True) or not fp.is_file():
            return ""
        ext = fp.suffix.lower()
        issues: List[str] = []
        try:
            if ext == ".py":
                res = subprocess.run(
                    [sys.executable, "-m", "py_compile", str(fp)],
                    capture_output=True, text=True, timeout=5,
                )
                if res.returncode != 0:
                    issues.extend((res.stderr or res.stdout).strip().splitlines()[:8])
                elif shutil.which("ruff"):
                    r2 = subprocess.run(
                        ["ruff", "check", "--quiet", "--output-format=concise", str(fp)],
                        capture_output=True, text=True, timeout=5,
                    )
                    if r2.returncode != 0 and (r2.stdout or r2.stderr).strip():
                        issues.extend((r2.stdout or r2.stderr).strip().splitlines()[:8])
            elif ext == ".json":
                try:
                    json.loads(fp.read_text(encoding="utf-8", errors="replace"))
                except json.JSONDecodeError as je:
                    issues.append(f"JSONDecodeError: {je}")
            elif ext in (".js", ".mjs", ".cjs") and shutil.which("node"):
                res = subprocess.run(["node", "--check", str(fp)], capture_output=True, text=True, timeout=5)
                if res.returncode != 0:
                    issues.extend((res.stderr or res.stdout).strip().splitlines()[:8])
            elif ext in (".sh", ".bash") and shutil.which("bash"):
                res = subprocess.run(["bash", "-n", str(fp)], capture_output=True, text=True, timeout=5)
                if res.returncode != 0:
                    issues.extend((res.stderr or res.stdout).strip().splitlines()[:8])
        except Exception:
            pass
        if not issues:
            return ""
        self.chat_items.append(f"[{self.colors['warn']}]! diagnostics ({fp.name}): {issues[0][:100]}[/]")
        return "\n\n[Post-Edit Diagnostics — fix before finishing]\n" + "\n".join(issues[:12])

    def run_verify_gate(self, add_to_chat: bool = True) -> Tuple[bool, str]:
        cfg_p = Path.cwd() / ".thule" / "verify.json"
        cmds: List[str] = []
        if cfg_p.is_file():
            try:
                data = json.loads(cfg_p.read_text(encoding="utf-8"))
                if isinstance(data.get("commands"), list):
                    cmds = [str(c).strip() for c in data["commands"] if str(c).strip()]
                else:
                    for key in ("lint", "typecheck", "test"):
                        if data.get(key):
                            cmds.append(str(data[key]).strip())
            except Exception as exc:
                msg = f"Invalid .thule/verify.json: {exc}"
                if add_to_chat:
                    self.chat_items.append(f"[{self.colors['err']}]{msg}[/]")
                return False, msg
        else:
            if (Path.cwd() / "pyproject.toml").is_file() or (Path.cwd() / "tests").is_dir():
                if shutil.which("pytest"):
                    cmds.append("pytest -q")
            if (Path.cwd() / "package.json").is_file() and shutil.which("npm"):
                try:
                    pkg = json.loads((Path.cwd() / "package.json").read_text())
                    if (pkg.get("scripts") or {}).get("test"):
                        cmds.append("npm test -- --watchAll=false")
                except Exception:
                    pass
            if (Path.cwd() / "Cargo.toml").is_file() and shutil.which("cargo"):
                cmds.append("cargo check --quiet")

        if not cmds:
            msg = "No verification commands configured (.thule/verify.json) or auto-detected."
            if add_to_chat:
                self.chat_items.append(f"[dim]{msg}[/]")
            return True, msg

        results: List[str] = []
        all_ok = True
        for cmd in cmds:
            try:
                res = subprocess.run(
                    cmd, shell=True, capture_output=True, text=True,
                    timeout=max(10, self.config.command_timeout),
                )
                ok = res.returncode == 0
                if not ok:
                    all_ok = False
                badge = f"[{self.colors['ok']}]PASS[/]" if ok else f"[{self.colors['err']}]FAIL[/]"
                out_tail = "\n".join((res.stdout + "\n" + res.stderr).strip().splitlines()[-8:])
                results.append(f"{badge} `{cmd}`" + (f"\n[dim]{out_tail}[/]" if (not ok and out_tail) else ""))
            except subprocess.TimeoutExpired:
                all_ok = False
                results.append(f"[{self.colors['err']}]TIMEOUT[/] `{cmd}`")
        summary = "\n".join(results)
        if add_to_chat:
            self.chat_items.append(summary)
        return all_ok, summary

    def handle_worktree_command(self, arg_str: str) -> None:
        parts = arg_str.strip().split(None, 1)
        sub = parts[0].lower() if parts else "status"
        arg = parts[1].strip() if len(parts) > 1 else ""
        wt_state = getattr(self, "_shadow_worktree", None)

        if sub == "status":
            if not wt_state:
                self.chat_items.append("[dim]No active shadow worktree. Use `/worktree start [name]` to isolate edits.[/]")
            else:
                self.chat_items.append(
                    f"[{self.colors['accent']}]Active shadow worktree:[/] {wt_state['path']} (branch `{wt_state['branch']}`, base `{wt_state['base_dir']}`)"
                )
            return

        if sub == "start":
            if wt_state:
                self.chat_items.append(f"[{self.colors['warn']}]Already inside shadow worktree {wt_state['path']}. Run `/worktree apply` or `/worktree discard` first.[/]")
                return
            root_res = subprocess.run(["git", "rev-parse", "--show-toplevel"], capture_output=True, text=True)
            if root_res.returncode != 0:
                self.chat_items.append(f"[{self.colors['err']}]Not a git repository.[/]")
                return
            base_dir = Path(root_res.stdout.strip()).resolve()
            slug = re.sub(r"[^a-zA-Z0-9_-]+", "-", arg or datetime.now().strftime("%H%M%S")).strip("-") or "sandbox"
            wt_dir = base_dir / ".thule" / "worktrees" / slug
            branch = f"thule-wt-{slug}"
            wt_dir.parent.mkdir(parents=True, exist_ok=True)
            res = subprocess.run(["git", "worktree", "add", "-b", branch, str(wt_dir)], cwd=base_dir, capture_output=True, text=True)
            if res.returncode != 0:
                self.chat_items.append(f"[{self.colors['err']}]Failed to create worktree: {res.stderr.strip()}[/]")
                return
            self._shadow_worktree = {"base_dir": str(base_dir), "path": str(wt_dir), "branch": branch}
            os.chdir(wt_dir)
            self.chat_items.append(f"[{self.colors['ok']}]Shadow worktree active:[/] {wt_dir} (`{branch}`)")
            return

        if sub == "diff":
            if not wt_state:
                self.chat_items.append("[dim]No active shadow worktree.[/]")
                return
            self.show_git_diff()
            return

        if sub in ("apply", "discard"):
            if not wt_state:
                self.chat_items.append("[dim]No active shadow worktree.[/]")
                return
            base_dir = Path(wt_state["base_dir"])
            wt_dir = Path(wt_state["path"])
            branch = wt_state["branch"]
            if sub == "apply":
                diff_res = subprocess.run(["git", "diff"], cwd=wt_dir, capture_output=True, text=True)
                patch = diff_res.stdout
                if patch.strip():
                    ap = subprocess.run(["git", "apply", "--whitespace=nowarn"], cwd=base_dir, input=patch, capture_output=True, text=True)
                    if ap.returncode != 0:
                        self.chat_items.append(f"[{self.colors['err']}]git apply failed: {ap.stderr.strip()}[/]")
                        return
                    self.chat_items.append(f"[{self.colors['ok']}]Applied shadow worktree patch to {base_dir}.[/]")
                else:
                    self.chat_items.append("[dim]No uncommitted changes in shadow worktree.[/]")
            os.chdir(base_dir)
            subprocess.run(["git", "worktree", "remove", "--force", str(wt_dir)], cwd=base_dir, capture_output=True, text=True)
            subprocess.run(["git", "branch", "-D", branch], cwd=base_dir, capture_output=True, text=True)
            self._shadow_worktree = None
            if sub == "discard":
                self.chat_items.append(f"[{self.colors['warn']}]Discarded shadow worktree `{branch}`.[/]")
            return

        self.chat_items.append("[dim]Usage: /worktree [start [name] | diff | apply | discard | status][/]")

    def _maybe_auto_commit(self, rel_path: str, action: str) -> None:
        if not self.config.auto_commit:
            return
        if not (Path.cwd() / ".git").exists():
            return
        subprocess.run(["git", "add", rel_path], check=False, capture_output=True)
        subprocess.run(
            ["git", "commit", "-m", f"thule: {action} {rel_path}"],
            check=False,
            capture_output=True,
        )


    async def execute_shell(self, cmd: str) -> str:
        proc = await asyncio.create_subprocess_shell(
            cmd,
            cwd=str(Path.cwd()),
            stdout=asyncio.subprocess.PIPE,
            stderr=asyncio.subprocess.PIPE,
        )
        try:
            out_b, err_b = await asyncio.wait_for(proc.communicate(), timeout=float(self.config.command_timeout))
        except asyncio.TimeoutError:
            proc.kill()
            await proc.communicate()
            return f"Error: command timed out after {self.config.command_timeout}s"
        combined = (out_b.decode(errors="replace") + err_b.decode(errors="replace")).strip()
        return self._truncate_head_tail(combined) if combined else f"(exit code {proc.returncode})"

    async def run_tool_call(self, fn_name: str, args: Dict[str, Any], agent_label: str) -> str:
        ts = datetime.now().strftime("%Y-%m-%d %H:%M:%S")
        ignore_dirs = {".git", "node_modules", "__pycache__", ".venv", "venv", "target", "dist", "build"}

        if self._effective_execution_mode() == "plan" and fn_name in ("edit_file", "fuzzy_edit_file", "write_file", "run_shell_command"):
            if self.config.execution_mode == "auto":
                return (
                    f"Blocked: '{fn_name}' is disabled while AUTO mode is in PLAN sub-mode. "
                    "Call `set_execution_mode(mode='build', reason='...')` first if you are ready to implement."
                )
            return f"Blocked: '{fn_name}' is disabled in PLAN mode. Save a plan with `create_artifact` or ask user to switch to BUILD mode (Shift+Tab)."

        if fn_name == "repo_map":
            rel = str(args.get("path") or ".").strip() or "."
            mf = int(args.get("max_files") or 60)
            return self._build_repo_map_text(rel, max_files=max(10, min(150, mf)), rich_markup=False)

        if fn_name == "set_execution_mode":
            target_m = str(args.get("mode", "default")).strip().lower()
            reason = str(args.get("reason", "")).strip()
            if target_m not in ("default", "build", "plan"):
                return f"Invalid mode '{target_m}'. Choose 'default', 'build', or 'plan'."
            if self.config.execution_mode != "auto":
                return f"Execution mode is pinned to '{self.config.execution_mode}' by the user; not switching."
            self._auto_resolved_mode = target_m
            note = f" ({reason})" if reason else ""
            self.chat_items.append(f"[dim]auto mode → {target_m}{note}[/]")
            return f"AUTO mode switched sub-mode to '{target_m}'{note}."

        allowed, hook_msg = run_lifecycle_hooks("PreToolUse", {"tool_name": fn_name, "tool_input": args, "agent": agent_label})
        if not allowed:
            self.chat_items.append(f"[{self.colors['err']}]PreToolUse hook blocked {fn_name}: {hook_msg}[/]")
            return f"Blocked by PreToolUse hook: {hook_msg}"

        act_label = self._describe_tool_activity(fn_name, args)
        if act_label:
            self._step_activity = act_label
            if self.tasks and not self._tasks_finalized and self.active_tab == "prompt":
                self.render_prompt_view("", 0)

        if fn_name == "list_files":
            rel = args.get("path", ".") or "."
            max_depth = int(args.get("max_depth", 3))
            base, _allowed_ws = self._resolve_workspace_path(rel, "list")
            if not _allowed_ws:
                return f"Blocked: user denied list outside workspace ({rel})."
            if not base.exists():
                return f"Directory not found: {rel}"
            results: List[str] = []
            for root, dirs, files in os.walk(base):
                dirs[:] = [d for d in sorted(dirs) if d not in ignore_dirs and not d.startswith(".")]
                depth = len(Path(root).relative_to(base).parts)
                if depth >= max_depth:
                    dirs[:] = []
                for f in sorted(files):
                    if f.startswith("."):
                        continue
                    fp_full = Path(root, f)
                    try:
                        rel_f = str(fp_full.relative_to(Path.cwd()))
                    except ValueError:
                        rel_f = str(fp_full)
                    results.append(rel_f)
                    if len(results) >= 200:
                        break
                if len(results) >= 200:
                    break
            self.chat_items.append(f"[dim]list {rel} ({len(results)} files)[/]")
            return "\n".join(results) or "(empty directory)"

        if fn_name == "search_files":
            pattern = args.get("pattern", "")
            rel = args.get("path", ".") or "."
            base, _allowed_ws = self._resolve_workspace_path(rel, "search")
            if not _allowed_ws:
                return f"Blocked: user denied search outside workspace ({rel})."
            if not pattern or not base.exists():
                return "Invalid pattern or path."
            try:
                rx = re.compile(pattern)
            except re.error:
                rx = re.compile(re.escape(pattern))
            matches: List[str] = []
            targets = [base] if base.is_file() else []
            if not targets:
                for root, dirs, files in os.walk(base):
                    dirs[:] = [d for d in sorted(dirs) if d not in ignore_dirs and not d.startswith(".")]
                    for f in sorted(files):
                        targets.append(Path(root) / f)
            for fp in targets:
                try:
                    if fp.stat().st_size > 250_000:
                        continue
                    for lno, line in enumerate(fp.read_text(errors="replace").splitlines(), 1):
                        if rx.search(line):
                            try:
                                rel_f = str(fp.relative_to(Path.cwd()))
                            except ValueError:
                                rel_f = str(fp)
                            matches.append(f"{rel_f}:{lno}: {line.strip()[:160]}")
                            if len(matches) >= 80:
                                break
                except Exception:
                    pass
                if len(matches) >= 80:
                    break
            self.chat_items.append(f"[dim]search '{pattern}' ({len(matches)} hits)[/]")
            return "\n".join(matches) or "No matches found."

        if fn_name == "web_search":
            query = str(args.get("query", "")).strip()
            if not query:
                return "Empty search query."
            max_results = int(args.get("max_results", 5) or 5)
            topic = str(args.get("topic", "general") or "general").strip().lower()
            turn_prov = getattr(self, "_active_turn_provider", self.config.provider)
            turn_mod = getattr(self, "_active_turn_model", self.config.model)
            eff_mode, eff_reason = self._effective_web_search_policy(turn_prov, turn_mod)
            if eff_mode == "off":
                self._append_tool_activity("Searched", query, failed=True)
                return f"Blocked: web_search is disabled ({eff_reason})."

            tr = self._resolve_web_transport()
            if not tr["ready"]:
                self._append_tool_activity("Searched", query, failed=True, detail=tr["error"])
                return f"Error: {tr['error']}"

            decision = "auto"
            if eff_mode == "ask":
                decision = self.ask_approval(
                    f"web_search [{tr['label']}] ({eff_reason}): {query}",
                    f"web_search:{self._active_profile_key(turn_prov, turn_mod)}",
                    force_manual=True,
                )
            elif eff_mode == "filtered":
                verdict, gk_reason = await self._run_query_gatekeeper(query, kind="search")
                if verdict != "ALLOW":
                    decision = self.ask_approval(
                        f"web_search [{tr['label']}] — Gatekeeper flagged ({gk_reason}):\n  {query}",
                        "web_search_gatekeeper",
                        force_manual=True,
                    )
                else:
                    decision = "auto"
            else:
                # 'auto' mode still blocks obvious secret/credential leaks via heuristic check
                for rx in _GATEKEEPER_SECRET_PATTERNS:
                    if rx.search(query):
                        decision = self.ask_approval(
                            f"web_search [{tr['label']}] — Possible secret/key in query:\n  {query}",
                            "web_search_secret",
                            force_manual=True,
                        )
                        break

            if decision not in ("once", "always", "auto"):
                self._append_tool_activity("Searched", query, failed=True)
                append_history({"time": ts, "agent": agent_label, "status": "DENIED", "cmd": f"web_search {query}", "out": ""})
                return "User denied permission to run web_search."

            s_sid = self._start_thinking_spinner(label=f"{tr['label']}", verb="Searching")
            try:
                tool_result = await self._tool_web_search(query, max_results=max_results, topic=topic)
            finally:
                await self._stop_thinking_spinner(s_sid)
            failed = tool_result.startswith(("Error:", "Web search failed:"))
            self._append_tool_activity("Searched", f"{query} [{tr['label']}]", failed=failed, detail=tool_result)
            status = "AUTO" if decision == "auto" else "APPROVED"
            append_history({"time": ts, "agent": agent_label, "status": status, "cmd": f"web_search [{tr['label']}] {query}", "out": tool_result[:500]})
            return tool_result

        if fn_name == "web_fetch":
            url = str(args.get("url", "")).strip()
            if not url:
                return "Empty URL."
            max_chars = int(args.get("max_chars", 8000) or 8000)
            ok_u, u_reason = _is_safe_public_url(url)
            if not ok_u:
                self._append_tool_activity("Fetched", url, failed=True, detail=u_reason)
                return f"Blocked: unsafe URL ({u_reason})."

            turn_prov = getattr(self, "_active_turn_provider", self.config.provider)
            turn_mod = getattr(self, "_active_turn_model", self.config.model)
            eff_mode, eff_reason = self._effective_web_search_policy(turn_prov, turn_mod)
            if eff_mode == "off":
                self._append_tool_activity("Fetched", url, failed=True)
                return f"Blocked: web_fetch is disabled ({eff_reason})."

            tr = self._resolve_web_transport()
            decision = "auto"
            if tr["privacy"] and not tr["proxy"]:
                # In Privacy Mode without a SOCKS5/HTTP proxy, direct page fetches would originate from the user's IP.
                decision = self.ask_approval(
                    f"web_fetch DIRECT IP WARNING (Privacy Mode has no proxy configured — this would fetch from your local IP):\n  {url}",
                    "web_fetch_direct",
                    force_manual=True,
                )
            elif eff_mode == "ask":
                decision = self.ask_approval(
                    f"web_fetch ({eff_reason}): {url}",
                    f"web_fetch:{self._active_profile_key(turn_prov, turn_mod)}",
                    force_manual=True,
                )
            elif eff_mode == "filtered":
                verdict, gk_reason = await self._run_query_gatekeeper(url, kind="fetch")
                if verdict != "ALLOW":
                    decision = self.ask_approval(
                        f"web_fetch — Gatekeeper flagged ({gk_reason}):\n  {url}",
                        "web_fetch_gatekeeper",
                        force_manual=True,
                    )
            else:
                for rx in _GATEKEEPER_SECRET_PATTERNS:
                    if rx.search(url):
                        decision = self.ask_approval(
                            f"web_fetch — Possible secret/key in URL:\n  {url}",
                            "web_fetch_secret",
                            force_manual=True,
                        )
                        break

            if decision not in ("once", "always", "auto"):
                self._append_tool_activity("Fetched", url, failed=True)
                append_history({"time": ts, "agent": agent_label, "status": "DENIED", "cmd": f"web_fetch {url}", "out": ""})
                return "User denied permission to run web_fetch."

            route_lbl = "private/proxy" if (tr["privacy"] and tr["proxy"]) else "direct"
            f_sid = self._start_thinking_spinner(label=route_lbl, verb="Fetching")
            try:
                tool_result = await self._tool_web_fetch(url, max_chars=max_chars)
            finally:
                await self._stop_thinking_spinner(f_sid)
            failed = tool_result.startswith(("Error:", "Web fetch failed:"))
            self._append_tool_activity("Fetched", f"{url} [{route_lbl}]", failed=failed, detail=tool_result)
            status = "AUTO" if decision == "auto" else "APPROVED"
            append_history({"time": ts, "agent": agent_label, "status": status, "cmd": f"web_fetch [{route_lbl}] {url}", "out": tool_result[:500]})
            return tool_result
        if fn_name == "view_image":
            raw_paths: List[str] = []
            single_p = str(args.get("path") or args.get("file_path") or args.get("directory") or args.get("folder") or "").strip()
            if single_p:
                raw_paths.append(single_p)
            extra_p = args.get("paths")
            if isinstance(extra_p, list):
                for item in extra_p:
                    s = str(item or "").strip()
                    if s and s not in raw_paths:
                        raw_paths.append(s)
            if not raw_paths:
                raw_paths.append(".")

            glob_pat = str(args.get("pattern") or "*").strip() or "*"
            recursive = bool(args.get("recursive", False))
            try:
                max_images = max(1, min(12, int(args.get("max_images") or 6)))
            except Exception:
                max_images = 6
            try:
                offset = max(0, int(args.get("offset") or 0))
            except Exception:
                offset = 0

            candidate_images: List[Path] = []
            errors: List[str] = []
            seen_resolved: set[Path] = set()

            for rel in raw_paths:
                fp, _allowed_ws = self._resolve_workspace_path(rel, "view image")
                if not _allowed_ws:
                    errors.append(f"Blocked: user denied access outside workspace ({rel}).")
                    continue
                if not fp.exists():
                    errors.append(f"Path not found: {rel}")
                    continue
                if fp.is_dir():
                    found_in_dir: List[Path] = []
                    if recursive:
                        for root, dirs, files in os.walk(fp):
                            dirs[:] = [d for d in sorted(dirs) if d not in ignore_dirs and not d.startswith(".")]
                            for fname in sorted(files):
                                if fname.startswith("."):
                                    continue
                                if not fnmatch.fnmatch(fname.lower(), glob_pat.lower()):
                                    continue
                                child = Path(root, fname)
                                if _is_image_file(child):
                                    found_in_dir.append(child)
                    else:
                        for child in sorted(fp.iterdir(), key=lambda x: x.name.lower()):
                            if child.name.startswith(".") or not child.is_file():
                                continue
                            if not fnmatch.fnmatch(child.name.lower(), glob_pat.lower()):
                                continue
                            if _is_image_file(child):
                                found_in_dir.append(child)
                    if not found_in_dir:
                        errors.append(f"No supported images found in folder '{rel}' (pattern='{glob_pat}', recursive={recursive}).")
                    for img_p in found_in_dir:
                        rp = img_p.resolve()
                        if rp not in seen_resolved:
                            seen_resolved.add(rp)
                            candidate_images.append(rp)
                elif fp.is_file():
                    if not _is_image_file(fp):
                        errors.append(f"Not a supported image file: {rel}")
                        continue
                    rp = fp.resolve()
                    if rp not in seen_resolved:
                        seen_resolved.add(rp)
                        candidate_images.append(rp)

            total_found = len(candidate_images)
            selected = candidate_images[offset : offset + max_images]
            loaded_descs: List[str] = []
            for img_p in selected:
                block, meta, err = _load_image_for_vision(img_p)
                if err or block is None:
                    errors.append(err or f"Failed to load {img_p.name}")
                    continue
                try:
                    disp = str(img_p.relative_to(Path.cwd().resolve()))
                except ValueError:
                    disp = str(img_p)
                self._pending_tool_images.append((disp, block))
                dims = f"{meta['width']}x{meta['height']}" if meta.get("width") and meta.get("height") else "unknown size"
                kb = max(1, int(meta.get("bytes", 0) // 1024))
                resized_note = ", resized" if meta.get("resized") else ""
                loaded_descs.append(f"- {disp} ({dims}, {meta.get('mime', 'image')}, {kb} KB{resized_note})")

            if not loaded_descs:
                err_txt = "\n".join(errors) if errors else "No images could be loaded."
                self.chat_items.append(f"[{self.colors['warn']}]view_image: {markup_escape(err_txt[:140])}[/]")
                return err_txt

            shown_names = ", ".join(p.name for p in selected[:4])
            if len(selected) > 4:
                shown_names += f" +{len(selected) - 4}"
            self.chat_items.append(f"[dim]viewed {len(loaded_descs)} image(s): {markup_escape(shown_names)}[/]")

            summary_lines = [
                f"Loaded {len(loaded_descs)} image(s) for visual inspection (showing {offset + 1}-{offset + len(loaded_descs)} of {total_found}):",
                *loaded_descs,
            ]
            if offset + len(loaded_descs) < total_found:
                remaining_paths = []
                for rp in candidate_images[offset + len(loaded_descs) : offset + len(loaded_descs) + 15]:
                    try:
                        remaining_paths.append(str(rp.relative_to(Path.cwd().resolve())))
                    except ValueError:
                        remaining_paths.append(str(rp))
                summary_lines.append(
                    f"Remaining images ({total_found - (offset + len(loaded_descs))} more; pass offset={offset + len(loaded_descs)} to inspect next batch): "
                    + ", ".join(remaining_paths)
                )
            if errors:
                summary_lines.append("Notes/Warnings:\n" + "\n".join(f"- {e}" for e in errors))
            summary_lines.append("The image(s) are attached in the immediately following user message for you to view.")
            return "\n".join(summary_lines)

        if fn_name == "read_file":
            rel = str(args.get("path") or args.get("file_path") or args.get("filename") or "").strip()
            if not rel:
                return "Error: read_file requires a non-empty 'path' argument."
            fp, _allowed_ws = self._resolve_workspace_path(rel, "read")
            if not _allowed_ws:
                return f"Blocked: user denied read outside workspace ({rel})."
            if fp.is_dir():
                return f"Error: '{rel}' is a directory ({fp}). Use list_files or view_image to inspect directories."
            if not fp.is_file():
                return f"File not found: {rel}"
            if _is_image_file(fp):
                block, meta, err = _load_image_for_vision(fp)
                if err or block is None:
                    return f"Error loading image {rel}: {err}"
                try:
                    disp = str(fp.relative_to(Path.cwd().resolve()))
                except ValueError:
                    disp = str(fp)
                self._pending_tool_images.append((disp, block))
                dims = f"{meta['width']}x{meta['height']}" if meta.get("width") and meta.get("height") else "unknown size"
                kb = max(1, int(meta.get("bytes", 0) // 1024))
                self.chat_items.append(f"[dim]viewed image {markup_escape(rel)} ({dims})[/]")
                return (
                    f"Loaded image '{disp}' ({dims}, {meta.get('mime', 'image')}, {kb} KB). "
                    "The image is attached in the immediately following user message for visual inspection."
                )
            lines = fp.read_text(errors="replace").splitlines()
            start = max(1, int(args.get("start_line") or 1))
            end = min(len(lines), int(args.get("end_line") or min(len(lines), start + 499)))
            numbered = [f"{i:>4} | {lines[i - 1]}" for i in range(start, end + 1)]
            self.chat_items.append(f"[dim]read {rel} ({start}-{end}/{len(lines)})[/]")
            return "\n".join(numbered) or "(empty file)"

        if fn_name == "ask_user":
            question = str(args.get("question", "")).strip()
            options = [str(o) for o in (args.get("options") or []) if str(o).strip()]
            if not question:
                return "Error: empty question."
            self._pause_esc_watcher = True
            saved_spinners = list(getattr(self, "_active_spinners", []))
            self._active_spinners.clear()
            try:
                with self._alt_screen_overlay(enable_mouse=True):
                    if options:
                        menu_opts = options + ["+ Type custom answer..."]
                        pick = self.select_menu(f"Agent Question: {question}", menu_opts, header_fn=self.render_header)
                        if 0 <= pick < len(options):
                            answer = options[pick]
                        elif pick == len(options):
                            self.clear()
                            self.render_header()
                            answer = self._prompt_line_field("Answer", "")
                        else:
                            answer = "(user dismissed prompt)"
                    else:
                        self.clear()
                        self.render_header()
                        self.console.print(f"\n[bold {self.colors['accent']}]Agent Question:[/] {question}\n")
                        answer = self._prompt_line_field("Answer", "")
            finally:
                self._active_spinners.extend(saved_spinners)
                self._pause_esc_watcher = False
                if self.active_tab == "prompt":
                    self.render_prompt_view("", 0)
            self.chat_items.append(f"[bold {self.colors['accent']}][?] {question}[/] -> [bold]{answer}[/]")
            return f"User answered: {answer}"

        if fn_name == "fuzzy_edit_file":
            rel = str(args.get("path") or args.get("file_path") or args.get("filename") or "").strip()
            target_blk = args.get("target", "")
            replacement_blk = args.get("replacement", "")
            threshold = float(args.get("threshold") or 0.78)
            if not rel:
                return "Error: fuzzy_edit_file requires a non-empty 'path' argument."
            fp, _allowed_ws = self._resolve_workspace_path(rel, "write")
            if not _allowed_ws:
                return f"Blocked: user denied write outside workspace ({rel})."
            if fp.is_dir():
                return f"Error: '{rel}' is a directory ({fp}), not a file."
            if not fp.is_file():
                return f"File not found: {rel}"
            current = fp.read_text(errors="replace")
            if target_blk in current:
                updated = current.replace(target_blk, replacement_blk, 1)
                match_note = "exact match"
            else:
                c_lines = current.splitlines(keepends=True)
                t_lines = target_blk.splitlines(keepends=True)
                win = len(t_lines)
                if win == 0 or win > len(c_lines):
                    return f"Fuzzy match failed in {rel}: target block line count ({win}) out of range."
                t_norm = "\n".join(ln.strip() for ln in t_lines)
                best_ratio, best_idx = 0.0, -1
                for i in range(len(c_lines) - win + 1):
                    cand_norm = "\n".join(ln.strip() for ln in c_lines[i : i + win])
                    ratio = difflib.SequenceMatcher(None, t_norm, cand_norm).ratio()
                    if ratio > best_ratio:
                        best_ratio, best_idx = ratio, i
                if best_ratio < threshold:
                    return f"Fuzzy match failed in {rel} (best similarity {best_ratio:.2f} < {threshold:.2f})."
                r_lines = replacement_blk.splitlines(keepends=True)
                if r_lines and not r_lines[-1].endswith("\n") and c_lines[best_idx + win - 1].endswith("\n"):
                    r_lines[-1] += "\n"
                updated = "".join(c_lines[:best_idx] + r_lines + c_lines[best_idx + win :])
                match_note = f"fuzzy ratio={best_ratio:.2f} at line {best_idx + 1}"

            diff_str = format_unified_diff(current, updated, rel)
            decision, updated = self.ask_hunk_approval(rel, current, updated, f"fuzzy_edit_file ({match_note}): {rel}")
            if decision == "deny":
                self.chat_items.append(f"[{self.colors['err']}]denied fuzzy edit: {rel}[/]")
                return "User denied file edit."
            self.record_checkpoint(rel, True, current)
            fp.write_text(updated)
            self._maybe_auto_commit(rel, "fuzzy-edit")
            self.chat_items.append(self._render_diff_block(f"Edit {rel} ({match_note})", current, updated))
            append_history({"time": ts, "agent": agent_label, "status": "APPROVED", "cmd": f"fuzzy_edit {rel}", "out": ""})
            run_lifecycle_hooks("PostToolUse", {"tool_name": "fuzzy_edit_file", "path": rel})
            diag = self._run_post_edit_diagnostics(fp)
            return f"Successfully fuzzy-edited {rel} ({match_note}).{diag}"

        if fn_name == "edit_file":
            rel = str(args.get("path") or args.get("file_path") or args.get("filename") or "").strip()
            old_text = args.get("old_text", "")
            new_text = args.get("new_text", "")
            if not rel:
                return "Error: edit_file requires a non-empty 'path' argument."
            fp, _allowed_ws = self._resolve_workspace_path(rel, "write")
            if not _allowed_ws:
                return f"Blocked: user denied write outside workspace ({rel})."
            if fp.is_dir():
                return f"Error: '{rel}' is a directory ({fp}), not a file."
            if not fp.is_file():
                return f"File not found: {rel}"
            current = fp.read_text(errors="replace")
            if old_text not in current:
                return f"Target snippet not found in {rel}. Read the file first to match exact text."
            updated = current.replace(old_text, new_text, 1)
            diff_str = format_unified_diff(current, updated, rel)

            decision, updated = self.ask_hunk_approval(rel, current, updated, f"edit_file: {rel}")
            if decision == "deny":
                self.chat_items.append(f"[{self.colors['err']}]denied edit: {rel}[/]")
                append_history({"time": ts, "agent": agent_label, "status": "DENIED", "cmd": f"edit {rel}", "out": ""})
                return "User denied file edit."

            self.record_checkpoint(rel, True, current)
            fp.write_text(updated)
            self._maybe_auto_commit(rel, "edit")
            self.chat_items.append(self._render_diff_block(f"Edit {rel}", current, updated))
            append_history({"time": ts, "agent": agent_label, "status": "APPROVED", "cmd": f"edit {rel}", "out": ""})
            run_lifecycle_hooks("PostToolUse", {"tool_name": "edit_file", "path": rel})
            diag = self._run_post_edit_diagnostics(fp)
            return f"Successfully edited {rel}.{diag}"

        if fn_name == "write_file":
            rel = str(args.get("path") or args.get("file_path") or args.get("filename") or "").strip()
            content = args.get("content", "")
            if not isinstance(content, str):
                content = str(content)
            if not rel or rel in (".", "./", "/"):
                return (
                    "Error: write_file requires a valid file 'path' (e.g. 'index.html'), not an empty path or directory. "
                    "Retry with a specific filename."
                )
            fp, _allowed_ws = self._resolve_workspace_path(rel, "write")
            if not _allowed_ws:
                return f"Blocked: user denied write outside workspace ({rel})."
            if fp.is_dir():
                return (
                    f"Error: '{rel}' resolves to a directory ({fp}), not a file. "
                    f"Specify a file path inside it (e.g. '{rel.rstrip('/')}/index.html')."
                )
            old = fp.read_text(errors="replace") if fp.is_file() else ""
            diff_str = format_unified_diff(old, content, rel)

            decision = self.ask_approval(f"write_file: {rel}", "write_file")
            if decision == "deny":
                self.chat_items.append(f"[{self.colors['err']}]denied write: {rel}[/]")
                append_history({"time": ts, "agent": agent_label, "status": "DENIED", "cmd": f"write {rel}", "out": ""})
                return "User denied file write."

            self.record_checkpoint(rel, fp.is_file(), old)
            fp.parent.mkdir(parents=True, exist_ok=True)
            fp.write_text(content)
            self._maybe_auto_commit(rel, "write")
            self.chat_items.append(self._render_diff_block(f"Write {rel}", old, content))
            append_history({"time": ts, "agent": agent_label, "status": "APPROVED", "cmd": f"write {rel}", "out": ""})
            run_lifecycle_hooks("PostToolUse", {"tool_name": "write_file", "path": rel})
            diag = self._run_post_edit_diagnostics(fp)
            return f"Successfully wrote {rel} ({len(content.splitlines())} lines).{diag}"

        if fn_name == "run_shell_command":
            cmd = args.get("command", "").strip()
            if not cmd:
                return "Empty command."
            prefix = command_prefix(cmd)
            decision = self.ask_approval(f"$ {cmd}", prefix, force_manual=True)
            if decision in ("once", "always", "auto"):
                output = await self.execute_shell(cmd)
                status = "AUTO" if decision == "auto" else "APPROVED"
                self.chat_items.append(f"[{self.colors['ok']}]$ {cmd}[/]\n[dim]{output[:1200]}[/]")
                append_history({"time": ts, "agent": agent_label, "status": status, "cmd": cmd, "out": output[:500]})
                return output
            else:
                self.chat_items.append(f"[{self.colors['err']}]denied: {cmd}[/]")
                append_history({"time": ts, "agent": agent_label, "status": "DENIED", "cmd": cmd, "out": ""})
                return "User denied permission to run this command."

        if fn_name == "create_artifact":
            title = re.sub(r"[^a-zA-Z0-9_-]+", "-", args.get("title", "artifact")).strip("-") or "artifact"
            kind = args.get("kind", "plan")
            content = args.get("content", "")
            out_dir = Path.cwd() / ".thule" / "Artifacts"
            out_dir.mkdir(parents=True, exist_ok=True)
            stamp = datetime.now().strftime("%Y%m%d-%H%M%S")
            art_path = out_dir / f"{stamp}-{kind}-{title}.md"
            art_path.write_text(content)
            self.chat_items.append(f"[{self.colors['ok']}]artifact saved: .thule/Artifacts/{art_path.name} (/artifacts to view)[/]")
            return f"Saved artifact to {art_path}"

        if fn_name == "manage_tasks":
            raw_tasks = args.get("tasks") or args.get("steps") or []
            self.tasks = [
                {"title": str(t.get("title", "")), "status": str(t.get("status", "pending"))}
                for t in raw_tasks
                if isinstance(t, dict) and str(t.get("title", "")).strip()
            ]
            done_c = sum(1 for t in self.tasks if t["status"] == "done")
            all_finished = bool(self.tasks) and all(
                t["status"] in ("done", "skipped", "failed") for t in self.tasks
            )
            self._tasks_finalized = all_finished
            self.save_session()
            if all_finished:
                self.chat_items.append(Group(*self._format_step_checklist_lines(final=True)))
            if self.active_tab == "prompt":
                self.render_prompt_view("", 0)
            return f"Updated {len(self.tasks)} steps ({done_c}/{len(self.tasks)} done)."

        if fn_name == "delegate_subagent":
            sub_name = args.get("agent_name", "reviewer")
            sub_task = args.get("task", "")
            agents, _ = load_agents_and_workflows()
            sub_ag = agents.get(sub_name) or agents.get("reviewer") or AgentDef(
                name=sub_name, description="", system_prompt="You are a focused read-only subagent."
            )
            self.chat_items.append(f"[dim]spawning subagent @{sub_ag.name}...[/]")
            sub_convo = [
                {"role": "system", "content": self.build_system_prompt(sub_ag, [])},
                {"role": "user", "content": sub_task},
            ]
            sub_res = await self.run_single_agent(sub_ag, sub_convo, label=f"subagent:{sub_ag.name}")
            return f"[Subagent {sub_ag.name} Report]\n{sub_res}"

        if fn_name == "create_skill":
            slug = re.sub(r"[^a-zA-Z0-9_-]+", "-", str(args.get("name", "custom-skill"))).strip("-").lower() or "custom-skill"
            desc = str(args.get("description", ""))
            body = str(args.get("content", ""))
            skill_dir = Path.cwd() / "skills" / slug
            skill_dir.mkdir(parents=True, exist_ok=True)
            if not body.startswith("---"):
                body = f"---\nname: {slug}\ndescription: {desc}\n---\n\n" + body
            (skill_dir / "SKILL.md").write_text(body.strip() + "\n")
            invalidate_skills_cache()
            if slug not in self.config.active_skills:
                self.config.active_skills.append(slug)
                self.config.save()
            self.chat_items.append(f"[{self.colors['ok']}]created & activated skill: @{slug}[/]")
            return f"Created Claude-compatible skill '{slug}' at {skill_dir / 'SKILL.md'} and activated it."

        if fn_name == "create_agent":
            slug = re.sub(r"[^a-zA-Z0-9_-]+", "-", str(args.get("name", "custom-agent"))).strip("-").lower() or "custom-agent"
            new_ag = AgentDef(
                name=slug,
                description=str(args.get("description", "")),
                system_prompt=str(args.get("system_prompt", "")),
                model=str(args.get("model", "")),
                skills=[s for s in (args.get("skills") or []) if s in load_skills()],
                type="agent",
            )
            (AGENTS_DIR / f"{slug}.json").write_text(json.dumps(asdict(new_ag), indent=2))
            invalidate_agents_cache()
            self.config.active_mode = "agent"
            self.config.active_name = slug
            self.config.save()
            self.chat_items.append(f"[{self.colors['ok']}]created & activated agent: {slug}[/]")
            return f"Created and activated agent '{slug}'."

        if fn_name == "create_workflow":
            slug = re.sub(r"[^a-zA-Z0-9_-]+", "-", str(args.get("name", "custom-workflow"))).strip("-").lower() or "custom-workflow"
            steps = [
                WorkflowStep(
                    id=str(s.get("id", "")),
                    agent=str(s.get("agent", "default")),
                    instruction=str(s.get("instruction") or s.get("prompt_template") or ""),
                    provider=str(s.get("provider", "")),
                    model=str(s.get("model", "")),
                )
                for s in (args.get("steps") or [])
                if isinstance(s, dict)
            ]
            new_wf = WorkflowDef(name=slug, description=str(args.get("description", "")), steps=steps, type="workflow")
            (AGENTS_DIR / f"{slug}.json").write_text(json.dumps(asdict(new_wf), indent=2))
            invalidate_agents_cache()
            self.config.active_mode = "workflow"
            self.config.active_name = slug
            self.config.save()
            self.chat_items.append(f"[{self.colors['ok']}]created & activated workflow: {slug}[/]")
            return f"Created and activated workflow '{slug}' with {len(steps)} steps."

        if fn_name == "get_context_usage":
            target_convo = self._active_convo if self._active_convo is not None else self.messages
            info = self.get_context_usage_info(target_convo)
            sys_tok = _estimate_message_tokens(target_convo[0]) if target_convo and target_convo[0].get("role") == "system" else 0
            chat_tok = sum(_estimate_message_tokens(m) for m in target_convo if m.get("role") in ("user", "assistant"))
            tool_tok = sum(_estimate_message_tokens(m) for m in target_convo if m.get("role") == "tool")
            return json.dumps({
                **info,
                "breakdown_estimated": {
                    "system": sys_tok,
                    "chat": chat_tok,
                    "tool": tool_tok,
                },
            }, indent=2)

        if fn_name == "compact_context":
            focus = str(args.get("focus") or args.get("instructions") or "").strip()
            target_convo = self._active_convo if self._active_convo is not None else self.messages
            ok, result_txt = await self.compact_session(
                instructions=focus,
                target_convo=target_convo,
                preserve_trailing_tool_call=True,
            )
            if not ok:
                return result_txt
            new_info = self.get_context_usage_info(target_convo)
            return (
                f"Context compacted ({new_info['used_tokens']:,} / {new_info['num_ctx']:,} tokens, "
                f"{new_info['pct_used']}%, {new_info['message_count']} messages).\nSummary:\n{result_txt}"
            )

        if fn_name == "get_documentation":
            if not self.config.auto_docs_skills:
                return "Blocked: On-demand docs & skills lookup is toggled OFF (/ref or Settings)."
            topic = str(args.get("topic", "all")).strip()
            self.chat_items.append(f"[dim]checked doc: {topic}[/]")
            return load_documentation(topic)

        if fn_name == "get_skill":
            if not self.config.auto_docs_skills:
                return "Blocked: On-demand docs & skills lookup is toggled OFF (/ref or Settings)."
            skills_map = load_skills()
            req_name = str(args.get("name", "")).strip().lstrip("@").lower()
            req_args = str(args.get("arguments", "") or "").strip()
            if not req_name or req_name in ("list", "all", "*"):
                invocable = [s for s in skills_map.values() if not s.disable_model_invocation]
                if not invocable:
                    return "No model-invocable skills found."
                listing = [
                    f"- {s.name} [{s.scope}] ({s.path}): {s.full_trigger_description}"
                    for s in sorted(invocable, key=lambda x: (0 if x.scope == "project" else 1, x.name))
                ]
                self.chat_items.append(f"[dim]listed skills ({len(invocable)})[/]")
                return "Available skills (call get_skill(name='<slug>') to activate):\n" + "\n".join(listing)
            sk = skills_map.get(req_name)
            if not sk:
                matches = [k for k in skills_map if req_name in k]
                if len(matches) == 1:
                    sk = skills_map[matches[0]]
            if not sk:
                return f"Skill '{req_name}' not found. Available: {', '.join(sorted(skills_map.keys())) or 'none'}"
            if sk.disable_model_invocation:
                return f"Blocked: Skill '{sk.name}' has disable-model-invocation: true and can only be invoked explicitly by the user via /{sk.name}."
            self.chat_items.append(f"[dim]loaded skill: @{sk.name}[/]")
            rendered = render_skill_body(sk, arg_str=req_args, session_id=self.session_id, allow_shell=self.config.auto_approve)
            out = [f"--- Skill: @{sk.name} ({sk.path}) ---"]
            if sk.base_dir:
                out.append(f"Base directory: {sk.base_dir}")
            if sk.allowed_tools:
                out.append(f"Allowed tools: {', '.join(sk.allowed_tools)}")
            out.append("\n" + rendered)
            if sk.resources:
                out.append("\n### Supplementary Skill Resources (call get_skill_resource or read_file relative to Base directory)")
                out.extend(f"- {r}" for r in sk.resources[:30])
            return "\n".join(out)

        if fn_name == "get_skill_resource":
            if not self.config.auto_docs_skills:
                return "Blocked: On-demand docs & skills lookup is toggled OFF (/ref or Settings)."
            skills_map = load_skills()
            sname = str(args.get("skill_name", "")).strip().lstrip("@").lower()
            rel_res = str(args.get("resource_path", "")).strip()
            sk = skills_map.get(sname)
            if not sk or not sk.base_dir:
                return f"Skill '{sname}' not found or has no resource directory."
            target_res = (sk.base_dir / rel_res).resolve()
            if sk.base_dir.resolve() not in target_res.parents or not target_res.is_file():
                return f"Resource '{rel_res}' not found inside skill '{sname}'."
            self.chat_items.append(f"[dim]read skill resource: @{sname}/{rel_res}[/]")
            return target_res.read_text(errors="replace")[:24000]


        if fn_name == "create_theme":
            slug = re.sub(r"[^a-zA-Z0-9_-]+", "-", str(args.get("name", "custom-theme"))).strip("-").lower() or "custom-theme"
            merged = DEFAULT_THEME.copy()
            for k in ("accent", "user", "ok", "warn", "err", "grad_start", "grad_end"):
                v = str(args.get(k, "")).strip()
                if re.match(r"^#[0-9a-fA-F]{6}$", v):
                    merged[k] = v
            if isinstance(args.get("layout"), dict):
                merged["layout"] = sanitize_layout(args["layout"])
            merged["name"] = slug
            (THEMES_DIR / f"{slug}.json").write_text(json.dumps(merged, indent=2))
            self.config.theme = slug
            self.config.save()
            self.chat_items.append(f"[{self.colors['ok']}]created & applied theme: {slug}[/]")
            return f"Created and applied theme '{slug}'."

        if fn_name == "create_plugin":
            slug = re.sub(r"[^a-zA-Z0-9_-]+", "-", str(args.get("name", "custom-plugin"))).strip("-").lower() or "custom-plugin"
            code_str = str(args.get("code", "")).strip()
            if not code_str:
                return "Plugin code cannot be empty."
            try:
                ast.parse(code_str)
            except SyntaxError as syn_err:
                return f"SyntaxError in plugin code: {syn_err}"
            PLUGINS_DIR.mkdir(parents=True, exist_ok=True)
            p_file = PLUGINS_DIR / f"{slug}.py"
            p_file.write_text(code_str + "\n")
            if slug in self.config.disabled_plugins:
                self.config.disabled_plugins.remove(slug)
                self.config.save()
            PLUGIN_REGISTRY.reload(self.config.disabled_plugins)
            if slug in PLUGIN_REGISTRY.errors:
                return f"Saved {p_file}, but failed to load: {PLUGIN_REGISTRY.errors[slug]}"
            t_names = [t.name for t in PLUGIN_REGISTRY.tools.values() if t.plugin == slug]
            c_names = [c.name for c in PLUGIN_REGISTRY.commands.values() if c.plugin == slug]
            self.chat_items.append(
                f"[{self.colors['ok']}]created & loaded plugin: {slug}[/] [dim](tools: {t_names or 'none'}, cmds: {c_names or 'none'})[/]"
            )
            return f"Created and hot-loaded plugin '{slug}' (tools={t_names}, commands={c_names})."

        if fn_name in PLUGIN_REGISTRY.tools:
            spec = PLUGIN_REGISTRY.tools[fn_name]
            if spec.requires_approval:
                arg_preview = json.dumps(args)[:120]
                decision = self.ask_approval(f"plugin:{spec.plugin}.{fn_name}({arg_preview})", f"plugin:{spec.plugin}:{fn_name}")
                if decision == "deny":
                    self._append_tool_activity("Ran", f"{spec.plugin}.{fn_name}", failed=True)
                    append_history({"time": ts, "agent": agent_label, "status": "DENIED", "cmd": f"{fn_name} {arg_preview}", "out": ""})
                    return f"User denied plugin tool '{fn_name}'."
            try:
                api = PLUGIN_REGISTRY.get_api(spec.plugin)
                sig = inspect.signature(spec.handler)
                n_params = len(sig.parameters)
                if n_params >= 3:
                    res = spec.handler(args, api, self)
                elif n_params == 2:
                    res = spec.handler(args, api)
                else:
                    res = spec.handler(args)
                if asyncio.iscoroutine(res):
                    res = await res

                halt_flag = bool(spec.halts_generation)
                display_obj: Optional[Any] = None
                metadata: Dict[str, Any] = {}
                if isinstance(res, PluginToolResult):
                    out_str = str(res.output)
                    halt_flag = bool(res.halt_generation) or halt_flag
                    display_obj = res.display
                    metadata = dict(res.metadata or {})
                elif isinstance(res, dict) and ("halt_generation" in res or "output" in res):
                    out_str = str(res.get("output", ""))
                    halt_flag = bool(res.get("halt_generation", halt_flag))
                    display_obj = res.get("display")
                    metadata = dict(res.get("metadata") or {})
                else:
                    out_str = str(res)

                self._append_tool_activity("Ran", f"plugin:{spec.plugin}.{fn_name}", failed=False, detail=out_str[:200])
                run_lifecycle_hooks(
                    "PostToolUse",
                    {"tool_name": fn_name, "plugin": spec.plugin, "args": args, "result": out_str[:1000]},
                )
                if halt_flag:
                    self._pending_halt_result = PluginToolResult(
                        output=out_str,
                        halt_generation=True,
                        display=display_obj,
                        metadata={**metadata, "plugin": spec.plugin, "tool": fn_name},
                    )
                return out_str
            except Exception as exc:
                self._append_tool_activity("Ran", f"plugin:{spec.plugin}.{fn_name}", failed=True, detail=str(exc))
                return f"Plugin tool '{fn_name}' error: {exc}"

        if MCP_MANAGER.has_tool(fn_name):
            sname = MCP_MANAGER.server_for_tool(fn_name) or "mcp"
            allow_key = f"mcp:{sname}"
            arg_preview = json.dumps(args)[:120]
            decision = self.ask_approval(f"{fn_name}({arg_preview})", allow_key)
            if decision == "deny":
                self._append_tool_activity("Ran", fn_name, failed=True)
                append_history({"time": ts, "agent": agent_label, "status": "DENIED", "cmd": f"{fn_name} {arg_preview}", "out": ""})
                return f"User denied MCP tool '{fn_name}'."
            out = await MCP_MANAGER.call_tool(fn_name, args)
            failed = out.startswith(("Error:", "MCP Tool Error:", "MCP Call Failed", "MCP Tool Reported Error:"))
            self._append_tool_activity("Ran", fn_name, failed=failed, detail=out)
            status = "AUTO" if decision == "auto" else "APPROVED"
            append_history({"time": ts, "agent": agent_label, "status": status, "cmd": f"{fn_name} {arg_preview}", "out": out[:500]})
            run_lifecycle_hooks("PostToolUse", {"tool_name": fn_name, "server": sname})
            return self._truncate_head_tail(out)

        known_tools = [t["function"]["name"] for t in get_all_tool_definitions()]
        close = difflib.get_close_matches(fn_name, known_tools, n=3, cutoff=0.55)
        hint = f" Did you mean: {', '.join(close)}?" if close else ""
        return f"Unknown tool: {fn_name}.{hint}"

    # --------------------------------------------------------------------------
    # 6. AGENT & WORKFLOW STREAMING EXECUTION ENGINE
    # --------------------------------------------------------------------------
    async def dispatch_prompt(self, user_text: str) -> None:
        self._step_activity = ""
        if self.config.execution_mode == "auto":
            self._auto_resolved_mode = self._classify_auto_mode(user_text)
        ok_prompt, prompt_hook_out = run_lifecycle_hooks("UserPromptSubmit", {"prompt": user_text})
        if not ok_prompt:
            self.chat_items.append(f"[{self.colors['err']}]Blocked by UserPromptSubmit hook: {prompt_hook_out}[/]")
            return
        if prompt_hook_out:
            user_text = f"{user_text}\n\n[Hook Context]\n{prompt_hook_out}"
        clean_text, inline_skills, attached_images = self.resolve_mentions(user_text)
        if self.pending_images:
            attached_images.extend(self.pending_images)
            self.pending_images.clear()
            self.pending_image_names.clear()
        agents, workflows = load_agents_and_workflows()

        if self.config.active_mode == "workflow":
            wf = workflows.get(self.config.active_name)
            if not wf or not wf.steps:
                self.chat_items.append(
                    f"[{self.colors['err']}]Workflow '{self.config.active_name}' not found or empty.[/]"
                )
                return

            self.chat_items.append(
                f"[{self.colors['grad_start']}]running workflow:[/] [bold]{wf.name}[/] ({len(wf.steps)} steps)"
            )
            wf_ctx = WorkflowContext(
                workflow=wf,
                goal=clean_text,
                step_outputs={},
                prev_output="",
                state={},
                accumulated_context=f"Original User Goal:\n{clean_text}",
                cli=self,
            )

            await PLUGIN_REGISTRY.run_workflow_hooks("BeforeWorkflow", wf_ctx)
            if wf_ctx.halted:
                self.chat_items.append(
                    f"[{self.colors['warn']}]Workflow '{wf.name}' halted before start: {wf_ctx.halt_reason or 'stopped by plugin'}[/]"
                )
                return

            def _render_tpl(text: str) -> str:
                return wf_ctx.render_template(text)

            def _eval_when(expr: str) -> bool:
                cond = _render_tpl(expr).strip()
                if not cond:
                    return True
                neg = cond.startswith("!")
                if neg:
                    cond = cond[1:].strip()
                res = True
                if ":" in cond:
                    cname, carg = cond.split(":", 1)
                    cname_l = cname.strip().lower()
                    if cname_l in PLUGIN_REGISTRY.workflow_conditions:
                        cspec = PLUGIN_REGISTRY.workflow_conditions[cname_l]
                        try:
                            capi = PLUGIN_REGISTRY.get_api(cspec.plugin)
                            csig = inspect.signature(cspec.evaluator)
                            if len(csig.parameters) >= 3:
                                res = bool(cspec.evaluator(carg.strip(), wf_ctx, capi))
                            elif len(csig.parameters) == 2:
                                res = bool(cspec.evaluator(carg.strip(), wf_ctx))
                            else:
                                res = bool(cspec.evaluator(carg.strip()))
                            return (not res) if neg else res
                        except Exception:
                            res = False
                            return (not res) if neg else res
                if cond.startswith("contains:"):
                    needle = cond.split(":", 1)[1].strip()
                    res = needle.lower() in wf_ctx.prev_output.lower()
                elif cond.startswith("regex:"):
                    pat = cond.split(":", 1)[1].strip()
                    res = bool(re.search(pat, wf_ctx.prev_output, re.IGNORECASE | re.MULTILINE))
                elif cond.startswith("equals:"):
                    val = cond.split(":", 1)[1].strip()
                    res = wf_ctx.prev_output.strip().lower() == val.lower()
                elif cond.startswith("state:"):
                    s_expr = cond.split(":", 1)[1].strip()
                    if "=" in s_expr:
                        sk, sv = s_expr.split("=", 1)
                        res = str(wf_ctx.state.get(sk.strip(), "")).lower() == sv.strip().lower()
                    else:
                        res = bool(wf_ctx.state.get(s_expr))
                else:
                    res = cond.lower() in wf_ctx.prev_output.lower()
                return (not res) if neg else res

            id_to_idx = {(st.id or f"step_{i+1}"): i for i, st in enumerate(wf.steps)}
            visit_counts: Dict[int, int] = {}
            cur = 0
            exec_num = 0
            max_hops = max(12, len(wf.steps) * 4)

            if len(wf.steps) >= 2:
                self.tasks = [
                    {
                        "title": (
                            f"{st.id or f'step_{i+1}'}: {(st.instruction or st.step_type or st.agent)[:54]}"
                            if (st.instruction and st.instruction != "{{goal}}")
                            else f"{st.id or f'step_{i+1}'} ({st.step_type if st.step_type != 'agent' else st.agent})"
                        ),
                        "status": "pending",
                    }
                    for i, st in enumerate(wf.steps)
                ]
                self._tasks_finalized = False

            while 0 <= cur < len(wf.steps) and exec_num < max_hops and not wf_ctx.halted:
                step = wf.steps[cur]
                wf_ctx.current_step_index = cur
                step_id = step.id or f"step_{cur + 1}"
                if step.when and not _eval_when(step.when):
                    if len(self.tasks) == len(wf.steps):
                        self.tasks[cur]["status"] = "skipped"
                    self.chat_items.append(
                        f"[dim][skip {cur + 1}/{len(wf.steps)} ({step_id}) — condition '{step.when}' false][/]"
                    )
                    cur += 1
                    continue

                if len(self.tasks) == len(wf.steps):
                    self.tasks[cur]["status"] = "in_progress"
                    self._step_activity = f"Running {step_id}..."
                    if self.active_tab == "prompt":
                        self.render_prompt_view("", 0)

                rendered_instr = _render_tpl(step.instruction)
                before_res = await PLUGIN_REGISTRY.run_workflow_hooks(
                    "BeforeStep",
                    wf_ctx,
                    {"step": step, "step_id": step_id, "instruction": rendered_instr},
                )
                skip_step = False
                override_next = ""
                for br in before_res:
                    if br.get("halt"):
                        wf_ctx.halt(str(br.get("reason") or "halted by BeforeStep hook"))
                        break
                    if br.get("skip"):
                        skip_step = True
                    if br.get("instruction"):
                        rendered_instr = str(br["instruction"])
                    if br.get("next_step"):
                        override_next = str(br["next_step"])
                if wf_ctx.halted:
                    break
                if skip_step:
                    self.chat_items.append(f"[dim][skip {cur + 1}/{len(wf.steps)} ({step_id}) — skipped by plugin hook][/]")
                    cur = id_to_idx[override_next] if override_next in id_to_idx else cur + 1
                    continue

                exec_num += 1
                visit_counts[cur] = visit_counts.get(cur, 0) + 1
                step_output = ""
                custom_status = ""
                custom_next = override_next
                append_ctx = True

                step_type_l = (step.step_type or "agent").strip().lower()
                try:
                    if step.parallel:
                        self.chat_items.append(
                            f"\n[bold {self.colors['warn']}][step {cur + 1}/{len(wf.steps)} '{step_id}' -> parallel ({len(step.parallel)} branches)][/]"
                        )

                        async def _run_branch(b_idx: int, b_dict: Dict[str, Any]) -> str:
                            b_ag_name = str(b_dict.get("agent") or "default")
                            b_instr = _render_tpl(str(b_dict.get("instruction") or ""))
                            b_ag = agents.get(b_ag_name) or agents.get("default") or AgentDef(
                                name=b_ag_name, description="", system_prompt="You are a helpful local assistant."
                            )
                            b_user_txt = f"{wf_ctx.accumulated_context}\n\n--- PARALLEL BRANCH {b_idx + 1} ('{b_ag.name}') ---\n{b_instr}"
                            b_user_content: Any = (
                                [{"type": "text", "text": b_user_txt}, *attached_images]
                                if attached_images
                                else b_user_txt
                            )
                            b_msgs = [
                                {"role": "system", "content": self.build_system_prompt(b_ag, inline_skills)},
                                {"role": "user", "content": b_user_content},
                            ]
                            return await self.run_single_agent(b_ag, b_msgs, label=f"{b_ag.name}#{b_idx + 1}")

                        branch_outs = await asyncio.gather(
                            *(_run_branch(bi, bd) for bi, bd in enumerate(step.parallel) if isinstance(bd, dict))
                        )
                        step_output = "\n\n".join(
                            f"### Branch {bi + 1}\n{bo}" for bi, bo in enumerate(branch_outs)
                        )
                    elif step_type_l != "agent" and step_type_l in PLUGIN_REGISTRY.workflow_step_types:
                        st_spec = PLUGIN_REGISTRY.workflow_step_types[step_type_l]
                        st_api = PLUGIN_REGISTRY.get_api(st_spec.plugin)
                        self.chat_items.append(
                            f"\n[bold {self.colors['warn']}][step {cur + 1}/{len(wf.steps)} '{step_id}' -> plugin:{st_spec.plugin} ({step_type_l})][/] "
                            f"[dim]{rendered_instr}[/]"
                        )
                        st_sig = inspect.signature(st_spec.handler)
                        n_p = len(st_sig.parameters)
                        if n_p >= 3:
                            st_res = st_spec.handler(step, wf_ctx, st_api)
                        elif n_p == 2:
                            st_res = st_spec.handler(step, wf_ctx)
                        else:
                            st_res = st_spec.handler(wf_ctx)
                        if asyncio.iscoroutine(st_res):
                            st_res = await st_res
                        if isinstance(st_res, WorkflowStepResult):
                            step_output = st_res.output
                            custom_status = st_res.status
                            if st_res.next_step:
                                custom_next = st_res.next_step
                            if st_res.state_updates:
                                wf_ctx.state.update(st_res.state_updates)
                            append_ctx = st_res.append_context
                        elif isinstance(st_res, dict):
                            step_output = str(st_res.get("output", ""))
                            custom_status = str(st_res.get("status", "pass"))
                            if st_res.get("next_step"):
                                custom_next = str(st_res["next_step"])
                            if isinstance(st_res.get("state_updates"), dict):
                                wf_ctx.state.update(st_res["state_updates"])
                            append_ctx = bool(st_res.get("append_context", True))
                        else:
                            step_output = str(st_res or "")
                    else:
                        base_agent = agents.get(step.agent) or agents.get("default") or AgentDef(
                            name=step.agent,
                            description="",
                            system_prompt="You are a helpful local assistant.",
                        )
                        step_prov = (step.provider or "").strip().lower()
                        step_mod = (step.model or "").strip()
                        if ":" in step_mod and step_mod.split(":", 1)[0].lower() in KNOWN_PROVIDERS:
                            step_prov, step_mod = step_mod.split(":", 1)[0].lower(), step_mod.split(":", 1)[1].strip()
                        if step_prov or step_mod or step.base_url or step.api_key:
                            agent = AgentDef(
                                name=base_agent.name,
                                description=base_agent.description,
                                system_prompt=base_agent.system_prompt,
                                provider=step_prov or base_agent.provider,
                                base_url=(step.base_url or "").strip() or base_agent.base_url,
                                api_key=(step.api_key or "").strip() or base_agent.api_key,
                                model=step_mod or base_agent.model,
                                skills=list(base_agent.skills),
                            )
                        else:
                            agent = base_agent
                        prov, _, _, mod = self.resolve_endpoint(agent)
                        self.chat_items.append(
                            f"\n[bold {self.colors['warn']}][step {cur + 1}/{len(wf.steps)} '{step_id}' -> {agent.name} ({prov}:{mod})][/] "
                            f"[dim]{rendered_instr}[/]"
                        )
                        step_prompt = (
                            f"{wf_ctx.accumulated_context}\n\n"
                            f"--- YOUR STEP ('{step_id}' as '{agent.name}') ---\n"
                            f"{rendered_instr}"
                        )
                        step_user_content: Any = (
                            [{"type": "text", "text": step_prompt}, *attached_images]
                            if attached_images
                            else step_prompt
                        )
                        step_messages = [
                            {"role": "system", "content": self.build_system_prompt(agent, inline_skills)},
                            {"role": "user", "content": step_user_content},
                        ]
                        step_output = await self.run_single_agent(agent, step_messages, label=agent.name)
                except Exception as step_exc:
                    err_res = await PLUGIN_REGISTRY.run_workflow_hooks(
                        "OnStepError",
                        wf_ctx,
                        {"step": step, "step_id": step_id, "error": str(step_exc)},
                    )
                    recovered = False
                    for er in err_res:
                        if er.get("recovered"):
                            recovered = True
                            step_output = str(er.get("output", ""))
                            if er.get("next_step"):
                                custom_next = str(er["next_step"])
                            break
                    if not recovered:
                        step_output = f"ERROR: Step '{step_id}' failed: {step_exc}"
                        custom_status = "fail"

                wf_ctx.prev_output = step_output
                wf_ctx.step_outputs[step_id] = step_output
                if append_ctx:
                    wf_ctx.accumulated_context += f"\n\n--- Output from Step '{step_id}' ({step.agent or step_type_l}) ---\n{step_output}"

                after_res = await PLUGIN_REGISTRY.run_workflow_hooks(
                    "AfterStep",
                    wf_ctx,
                    {"step": step, "step_id": step_id, "output": step_output, "status": custom_status},
                )
                for ar in after_res:
                    if ar.get("output") is not None:
                        step_output = str(ar["output"])
                        wf_ctx.prev_output = step_output
                        wf_ctx.step_outputs[step_id] = step_output
                    if ar.get("status"):
                        custom_status = str(ar["status"])
                    if ar.get("next_step"):
                        custom_next = str(ar["next_step"])
                    if isinstance(ar.get("state_updates"), dict):
                        wf_ctx.state.update(ar["state_updates"])
                    if ar.get("halt"):
                        wf_ctx.halt(str(ar.get("reason") or "halted by AfterStep hook"))

                if custom_status == "halt" or wf_ctx.halted:
                    break

                failed = (custom_status == "fail") if custom_status else bool(re.search(r"\b(FAIL|FAILED|ERROR)\b", step_output))
                if len(self.tasks) == len(wf.steps):
                    self.tasks[cur]["status"] = "failed" if failed else "done"
                    if self.active_tab == "prompt":
                        self.render_prompt_view("", 0)
                target = custom_next or (step.on_fail if failed else step.on_pass) or step.next
                if target:
                    if target.lower() == "end":
                        break
                    if target in id_to_idx:
                        nxt = id_to_idx[target]
                        limit = max(0, int(step.max_retries or 0))
                        if nxt <= cur and visit_counts.get(nxt, 0) > limit:
                            self.chat_items.append(
                                f"[{self.colors['warn']}]Max retries ({limit}) reached for '{target}', advancing.[/]"
                            )
                            cur += 1
                        else:
                            self.chat_items.append(
                                f"[dim][branch -> '{target}' ({'on_fail' if failed and step.on_fail else 'next'})][/]"
                            )
                            cur = nxt
                        continue
                cur += 1

            await PLUGIN_REGISTRY.run_workflow_hooks("AfterWorkflow", wf_ctx)
            if len(wf.steps) >= 2 and self.tasks:
                self._tasks_finalized = True
                self.chat_items.append(Group(*self._format_step_checklist_lines(final=True)))
        else:
            agent = agents.get(self.config.active_name) or agents.get("default") or AgentDef(
                name="default",
                description="",
                system_prompt="You are a concise local terminal coding assistant.",
            )
            sys_prompt = self.build_system_prompt(agent, inline_skills)
            prov_turn, _, _, mod_turn = self.resolve_endpoint(agent)
            eff_w_mode, _ = self._effective_web_search_policy(prov_turn, mod_turn)
            if (
                eff_w_mode in ("auto", "filtered")
                and (self.config.web_search_eagerness or "high").lower() == "high"
                and should_nudge_web_search(clean_text)
            ):
                sys_prompt += (
                    "\n\n[TURN HINT: The user's latest prompt likely benefits from fresh or verified external "
                    "information. Call `web_search` (and `web_fetch` on a key URL if helpful) before giving your final answer.]"
                )
            if not self.messages:
                self.messages.append({"role": "system", "content": sys_prompt})
            else:
                self.messages[0] = {"role": "system", "content": sys_prompt}
            if clean_text.strip() or attached_images:
                eff_text = clean_text.strip() or "Please examine and describe the attached image(s)."
                user_content: Any = (
                    [{"type": "text", "text": eff_text}, *attached_images]
                    if attached_images
                    else clean_text
                )
                self.messages.append({"role": "user", "content": user_content})
            await self.run_single_agent(agent, self.messages, label=agent.name)
        ok_stop, stop_reason = run_lifecycle_hooks("Stop", {"session_id": self.session_id})
        if not ok_stop and self.config.active_mode == "agent":
            self.chat_items.append(f"[{self.colors['warn']}]Stop hook check failed — feeding output back to agent...[/]")
            self.messages.append({"role": "user", "content": f"Stop hook check failed:\n{stop_reason}\nPlease fix this before finishing."})
            agents, _ = load_agents_and_workflows()
            ag = agents.get(self.config.active_name) or AgentDef("default", "", "")
            await self.run_single_agent(ag, self.messages, label=ag.name)

    def _render_active_spinners(self) -> None:
        for entry in self._active_spinners:
            entry["tick"] = entry.get("tick", 0) + 1
        self._spinner_rendered_lines = len(self._active_spinners)
        if self.active_tab == "prompt":
            self.render_prompt_view("", 0)

    async def _spinner_loop(self) -> None:
        try:
            while self._active_spinners:
                self._render_active_spinners()
                await asyncio.sleep(0.09)
        except asyncio.CancelledError:
            pass

    def _resolve_thought_summary_endpoint(self) -> Tuple[str, str, str, str]:
        prov = (self.config.thought_summary_provider or self.config.provider or "ollama").strip().lower()
        base_url = (self.config.thought_summary_base_url or "").strip().rstrip("/")
        if not base_url:
            if prov == self.config.provider:
                base_url = self.config.base_url.rstrip("/")
            else:
                preset = next((p for p in PROVIDER_PRESETS if p["id"] == prov), None)
                base_url = (preset["url"] if preset else self.config.base_url).rstrip("/")
        api_key = (self.config.thought_summary_api_key or "").strip()
        if not api_key:
            preset = next((p for p in PROVIDER_PRESETS if p["id"] == prov), None)
            env_k = preset["env_key"] if preset else ""
            if env_k and os.environ.get(env_k):
                api_key = os.environ[env_k]
            elif prov == "trustedrouter":
                api_key = self._get_trustedrouter_api_key()
            elif prov == self.config.provider:
                api_key = self.config.api_key
        model = (self.config.thought_summary_model or "").strip()
        if not model:
            small_defaults = {
                "gemini": "gemini-2.5-flash",
                "openai": "gpt-4.1-mini",
                "openrouter": "google/gemini-2.5-flash",
                "trustedrouter": "trustedrouter/auto",
            }
            model = small_defaults.get(prov, self.config.model)
        return prov, base_url, api_key, model

    @staticmethod
    def _fallback_thought_summary(raw_thought: str) -> str:
        clean = re.sub(r"\s+", " ", (raw_thought or "")).strip()
        if not clean:
            return ""
        first = re.split(r"(?<=[.!?])\s+", clean)[0]
        if len(first) > 96:
            first = first[:93].rstrip() + "..."
        return first

    async def _summarize_thought_trace(self, raw_thought: str) -> str:
        snippet = (raw_thought or "").strip()
        if not snippet:
            return ""
        if len(snippet) < 80:
            return self._fallback_thought_summary(snippet)
        prov, base_url, api_key, model = self._resolve_thought_summary_endpoint()
        headers = {"Content-Type": "application/json"}
        if api_key:
            headers["Authorization"] = f"Bearer {api_key}"
        payload: Dict[str, Any] = {
            "model": model,
            "messages": [
                {
                    "role": "system",
                    "content": (
                        "Summarize this AI reasoning trace into a single concise plain-text phrase "
                        "(max 14 words, present participle, e.g. 'Inspecting diff renderer and checking edge cases'). "
                        "Output ONLY the summary phrase."
                    ),
                },
                {"role": "user", "content": snippet[-2000:]},
            ],
            "temperature": 0.1,
            "max_tokens": 120,
            "stream": False,
        }
        apply_thinking_payload(prov, model, "off", payload)
        try:
            async with httpx.AsyncClient(timeout=15.0) as client:
                r = await client.post(f"{base_url}/chat/completions", headers=headers, json=payload)
                r.raise_for_status()
                msg_obj = (r.json().get("choices") or [{}])[0].get("message") or {}
                out = str(msg_obj.get("content") or "")
                out = re.sub(r"<think>.*?</think>", "", out, flags=re.DOTALL)
                out = re.sub(r"\s+", " ", out).strip().strip('"').strip("'")
                if out:
                    return out[:110]
        except Exception:
            pass
        return self._fallback_thought_summary(snippet)

    def _start_thinking_spinner(
        self,
        label: str = "",
        verb: str = "Thinking",
        progress: Optional[float] = None,
        progress_detail: str = "",
    ) -> int:
        self._spinner_seq += 1
        sid = self._spinner_seq
        entry: Dict[str, Any] = {
            "id": sid,
            "label": label,
            "verb": verb,
            "tick": sid - 1,
            "progress": progress,
            "progress_detail": progress_detail,
        }
        self._active_spinners.append(entry)
        if verb == "Thinking" and not self._step_activity:
            self._step_activity = "Thinking..."
        self._render_active_spinners()
        if self._spinner_task is None or self._spinner_task.done():
            try:
                asyncio.get_running_loop()
                self._spinner_task = asyncio.create_task(self._spinner_loop())
            except RuntimeError:
                pass
        return sid

    def _update_thinking_spinner(
        self,
        sid: int,
        label: Optional[str] = None,
        verb: Optional[str] = None,
        progress: Optional[float] = None,
        progress_detail: Optional[str] = None,
    ) -> None:
        changed = False
        for entry in self._active_spinners:
            if entry["id"] == sid:
                if label is not None and entry.get("label") != label:
                    entry["label"] = label
                    changed = True
                if verb is not None and entry.get("verb") != verb:
                    entry["verb"] = verb
                    changed = True
                if progress is not None and entry.get("progress") != progress:
                    entry["progress"] = progress
                    changed = True
                if progress_detail is not None and entry.get("progress_detail") != progress_detail:
                    entry["progress_detail"] = progress_detail
                    changed = True
                break
        if changed:
            self._render_active_spinners()

    async def _stop_thinking_spinner(self, sid: int) -> None:
        before = len(self._active_spinners)
        self._active_spinners = [s for s in self._active_spinners if s["id"] != sid]
        if len(self._active_spinners) != before:
            self._render_active_spinners()
        if not self._active_spinners and self._spinner_task and not self._spinner_task.done():
            self._spinner_task.cancel()
            try:
                await self._spinner_task
            except asyncio.CancelledError:
                pass
            self._spinner_task = None


    def _extract_text_tool_calls(self, raw_text: str) -> tuple[str, List[Dict[str, Any]]]:
        """
        Fallback parser for local models that emit tool calls in message.content instead of
        structured tool_calls — supports:
          1. JSON objects (with or without <tool_call> tags or ```json fences)
          2. Gemma/Gemini leaked tags (<|call:...web_search{...}|> or call:web_search{...})
          3. Function-call syntax: web_search(query="..."), web_search("..."), web_fetch(url="...")
          4. Bare CLI-style lines: `web_search <query>` or `web_fetch <url>`
        """
        valid_names = {t["function"]["name"] for t in get_all_tool_definitions()}
        decoder = json.JSONDecoder()
        extracted: List[Dict[str, Any]] = []
        spans: List[tuple[int, int]] = []

        # Strip optional <tool_call>...</tool_call> tags when scanning
        scan_text = re.sub(r"</?tool_call>", "\n", raw_text)
        idx = 0
        n = len(scan_text)
        while idx < n:
            brace = scan_text.find("{", idx)
            if brace == -1:
                break
            try:
                obj, end_idx = decoder.raw_decode(scan_text, brace)
            except json.JSONDecodeError:
                idx = brace + 1
                continue

            if isinstance(obj, dict):
                fn_block = obj.get("function") if isinstance(obj.get("function"), dict) else obj
                fn_name = fn_block.get("name")
                if fn_name in valid_names and ("arguments" in fn_block or "parameters" in fn_block):
                    raw_args = fn_block.get("arguments", fn_block.get("parameters", {}))
                    args_str = raw_args if isinstance(raw_args, str) else json.dumps(raw_args or {})
                    extracted.append(
                        {
                            "id": f"call_text_{len(extracted)+1}",
                            "type": "function",
                            "function": {"name": fn_name, "arguments": args_str},
                        }
                    )
                    spans.append((brace, end_idx))
                    idx = end_idx
                    continue
            idx = brace + 1

        # Remove extracted JSON objects and empty ```json``` fences from visible prose
        if spans:
            rebuilt: List[str] = []
            last = 0
            for s, e in spans:
                rebuilt.append(scan_text[last:s])
                last = e
            rebuilt.append(scan_text[last:])
            remaining = "".join(rebuilt)
        else:
            remaining = scan_text

        # Fallback 2: Gemma-4 / Gemini leaked call syntax:
        # e.g. <|call:default_api:web_search{query:<|"|>erdafitinib<|"|>}|> or call:web_search{query:"..."}
        if not extracted:
            gemma_spans: List[tuple[int, int]] = []
            gemma_rx = re.compile(
                r"(?:<\|)?call:(?:[a-zA-Z0-9_]+:)?(web_search|web_fetch)\s*\{([^}]*)\}(?:\|>)?",
                re.DOTALL,
            )
            for m in gemma_rx.finditer(remaining):
                fn_name = m.group(1)
                if fn_name not in valid_names:
                    continue
                inner = m.group(2).replace('<|"|>', '"').strip()
                # Quote bare keys for JSON decoding (e.g. query:"foo" -> "query":"foo")
                json_cand = re.sub(r'(?<=[{,\s])([a-zA-Z_][a-zA-Z0-9_]*)\s*:', r'"\1":', "{" + inner + "}")
                parsed_args: Dict[str, Any] = {}
                try:
                    obj = json.loads(json_cand)
                    if isinstance(obj, dict):
                        parsed_args = obj
                except json.JSONDecodeError:
                    q_m = re.search(r'(?:query|url)\s*:\s*"([^"]+)"', inner)
                    if q_m:
                        parsed_args = {"query" if fn_name == "web_search" else "url": q_m.group(1).strip()}
                if parsed_args:
                    extracted.append(
                        {
                            "id": f"call_text_{len(extracted)+1}",
                            "type": "function",
                            "function": {"name": fn_name, "arguments": json.dumps(parsed_args)},
                        }
                    )
                    gemma_spans.append((m.start(), m.end()))
            if gemma_spans:
                rebuilt_g: List[str] = []
                last = 0
                for s, e in gemma_spans:
                    rebuilt_g.append(remaining[last:s])
                    last = e
                rebuilt_g.append(remaining[last:])
                remaining = "".join(rebuilt_g)

        # Fallback 3: Function-call syntax: web_search(query="..."), web_search("..."), web_fetch("https://...")
        if not extracted:
            fn_spans: List[tuple[int, int]] = []
            fn_call_rx = re.compile(
                r"^[ \t]*`?(web_search|web_fetch)\s*\(([^\n\)]+)\)`?[ \t]*$",
                re.MULTILINE,
            )
            for m in fn_call_rx.finditer(remaining):
                fn_name = m.group(1)
                if fn_name not in valid_names:
                    continue
                arg_body = m.group(2).strip()
                parsed_args = {}
                if fn_name == "web_search":
                    qm = re.search(r'query\s*=\s*(["\'])(.+?)\1', arg_body)
                    if qm:
                        parsed_args["query"] = qm.group(2).strip()
                    else:
                        pm = re.match(r'^(["\'])(.+?)\1', arg_body)
                        if pm:
                            parsed_args["query"] = pm.group(2).strip()
                        else:
                            parsed_args["query"] = arg_body.strip("\"' ")
                    mr = re.search(r"max_results\s*=\s*(\d+)", arg_body)
                    if mr:
                        parsed_args["max_results"] = int(mr.group(1))
                    tp = re.search(r'topic\s*=\s*(["\'])(general|news|docs)\1', arg_body)
                    if tp:
                        parsed_args["topic"] = tp.group(2)
                else:
                    um = re.search(r'url\s*=\s*(["\'])(https?://[^\s"\']+)\1', arg_body)
                    if um:
                        parsed_args["url"] = um.group(2).strip()
                    else:
                        pm = re.search(r'(https?://[^\s"\'\)]+)', arg_body)
                        if pm:
                            parsed_args["url"] = pm.group(1).strip()
                    mc = re.search(r"max_chars\s*=\s*(\d+)", arg_body)
                    if mc:
                        parsed_args["max_chars"] = int(mc.group(1))
                if parsed_args.get("query") or parsed_args.get("url"):
                    extracted.append(
                        {
                            "id": f"call_text_{len(extracted)+1}",
                            "type": "function",
                            "function": {"name": fn_name, "arguments": json.dumps(parsed_args)},
                        }
                    )
                    fn_spans.append((m.start(), m.end()))
            if fn_spans:
                rebuilt_f: List[str] = []
                last = 0
                for s, e in fn_spans:
                    rebuilt_f.append(remaining[last:s])
                    last = e
                rebuilt_f.append(remaining[last:])
                remaining = "".join(rebuilt_f)

        # Fallback 4: Bare CLI-style lines emitted by local/abliterated models:
        # e.g. `web_search erdafitinib effects on height` or `web_fetch https://example.com`
        if not extracted:
            prose_guard_rx = re.compile(
                r"^(?:is|was|are|were|can|could|will|would|should|has|have|had|tool|tools|requires|returned|failed|results|allows|lets|searches|fetches|to)\b",
                re.IGNORECASE,
            )
            kept_lines: List[str] = []
            for ln in remaining.splitlines():
                stripped = ln.strip().strip("`").strip()
                m_ws = re.match(r"^web_search(?:\s*:\s*|\s+)(.+)$", stripped) if "web_search" in valid_names else None
                m_wf = re.match(r"^web_fetch(?:\s*:\s*|\s+)(https?://\S+)$", stripped) if "web_fetch" in valid_names else None
                if m_ws:
                    q_txt = m_ws.group(1).strip().strip("\"'").strip()
                    if q_txt and not prose_guard_rx.match(q_txt) and len(q_txt) <= 300:
                        extracted.append(
                            {
                                "id": f"call_text_{len(extracted)+1}",
                                "type": "function",
                                "function": {"name": "web_search", "arguments": json.dumps({"query": q_txt})},
                            }
                        )
                        continue
                elif m_wf:
                    u_txt = m_wf.group(1).strip().strip("\"'").strip()
                    if u_txt:
                        extracted.append(
                            {
                                "id": f"call_text_{len(extracted)+1}",
                                "type": "function",
                                "function": {"name": "web_fetch", "arguments": json.dumps({"url": u_txt})},
                            }
                        )
                        continue
                kept_lines.append(ln)
            if extracted:
                remaining = "\n".join(kept_lines)

        if not extracted:
            return raw_text, []

        cleaned = re.sub(r"```(?:json|text|bash|sh|python)?\s*```", "", remaining, flags=re.IGNORECASE).strip()
        return cleaned, extracted

    async def _stream_completion(
        self,
        client: httpx.AsyncClient,
        url: str,
        headers: Dict[str, str],
        payload: Dict[str, Any],
        label: str,
        spinner_id: Optional[int] = None,
    ) -> Dict[str, Any]:
        stream_payload = dict(payload, stream=True)
        content_parts: List[str] = []
        reasoning_parts: List[str] = []
        tool_map: Dict[int, Dict[str, Any]] = {}
        finish_reason: Optional[str] = None
        in_think = False
        last_stream_render = 0.0
        last_thought_chars = 0
        thought_task: Optional[asyncio.Task] = None

        def _maybe_refresh_thought_spinner(buf_txt: str) -> None:
            nonlocal last_thought_chars, thought_task
            if not self.config.summarize_thoughts or spinner_id is None:
                return
            clean_t = buf_txt.split("<think>")[-1].split("</think>")[0].strip()
            step_thresh = 80 if last_thought_chars == 0 else 240
            if len(clean_t) - last_thought_chars < step_thresh:
                return
            last_thought_chars = len(clean_t)
            sid_snap = spinner_id
            s_prov, _, _, s_mod = self._resolve_thought_summary_endpoint()
            if s_prov in LOCAL_PROVIDERS and s_mod == getattr(self, "_active_turn_model", self.config.model):
                # Local model is busy streaming this turn; show crisp live extraction without queueing behind itself
                live_s = self._fallback_thought_summary(clean_t)
                if live_s:
                    self._update_thinking_spinner(sid_snap, verb=f"Thought: {live_s}")
                return
            if thought_task is not None and not thought_task.done():
                return
            async def _upd():
                summ = await self._summarize_thought_trace(clean_t)
                if summ:
                    self._update_thinking_spinner(sid_snap, verb=f"Thought: {summ}")
            try:
                thought_task = asyncio.create_task(_upd())
            except RuntimeError:
                pass

        try:
          async with client.stream("POST", url, headers=headers, json=stream_payload) as resp:
              if resp.status_code != 200:
                  body = await resp.aread()
                  raise httpx.HTTPStatusError(
                      f"HTTP {resp.status_code}: {body.decode('utf-8', errors='replace')[:300]}",
                      request=resp.request,
                      response=resp,
                  )

              async for raw_line in resp.aiter_lines():
                  line = raw_line.strip()
                  if not line or not line.startswith("data:"):
                      continue
                  data_str = line[5:].strip()
                  if data_str == "[DONE]":
                      break
                  try:
                      chunk = json.loads(data_str)
                  except json.JSONDecodeError:
                      continue

                  usage = chunk.get("usage")
                  if usage:
                      p_tok = usage.get("prompt_tokens", 0) or 0
                      c_tok = usage.get("completion_tokens", 0) or 0
                      if p_tok:
                          self._last_request_prompt_tokens = p_tok + c_tok
                      self.prompt_tokens += p_tok
                      self.completion_tokens += c_tok

                  choices = chunk.get("choices") or []
                  if not choices:
                      continue
                  if choices[0].get("finish_reason"):
                      finish_reason = choices[0].get("finish_reason")
                  delta = choices[0].get("delta") or {}

                  r_piece = delta.get("reasoning_content") or delta.get("reasoning") or ""
                  if r_piece:
                      reasoning_parts.append(r_piece)
                      _maybe_refresh_thought_spinner("".join(reasoning_parts))

                  c_piece = delta.get("content") or ""
                  if c_piece:
                      content_parts.append(c_piece)
                      if "<think>" in c_piece:
                          in_think = True
                      if in_think:
                          _maybe_refresh_thought_spinner("".join(content_parts))
                      if not in_think:
                          visible_text = "".join(content_parts)
                          stripped_vis = visible_text.lstrip()
                          looks_like_tool_json = (
                              stripped_vis.startswith("{")
                              or stripped_vis.startswith("```json")
                              or stripped_vis.startswith("<tool_call>")
                              or stripped_vis.startswith("<|call:")
                              or stripped_vis.startswith("call:web_")
                              or stripped_vis.startswith("web_search ")
                              or stripped_vis.startswith("web_search(")
                              or stripped_vis.startswith("web_search:")
                              or stripped_vis.startswith("`web_search ")
                              or stripped_vis.startswith("web_fetch ")
                              or stripped_vis.startswith("web_fetch(")
                              or stripped_vis.startswith("web_fetch:")
                              or stripped_vis.startswith("`web_fetch ")
                          )
                          if not looks_like_tool_json:
                              clean_vis = re.sub(r"<think>.*?</think>", "", visible_text, flags=re.DOTALL).strip()
                              if clean_vis:
                                  if spinner_id is not None:
                                      await self._stop_thinking_spinner(spinner_id)
                                      spinner_id = None
                                  md_text = clean_vis
                                  if md_text.count("```") % 2 == 1:
                                      md_text += "\n```"
                                  elif md_text.count("~~~") % 2 == 1:
                                      md_text += "\n~~~"
                                  live_block = Group(
                                      Text.from_markup(f"[{self.colors['grad_start']}]{label}:[/]"),
                                      self._markdown(md_text),
                                  )
                                  self._streaming_block = live_block
                                  now = time.monotonic()
                                  if self.active_tab == "prompt" and (now - last_stream_render) >= 0.05:
                                      last_stream_render = now
                                      self.render_prompt_view(getattr(self, "_live_buf", ""), getattr(self, "_live_cursor", 0))
                      if "</think>" in c_piece:
                          in_think = False

                  for tc in delta.get("tool_calls", []) or []:
                      idx = tc.get("index", 0)
                      slot = tool_map.setdefault(
                          idx,
                          {"id": tc.get("id") or f"call_{idx}", "type": "function", "function": {"name": "", "arguments": ""}},
                      )
                      if tc.get("id"):
                          slot["id"] = tc["id"]
                      fn = tc.get("function") or {}
                      if fn.get("name"):
                          fname_piece = str(fn["name"])
                          if slot["function"]["name"] != fname_piece:
                              slot["function"]["name"] += fname_piece
                      if fn.get("arguments") is not None and fn.get("arguments") != "":
                          farg_piece = fn["arguments"]
                          if isinstance(farg_piece, dict):
                              slot["function"]["arguments"] = json.dumps(farg_piece)
                          else:
                              slot["function"]["arguments"] += str(farg_piece)

        finally:
            self._streaming_block = None
            partial_txt = "".join(content_parts).strip()
            if partial_txt:
                self._last_partial_assistant = partial_txt

        msg: Dict[str, Any] = {
            "role": "assistant",
            "content": "".join(content_parts),
        }
        if reasoning_parts:
            msg["reasoning_content"] = "".join(reasoning_parts)
        if tool_map:
            msg["tool_calls"] = [tool_map[k] for k in sorted(tool_map.keys())]
        if finish_reason:
            msg["_finish_reason"] = finish_reason
        return msg

    def _apply_tool_output_decay(self, messages: List[Dict[str, Any]]) -> List[Dict[str, Any]]:
        keep_turns = int(getattr(self.config, "tool_output_decay_turns", 4) or 0)
        if keep_turns <= 0 or not messages:
            return messages
        user_indices = [i for i, m in enumerate(messages) if m.get("role") == "user"]
        if len(user_indices) <= keep_turns:
            return messages
        cutoff = user_indices[-keep_turns]
        decayed: List[Dict[str, Any]] = []
        for idx, m in enumerate(messages):
            if idx < cutoff and m.get("role") == "tool":
                raw_c = str(m.get("content") or "")
                if len(raw_c) > 320:
                    first_ln = raw_c.strip().splitlines()[0][:120] if raw_c.strip() else ""
                    mc = dict(m)
                    mc["content"] = f"[decayed tool output ({len(raw_c)} chars): {first_ln} ...]"
                    decayed.append(mc)
                    continue
            decayed.append(m)
        return decayed

    @staticmethod
    def _normalize_messages_for_vision(messages: List[Dict[str, Any]], provider: str = "") -> List[Dict[str, Any]]:
        """Ensure multimodal messages conform strictly to OpenAI / Strata / Ollama /v1/chat/completions schema."""
        normalized: List[Dict[str, Any]] = []
        for m in messages:
            mc = {k: v for k, v in m.items() if not str(k).startswith("_")}
            content = mc.get("content")
            if isinstance(content, list):
                parts: List[Dict[str, Any]] = []
                has_text = False
                has_img = False
                for blk in content:
                    if not isinstance(blk, dict):
                        txt = str(blk or "")
                        if txt:
                            parts.append({"type": "text", "text": txt})
                            has_text = True
                        continue
                    btype = blk.get("type")
                    if btype == "text":
                        txt = str(blk.get("text") or "")
                        if txt:
                            parts.append({"type": "text", "text": txt})
                            has_text = True
                    elif btype == "image_url":
                        raw_iu = blk.get("image_url")
                        url = raw_iu.get("url", "") if isinstance(raw_iu, dict) else str(raw_iu or "")
                        if url:
                            parts.append({"type": "image_url", "image_url": {"url": url}})
                            has_img = True
                    else:
                        parts.append(blk)
                if has_img and not has_text:
                    parts.insert(0, {"type": "text", "text": "Please examine the attached image(s)."})
                mc["content"] = parts if parts else ""
            normalized.append(mc)
        return normalized

    async def run_single_agent(
        self, agent: AgentDef, convo: List[Dict[str, Any]], label: str
    ) -> str:
        provider, base_url, api_key, model_name = self.resolve_endpoint(agent)
        self._active_turn_provider = provider
        self._active_turn_model = model_name
        eff_web_mode, _ = self._effective_web_search_policy(provider, model_name)
        headers = {"Content-Type": "application/json"}
        if api_key:
            headers["Authorization"] = f"Bearer {api_key}"

        final_assistant_text = ""
        prev_active_convo = self._active_convo
        self._active_convo = convo

        try:
            async with httpx.AsyncClient(timeout=180.0) as client:
                for _ in range(16):
                    ctx_info = self.get_context_usage_info(convo)
                    used_tok = ctx_info["used_tokens"]
                    ctx_cap = ctx_info["num_ctx"]
                    pct_used = ctx_info["pct_used"]
                    if used_tok >= int(ctx_cap * 0.85) and used_tok > getattr(self, "_ctx_warned_at_tokens", 0) + 1024:
                        self._ctx_warned_at_tokens = used_tok
                        self.chat_items.append(
                            f"[bold {self.colors['warn']}]⚠ Context warning: {used_tok:,}/{ctx_cap:,} tokens ({pct_used}% of num_ctx) — run /compact or raise num_ctx.[/]"
                        )
                    if (
                        convo is self.messages
                        and len(convo) > 6
                        and used_tok >= int(ctx_cap * 0.85)
                        and used_tok > getattr(self, "_auto_compacted_at_tokens", 0) + 2048
                    ):
                        self._auto_compacted_at_tokens = used_tok
                        self.chat_items.append(
                            f"[{self.colors['warn']}]⟳ Context at {pct_used}% of num_ctx — auto-compacting session...[/]"
                        )
                        await self.compact_session()
                        ctx_info = self.get_context_usage_info(convo)
                        used_tok = ctx_info["used_tokens"]
                        ctx_cap = ctx_info["num_ctx"]
                        pct_used = ctx_info["pct_used"]

                    spinner_id = self._start_thinking_spinner(label)

                    req_messages = self._apply_tool_output_decay(list(convo))
                    if req_messages and req_messages[0].get("role") == "system":
                        sys_copy = dict(req_messages[0])
                        sys_copy["content"] = (
                            f"{sys_copy.get('content', '')}\n\n"
                            f"[Runtime Context Usage: {used_tok:,} / {ctx_cap:,} tokens ({pct_used}%) | {len(convo)} messages]"
                        )
                        req_messages[0] = sys_copy
                    req_messages = self._normalize_messages_for_vision(req_messages, provider)

                    payload: Dict[str, Any] = {
                        "model": model_name,
                        "messages": req_messages,
                        "temperature": self.config.temperature,
                        "max_tokens": self.config.max_tokens,
                        "tools": get_all_tool_definitions(
                            allow_docs_skills=self.config.auto_docs_skills,
                            web_search_enabled=self.config.web_search_enabled,
                            web_search_mode=eff_web_mode,
                        ),
                    }
                    if provider == "ollama":
                        payload["options"] = {"num_ctx": self.config.num_ctx}
                    apply_thinking_payload(provider, model_name, self.config.thinking_level, payload)

                    ok_req, req_reason = PLUGIN_REGISTRY.run_plugin_hooks(
                        "BeforeLLMRequest",
                        {"provider": provider, "model": model_name, "agent": label, "payload": payload},
                    )
                    if not ok_req:
                        await self._stop_thinking_spinner(spinner_id)
                        self.chat_items.append(f"[{self.colors['err']}]Blocked by BeforeLLMRequest hook: {req_reason}[/]")
                        return f"Blocked by BeforeLLMRequest hook: {req_reason}"

                    req_t0 = time.monotonic()
                    try:
                        if self.config.stream:
                            msg = await self._stream_completion(
                                client, f"{base_url}/chat/completions", headers, payload, label, spinner_id
                            )
                        else:
                            resp = await client.post(
                                f"{base_url}/chat/completions",
                                headers=headers,
                                json=payload,
                            )
                            resp.raise_for_status()
                            data = resp.json()
                            usage = data.get("usage", {})
                            p_tok = usage.get("prompt_tokens", 0) or 0
                            c_tok = usage.get("completion_tokens", 0) or 0
                            if p_tok:
                                self._last_request_prompt_tokens = p_tok + c_tok
                            self.prompt_tokens += p_tok
                            self.completion_tokens += c_tok
                            msg = dict(data["choices"][0]["message"])
                            if data["choices"][0].get("finish_reason"):
                                msg["_finish_reason"] = data["choices"][0]["finish_reason"]
                    finally:
                        await self._stop_thinking_spinner(spinner_id)

                    PLUGIN_REGISTRY.run_plugin_hooks(
                        "AfterLLMResponse",
                        {"provider": provider, "model": model_name, "agent": label, "message": msg},
                    )

                    finish_reason = msg.pop("_finish_reason", None)
                    raw = msg.get("content") or ""
                    reasoning = msg.get("reasoning_content") or msg.get("reasoning") or ""

                    turn_thoughts: List[str] = []
                    for pattern in (r"<think>(.*?)</think>", r"<\|channel>thought(.*?)<channel\|>"):
                        for t in re.findall(pattern, raw, flags=re.DOTALL):
                            if t.strip():
                                self.thoughts.append(f"[{label} | {model_name}]\n{t.strip()}")
                                turn_thoughts.append(t.strip())
                    if reasoning.strip():
                        self.thoughts.append(f"[{label} | {model_name}]\n{reasoning.strip()}")
                        turn_thoughts.append(reasoning.strip())
                    if turn_thoughts and self.config.summarize_thoughts:
                        t_summary = await self._summarize_thought_trace("\n".join(turn_thoughts))
                        if t_summary:
                            self.chat_items.append(f"[dim]○ Thought — {t_summary}[/]")
                            if self.active_tab == "prompt":
                                self.render_prompt_view("", 0)

                    clean = re.sub(r"<think>.*?</think>", "", raw, flags=re.DOTALL)
                    clean = re.sub(r"<\|channel>thought.*?<channel\|>", "", clean, flags=re.DOTALL)
                    clean = re.sub(r"<\|?channel\|?>|<\|turn\|?>", "", clean).strip()

                    tool_calls = msg.get("tool_calls", []) or []
                    if not tool_calls and clean:
                        clean, parsed_text_tcs = self._extract_text_tool_calls(clean)
                        if parsed_text_tcs:
                            tool_calls = parsed_text_tcs
                            msg = dict(msg)
                            msg["content"] = clean
                            msg["tool_calls"] = tool_calls

                    convo.append(msg)

                    if clean:
                        final_assistant_text = clean
                        self.chat_items.append(f"[{self.colors['grad_start']}]{label}:[/]")
                        self.chat_items.append(self._markdown(clean))
                        if not tool_calls:
                            elapsed_s = max(0.1, time.monotonic() - req_t0)
                            mode_lbl = self.config.execution_mode.capitalize()
                            em_c = self.colors["warn"] if self.config.execution_mode == "plan" else self.colors["accent"]
                            self.chat_items.append(f"[{em_c}]■[/] [dim]{mode_lbl} · {model_name} · {elapsed_s:.1f}s[/]")
                        if self.active_tab == "prompt":
                            self.render_prompt_view("", 0)

                    if not tool_calls:
                        break

                    parsed_calls = []
                    for tc in tool_calls:
                        fn = tc.get("function", {})
                        fn_name = fn.get("name", "")
                        raw_fn_args = fn.get("arguments", "{}")
                        parse_err: Optional[str] = None
                        if isinstance(raw_fn_args, dict):
                            args = raw_fn_args
                        else:
                            try:
                                parsed_obj = json.loads(raw_fn_args or "{}")
                                if isinstance(parsed_obj, dict):
                                    args = parsed_obj
                                else:
                                    args = {}
                                    parse_err = f"Expected JSON object for {fn_name} arguments, got {type(parsed_obj).__name__}."
                            except json.JSONDecodeError as je:
                                args = {}
                                if finish_reason == "length":
                                    parse_err = (
                                        f"Tool call '{fn_name}' arguments were truncated at max_tokens ({payload.get('max_tokens')}) "
                                        f"producing invalid JSON ({je}). Split the output into smaller files/edits or write a more concise version."
                                    )
                                else:
                                    parse_err = (
                                        f"Invalid JSON in tool call '{fn_name}' arguments ({je}). "
                                        "Retry the tool call with valid, properly escaped JSON."
                                    )
                        parsed_calls.append((tc, fn_name, args, parse_err))

                    async def _exec_one_tool(fn_n: str, fn_a: Dict[str, Any], p_err: Optional[str]) -> str:
                        if p_err:
                            self.chat_items.append(f"[{self.colors['warn']}]⚠ {p_err}[/]")
                            if self.active_tab == "prompt":
                                self.render_prompt_view("", 0)
                            return f"Error: {p_err}"
                        try:
                            if fn_n in ("create_agent", "create_workflow", "create_theme", "create_plugin"):
                                asset_k = fn_n.replace("create_", "")
                                g_sid = self._start_thinking_spinner(label=asset_k, verb="Generating")
                                try:
                                    return await self.run_tool_call(fn_n, fn_a, label)
                                finally:
                                    await self._stop_thinking_spinner(g_sid)
                            return await self.run_tool_call(fn_n, fn_a, label)
                        except (asyncio.CancelledError, KeyboardInterrupt):
                            raise
                        except Exception as tool_exc:
                            msg_t = f"Tool error ({fn_n}): {tool_exc}"
                            self.chat_items.append(f"[{self.colors['err']}]{msg_t}[/]")
                            if self.active_tab == "prompt":
                                self.render_prompt_view("", 0)
                            return msg_t

                    self._pending_halt_result = None
                    self._pending_tool_images = []
                    can_parallel = len(parsed_calls) > 1 and all(
                        (
                            fn_name in ("delegate_subagent", "read_file", "search_files", "list_files")
                            or (fn_name in PLUGIN_REGISTRY.tools and PLUGIN_REGISTRY.tools[fn_name].parallel_safe)
                        )
                        and not p_err
                        for _, fn_name, _, p_err in parsed_calls
                    )
                    if can_parallel:
                        outputs = await asyncio.gather(
                            *(_exec_one_tool(fn_name, args, p_err) for _, fn_name, args, p_err in parsed_calls)
                        )
                    else:
                        outputs = []
                        for _, fn_name, args, p_err in parsed_calls:
                            outputs.append(await _exec_one_tool(fn_name, args, p_err))
                            if self._pending_halt_result is not None:
                                break

                    for (tc, _, _, _), tool_output in zip(parsed_calls, outputs):
                        convo.append(
                            {
                                "role": "tool",
                                "tool_call_id": tc.get("id", "call_1"),
                                "content": str(tool_output),
                            }
                        )

                    if self._pending_tool_images and self._pending_halt_result is None:
                        loaded_imgs = list(self._pending_tool_images)
                        self._pending_tool_images.clear()
                        img_labels = ", ".join(lbl for lbl, _ in loaded_imgs)
                        convo.append(
                            {
                                "role": "user",
                                "content": [
                                    {
                                        "type": "text",
                                        "text": (
                                            f"[Attached {len(loaded_imgs)} image(s) loaded by tool: {img_labels}. "
                                            "Inspect the image(s) visually and answer the user's request.]"
                                        ),
                                    },
                                    *(img_blk for _, img_blk in loaded_imgs),
                                ],
                            }
                        )

                    if self._pending_halt_result is not None:
                        halt_res = self._pending_halt_result
                        self._pending_halt_result = None
                        plug_lbl = halt_res.metadata.get("plugin") or "plugin"
                        tool_lbl = halt_res.metadata.get("tool") or "tool"
                        self.chat_items.append(
                            f"[{self.colors['accent']}]⏹ AI text generation halted by plugin:{plug_lbl}.{tool_lbl}[/]"
                        )
                        if halt_res.display is not None:
                            self.chat_items.append(
                                self._markdown(halt_res.display) if isinstance(halt_res.display, str) else halt_res.display
                            )
                        elif halt_res.output:
                            self.chat_items.append(self._markdown(halt_res.output))
                        if self.active_tab == "prompt":
                            self.render_prompt_view("", 0)
                        convo.append({"role": "assistant", "content": halt_res.output})
                        final_assistant_text = halt_res.output
                        break
        except Exception as exc:
            err_msg = f"error ({label} @ {base_url}): {exc}"
            self.chat_items.append(f"[{self.colors['err']}]{markup_escape(err_msg)}[/]")
            err_low = str(exc).lower()
            has_img_in_convo = any(
                isinstance(m.get("content"), list)
                and any(isinstance(b, dict) and b.get("type") == "image_url" for b in m.get("content", []))
                for m in convo
            )
            if has_img_in_convo and any(k in err_low for k in ("image", "vision", "multimodal", "mmproj", "400", "422", "500")):
                hint = (
                    "Tip: Ensure the active model supports vision"
                    + (" and Strata was started with vision enabled (--vision on / multimodal model)." if provider == "strata" else " (e.g. an Ollama vision model like qwen2.5vl, llama3.2-vision, llava, gemma3).")
                )
                self.chat_items.append(f"[{self.colors['warn']}]{markup_escape(hint)}[/]")
            return err_msg
        finally:
            self._active_convo = prev_active_convo

        return final_assistant_text

    # --------------------------------------------------------------------------
    # --------------------------------------------------------------------------
    # ESC INTERRUPT & UNIFIED SPLIT-PANE UI HELPERS (OPENCODE / CLAUDE CODE STYLE)
    # --------------------------------------------------------------------------
    def _decode_raw_key(self, raw: bytes) -> str:
        if not raw:
            return ""
        if raw == b"\x03":
            return "CTRL_C"
        if raw == b"\x1b":
            return "ESC"
        if raw in (b"\r", b"\n"):
            return "ENTER"
        if raw in (b"\x7f", b"\x08"):
            return "BACKSPACE"
        if raw == b"\t":
            return "TAB"
        if raw == b"\x15":
            return "CTRL_U"
        if raw == b"\x01":
            return "HOME"
        if raw == b"\x05":
            return "END"
        seq = raw.decode("utf-8", errors="ignore")
        seq_map = {
            "\x1b[A": "UP",
            "\x1b[B": "DOWN",
            "\x1b[D": "LEFT",
            "\x1b[C": "RIGHT",
            "\x1bOD": "LEFT",
            "\x1bOC": "RIGHT",
            "\x1b[H": "HOME",
            "\x1b[1~": "HOME",
            "\x1b[F": "END",
            "\x1b[4~": "END",
            "\x1b[3~": "DEL",
            "\x1b\r": "SHIFT_ENTER",
            "\x1b\n": "SHIFT_ENTER",
            "\x1b[13;2u": "SHIFT_ENTER",
            "\x1b[27;2;13~": "SHIFT_ENTER",
            "\x1b[13;2~": "SHIFT_ENTER",
        }
        if seq in seq_map:
            return seq_map[seq]
        if seq.startswith("\x1b"):
            return ""
        return seq

    async def _watch_esc_interrupt(self, cancel_event: asyncio.Event, target_task: asyncio.Task) -> None:
        if os.name == "nt":
            while not cancel_event.is_set() and not target_task.done():
                if self._pause_esc_watcher:
                    await asyncio.sleep(0.05)
                    continue
                if msvcrt.kbhit():
                    ch = msvcrt.getwch()
                    if ch in ("\x1b", "\x03"):
                        cancel_event.set()
                        target_task.cancel()
                        return
                await asyncio.sleep(0.03)
            return

        fd = sys.stdin.fileno()
        try:
            old = termios.tcgetattr(fd)
        except Exception:
            return

        def _set_raw_keep_opost() -> None:
            tty.setraw(fd)
            attrs = termios.tcgetattr(fd)
            attrs[1] |= (termios.OPOST | termios.ONLCR)
            termios.tcsetattr(fd, termios.TCSADRAIN, attrs)

        try:
            _set_raw_keep_opost()
            was_paused = False
            watch_start = time.monotonic()
            # Drain any residual escape/paste bytes already queued before watcher started
            while True:
                r_pre, _, _ = select.select([fd], [], [], 0.0)
                if not r_pre:
                    break
                os.read(fd, 256)
            live_raw_buf = bytearray()

            def _read_more_live(wait_s: float) -> bool:
                r, _, _ = select.select([fd], [], [], wait_s)
                if not r:
                    return False
                chunk = os.read(fd, 1024)
                if not chunk:
                    return False
                live_raw_buf.extend(chunk)
                return True

            while not cancel_event.is_set() and not target_task.done():
                if self._pause_esc_watcher:
                    if not was_paused:
                        termios.tcsetattr(fd, termios.TCSADRAIN, old)
                        was_paused = True
                    await asyncio.sleep(0.05)
                    continue
                elif was_paused:
                    _set_raw_keep_opost()
                    was_paused = False

                if not live_raw_buf:
                    _read_more_live(0.04)
                if live_raw_buf:
                    key = _pop_key_from_buf(
                        live_raw_buf,
                        read_more_fn=_read_more_live,
                        raise_ctrl_c=False,
                        handle_paste_clipboard=False,
                    )
                    if not key:
                        await asyncio.sleep(0.01)
                        continue
                    if key == "CTRL_A":
                        key = "HOME"
                    elif key == "CTRL_E":
                        key = "END"
                    elif key.startswith("PASTE:"):
                        key = key[6:].replace("\r\n", "\n").replace("\r", "\n")

                    if key == "CTRL_C" or (key == "ESC" and (time.monotonic() - watch_start) >= 0.15):
                        cancel_event.set()
                        target_task.cancel()
                        return

                    if self.active_tab != "prompt":
                        if key == "LEFT":
                            self.switch_tab(-1)
                            cancel_event.set()
                            target_task.cancel()
                            return
                        elif key == "RIGHT":
                            self.switch_tab(1)
                            cancel_event.set()
                            target_task.cancel()
                            return
                        continue

                    prev_buf = self._live_buf
                    cur = self._live_cursor

                    if key == "LEFT":
                        if prev_buf == "":
                            self.switch_tab(-1)
                            cancel_event.set()
                            target_task.cancel()
                            return
                        if cur > 0:
                            self._live_cursor = cur - 1
                            self._redraw_input_line(self._live_buf, self._live_cursor)
                    elif key == "RIGHT":
                        if prev_buf == "":
                            self.switch_tab(1)
                            cancel_event.set()
                            target_task.cancel()
                            return
                        pred = self._slash_prediction(prev_buf) if cur == len(prev_buf) else ""
                        if pred:
                            self._live_buf = prev_buf + pred
                            self._live_cursor = len(self._live_buf)
                            self._update_input(prev_buf, self._live_buf, self._live_cursor)
                        elif cur < len(prev_buf):
                            self._live_cursor = cur + 1
                            self._redraw_input_line(self._live_buf, self._live_cursor)
                    elif key == "TAB":
                        pred = self._slash_prediction(prev_buf)
                        if pred:
                            self._live_buf = prev_buf + pred
                            self._live_cursor = len(self._live_buf)
                            self._update_input(prev_buf, self._live_buf, self._live_cursor)
                    elif key == "HOME":
                        self._live_cursor = 0
                        self._redraw_input_line(self._live_buf, self._live_cursor)
                    elif key == "END":
                        self._live_cursor = len(self._live_buf)
                        self._redraw_input_line(self._live_buf, self._live_cursor)
                    elif key == "CTRL_U":
                        self._live_buf = ""
                        self._live_cursor = 0
                        self._update_input(prev_buf, "", 0)
                    elif key == "BACKSPACE":
                        if cur > 0:
                            self._live_buf = prev_buf[: cur - 1] + prev_buf[cur:]
                            self._live_cursor = cur - 1
                            self._update_input(prev_buf, self._live_buf, self._live_cursor)
                    elif key == "DEL":
                        if cur < len(prev_buf):
                            self._live_buf = prev_buf[:cur] + prev_buf[cur + 1 :]
                            self._update_input(prev_buf, self._live_buf, self._live_cursor)
                    elif key in ("SHIFT_ENTER", "ALT_ENTER"):
                        self._live_buf = prev_buf[:cur] + "\n" + prev_buf[cur:]
                        self._live_cursor = cur + 1
                        self._update_input(prev_buf, self._live_buf, self._live_cursor)
                    elif key == "ENTER":
                        submitted = self._live_buf.strip()
                        self._live_buf = ""
                        self._live_cursor = 0
                        self._update_input(prev_buf, "", 0)
                        if submitted:
                            if submitted.lower().startswith("/nudge"):
                                self._nudge_hint = submitted[6:].strip()
                                self._nudge_requested = True
                                cancel_event.set()
                                target_task.cancel()
                                return
                            else:
                                self._queued_live_inputs.append(submitted)
                                self.chat_items.append(f"[dim]queued: {submitted}[/]")
                                self.render_prompt_view(self._live_buf, self._live_cursor)
                    else:
                        printable = "".join(ch for ch in key if ch.isprintable() or ch == "\n")
                        if printable:
                            self._live_buf = prev_buf[:cur] + printable + prev_buf[cur:]
                            self._live_cursor = cur + len(printable)
                            self._update_input(prev_buf, self._live_buf, self._live_cursor)

                await asyncio.sleep(0.015)
        finally:
            try:
                termios.tcsetattr(fd, termios.TCSADRAIN, old)
            except Exception:
                pass

    async def _run_prompt_interruptible(self, user_text: str, is_continuation: bool = False) -> None:
        turn_t0 = time.monotonic()
        self._live_buf = ""
        self._live_cursor = 0
        self._queued_live_inputs: List[str] = []
        current_prompt: Optional[str] = user_text

        while current_prompt is not None:
            self._nudge_requested = False
            self._nudge_hint = ""
            self._last_partial_assistant = ""
            cancel_event = asyncio.Event()
            agent_task = asyncio.create_task(self.dispatch_prompt(current_prompt))
            watcher_task = asyncio.create_task(self._watch_esc_interrupt(cancel_event, agent_task))
            current_prompt = None

            try:
                await agent_task
            except asyncio.CancelledError:
                for sp in list(self._active_spinners):
                    await self._stop_thinking_spinner(sp["id"])

                if getattr(self, "_nudge_requested", False):
                    partial = getattr(self, "_last_partial_assistant", "").strip()
                    hint = getattr(self, "_nudge_hint", "").strip()
                    if partial:
                        clean_partial = re.sub(r"<think>.*?</think>", "", partial, flags=re.DOTALL).strip()
                        if clean_partial:
                            self.chat_items.append(
                                Group(
                                    Text.from_markup(f"[dim]{self.config.active_name} (paused):[/]"),
                                    self._markdown(clean_partial),
                                )
                            )
                        self.messages.append({"role": "assistant", "content": partial})

                    self.chat_items.append(
                        f"[bold {self.colors['warn']}]⟳ Nudge — halting to second-guess before continuing...[/]"
                        + (f" [dim]({hint})[/]" if hint else "")
                    )
                    self.render_prompt_view(self._live_buf, self._live_cursor)

                    nudge_instruction = (
                        "STOP right where you are for a moment and critically second-guess your reasoning, "
                        "assumptions, and partial output so far. Check whether you missed an edge case, made an "
                        "incorrect assumption, or took a suboptimal path"
                        + (f" — specifically check: {hint}" if hint else "")
                        + ". Briefly state any correction or confirmation, then continue seamlessly from where you left off."
                    )
                    self.messages.append({"role": "user", "content": nudge_instruction})
                    current_prompt = ""
                else:
                    self.chat_items.append(
                        f"[bold {self.colors['warn']}]■ Interrupted by user (Esc)[/] [dim]— state preserved; enter follow-up to redirect.[/]"
                    )
            finally:
                cancel_event.set()
                if not watcher_task.done():
                    watcher_task.cancel()
                    try:
                        await watcher_task
                    except asyncio.CancelledError:
                        pass

            if current_prompt is None and self._queued_live_inputs:
                queued_cmd = self._queued_live_inputs.pop(0)
                if queued_cmd.startswith("/") and self.handle_slash_command(queued_cmd):
                    self.render_prompt_view(self._live_buf, self._live_cursor)
                else:
                    if self.chat_items:
                        self.chat_items.append(self._rule())
                    self.chat_items.append(self._format_user_chat_item(queued_cmd))
                    current_prompt = queued_cmd
        last_reply = next((str(m.get("content", "")) for m in reversed(self.messages) if m.get("role") == "assistant" and m.get("content")), "")
        self._notify_turn_finished(time.monotonic() - turn_t0, last_reply)


    def _ui_render_split_frame(
        self,
        title: str,
        subtitle: str,
        left_rows: List[Tuple[str, bool, str]],
        right_blocks: List[Any],
        keycaps: List[Tuple[str, str]],
        status_banner: str = "",
        left_panel_override: Optional[Any] = None,
    ) -> None:
        self._begin_sync_frame()
        try:
            sys.stdout.write("\033[H\033[?25l")
            self.render_header()
            c = self.colors
            ly = self.layout
            w = max(40, self.console.width)
            h = max(14, self.console.height)
            hdr_rows = self._header_row_count()
            body_h = max(6, h - (hdr_rows + 4))
            split_mode = str(ly.get("split_mode", "horizontal")).lower()
            ratio = max(0.20, min(0.65, float(ly.get("split_ratio", 0.36))))
            box_type = self._box_style()

            max_items = max(3, body_h - 4)
            total = len(left_rows)
            selected_idx = next((i for i, r in enumerate(left_rows) if r[1]), 0)
            scroll = max(0, min(max(0, selected_idx - max_items // 2), max(0, total - max_items)))

            if split_mode == "vertical":
                pane_inner_w = max(16, w - (2 if box_type is None else 4))
            elif split_mode == "inspector_only":
                pane_inner_w = max(16, w - 28)
            else:
                calc_left_w = max(24, min(int(w * 0.65), int(w * ratio)))
                pane_inner_w = max(16, calc_left_w - (2 if box_type is None else 4))

            left_lines: List[Any] = []
            self._last_split_hits = []
            row_cursor_y = hdr_rows + (1 if box_type is None else 2)
            pane_x_end = w if split_mode != "horizontal" else max(24, min(int(w * 0.65), int(w * ratio)))
            for idx in range(scroll, min(total, scroll + max_items)):
                self._last_split_hits.append((row_cursor_y, row_cursor_y, 1, pane_x_end, idx))
                row_cursor_y += 1
                label, is_sel, badge = left_rows[idx]
                badge_str = f"  [{badge}]" if badge else ""
                avail_w = max(6, pane_inner_w - 2 - len(badge_str))
                shown_label = (label[: avail_w - 1] + "…") if len(label) > avail_w else label
                line = Text(no_wrap=True)
                line.append("▶ " if is_sel else "  ", style=f"bold {c['accent']}" if is_sel else "dim")
                line.append(shown_label, style=f"bold {c['grad_start']}" if is_sel else "")
                if badge:
                    b_style = f"bold {c['ok']}" if badge in ("ACTIVE", "ON", "APPROVED", "AUTO") else "dim"
                    line.append(badge_str, style=b_style)
                left_lines.append(line)
            if not left_lines:
                left_lines.append(Text("  (empty)", style="dim"))

            right_renderables: List[Any] = []
            for b in right_blocks:
                if isinstance(b, str):
                    if b.startswith("#"):
                        right_renderables.append(self._markdown(b))
                    else:
                        try:
                            right_renderables.append(Text.from_markup(b))
                        except Exception:
                            right_renderables.append(Text(b))
                else:
                    right_renderables.append(b)

            if split_mode == "inspector_only":
                sel_label = left_rows[selected_idx][0] if left_rows else "none"
                bar = Text()
                bar.append(f"◀ {title} [{selected_idx + 1}/{max(1, total)}]: ", style="dim")
                bar.append(sel_label, style=f"bold {c['accent']}")
                bar.append(" ▶", style="dim")
                combined = [bar, self._rule(), *right_renderables]
                if box_type is None:
                    self.console.print(Padding(Group(*combined), (0, 1)))
                else:
                    self.console.print(Panel(
                        Group(*combined),
                        title=f"[bold]{subtitle}[/bold]",
                        border_style=c["accent"],
                        box=box_type,
                        width=w,
                        height=body_h,
                    ))
            elif split_mode == "vertical":
                top_h = max(5, min(body_h - 5, int(body_h * ratio)))
                bot_h = max(5, body_h - top_h)
                if box_type is None:
                    self.console.print(Text(f"── {title} ({total}) ──", style=f"bold {c['accent']}"))
                    self.console.print(Group(*left_lines[: max(1, top_h - 2)]))
                    self.console.print(self._rule())
                    self.console.print(Text(f"── {subtitle} ──", style="bold"))
                    self.console.print(Group(*right_renderables))
                else:
                    self.console.print(
                        Group(
                            Panel(Group(*left_lines[: max(1, top_h - 2)]), title=f"[bold]{title}[/bold] ({total})", border_style=c["accent"], box=box_type, width=w, height=top_h),
                            Panel(Group(*right_renderables), title=f"[bold]{subtitle}[/bold]", border_style="dim", box=box_type, width=w, height=bot_h),
                        )
                    )
            else:
                left_w = max(24, min(int(w * 0.65), int(w * ratio)))
                right_w = max(28, w - left_w - 1)
                grid = Table.grid(padding=(0, 0))
                grid.add_column(width=left_w)
                grid.add_column(width=1)
                grid.add_column(width=right_w)
                left_body = left_panel_override if left_panel_override is not None else Group(*left_lines)
                left_t = f"[bold]{title}[/bold] ({total})" if left_panel_override is None else f"[bold]{title}[/bold]"
                if box_type is None:
                    grid.add_row(
                        Padding(Group(Text(title if left_panel_override is not None else f"{title} ({total})", style=f"bold {c['accent']}"), self._rule(), left_body), (0, 1)),
                        "",
                        Padding(Group(Text(subtitle, style="bold"), self._rule(), *right_renderables), (0, 1)),
                    )
                else:
                    grid.add_row(
                        Panel(left_body, title=left_t, border_style=c["accent"], box=box_type, width=left_w, height=body_h),
                        "",
                        Panel(Group(*right_renderables), title=f"[bold]{subtitle}[/bold]", border_style="dim", box=box_type, width=right_w, height=body_h),
                    )
                self.console.print(grid)

            sys.stdout.write(f"\033[{h - 2};1H\033[K")
            sys.stdout.flush()
            self.console.print(self._rule(), end="")
            sys.stdout.write(f"\033[{h - 1};1H\033[K")
            sys.stdout.flush()
            if status_banner:
                ft = Text(status_banner, style=f"bold {c['ok']}")
            else:
                ft = Text("  ".join(f"[{k}] {desc}" for k, desc in keycaps), style="dim")
            ft.truncate(w - 2, overflow="ellipsis")
            self.console.print(Align.center(ft), end="", no_wrap=True)
            sys.stdout.write("\033[J")
        finally:
            self._end_sync_frame(restore_cursor=False)


    # 7. AGENTS, SKILLS & WORKFLOWS TAB
    # --------------------------------------------------------------------------
    def _prompt_provider_override(self) -> tuple[str, str, str, str]:
        choice = self.select_menu(
            "Agent Model / Provider Binding:",
            [
                "1. Inherit global default provider & model",
                "2. Ollama (local — e.g. deepseek-r1:7b, qwen2.5-coder:14b)",
                "3. Strata (local MoE engine — http://127.0.0.1:8080/v1)",
                "4. llama.cpp (local server — http://localhost:8080/v1)",
                "5. API Endpoint (Gemini / OpenAI / OpenRouter / TrustedRouter / Custom)",
            ],
            header_fn=self.render_header,
        )
        self.clear()
        self.render_header()
        if choice <= 0:
            return "", "", "", ""
        elif choice == 1:
            prov = "ollama"
            url = input("Ollama Base URL [http://localhost:11434/v1]: ").strip() or "http://localhost:11434/v1"
            model = input("Ollama Model (e.g. deepseek-r1:7b): ").strip()
            key = ""
        elif choice == 2:
            prov = "strata"
            url = input("Strata Base URL [http://127.0.0.1:8080/v1]: ").strip() or "http://127.0.0.1:8080/v1"
            model = input("Strata Model [strata]: ").strip() or "strata"
            key = ""
        elif choice == 3:
            prov = "llamacpp"
            url = input("llama.cpp Base URL [http://localhost:8080/v1]: ").strip() or "http://localhost:8080/v1"
            model = input("Model name [local-model]: ").strip() or "local-model"
            key = ""
        else:
            prov = "api"
            url = (
                input("API Base URL [https://generativelanguage.googleapis.com/v1beta/openai]: ").strip()
                or "https://generativelanguage.googleapis.com/v1beta/openai"
            )
            model = input("Model name (e.g. gemini-2.5-flash, gpt-4o): ").strip()
            key = input("API Key: ").strip()
        return prov, url.rstrip("/"), key, model

    def create_agent_wizard(self) -> None:
        self.clear()
        self.render_header()
        self.console.print("[bold]Create New Agent[/]\n")
        name = input("Agent name (e.g. deepseek-planner): ").strip().lower().replace(" ", "-")
        if not name:
            return
        desc = input("Short description: ").strip()
        sys_prompt = input("System prompt: ").strip()

        prov, base_url, api_key, model_ov = self._prompt_provider_override()

        avail_skills = list(load_skills().keys())
        self.console.print(f"[dim]Available skills: {', '.join(avail_skills) or 'none'}[/]")
        skills_raw = input("Attached skills (comma-separated, optional): ").strip()
        skills = [s.strip() for s in skills_raw.split(",") if s.strip() in avail_skills]

        ag = AgentDef(
            name=name,
            description=desc,
            system_prompt=sys_prompt,
            provider=prov,
            base_url=base_url,
            api_key=api_key,
            model=model_ov,
            skills=skills,
            type="agent",
        )
        (AGENTS_DIR / f"{name}.json").write_text(json.dumps(asdict(ag), indent=2))
        self.config.active_mode = "agent"
        self.config.active_name = name
        self.config.save()

    def edit_agent_endpoint_wizard(self, agent: AgentDef) -> None:
        prov, base_url, api_key, model_ov = self._prompt_provider_override()
        agent.provider = prov
        agent.base_url = base_url
        agent.api_key = api_key
        agent.model = model_ov
        (AGENTS_DIR / f"{agent.name}.json").write_text(json.dumps(asdict(agent), indent=2))

    def create_workflow_wizard(self) -> None:
        self.clear()
        self.render_header()
        self.console.print("[bold]Create New Multi-Agent Workflow[/]\n")
        name = input("Workflow name (e.g. r1-plan-gemini-code): ").strip().lower().replace(" ", "-")
        if not name:
            return
        desc = input("Short description: ").strip()
        agents, _ = load_agents_and_workflows()
        self.console.print("\n[dim]Available agents:[/]")
        for aname, ag in agents.items():
            prov, _, _, mod = self.resolve_endpoint(ag)
            self.console.print(f"  - {aname} ({prov}:{mod})")

        steps: List[WorkflowStep] = []
        step_num = 1
        while True:
            ag = input(f"\nStep {step_num} agent name (or Enter to finish): ").strip()
            if not ag:
                break
            if ag not in agents:
                self.console.print(
                    f"[{self.colors['err']}]Unknown agent '{ag}'. Pick from: {', '.join(agents.keys())}[/]"
                )
                continue
            instr = input(f"Step {step_num} instruction for '{ag}': ").strip()
            if not instr:
                instr = f"Execute step {step_num} on the provided context."
            steps.append(WorkflowStep(agent=ag, instruction=instr))
            step_num += 1

        if steps:
            wf = WorkflowDef(name=name, description=desc, steps=steps, type="workflow")
            (AGENTS_DIR / f"{name}.json").write_text(json.dumps(asdict(wf), indent=2))
            self.config.active_mode = "workflow"
            self.config.active_name = name
            self.config.save()

    def create_skill_wizard(self) -> None:
        self.clear()
        self.render_header()
        self.console.print("[bold]Create New Skill[/]\n")
        name = input("Skill name (e.g. python-typing): ").strip().lower().replace(" ", "-")
        if not name:
            return
        desc = input("Short description: ").strip()
        self.console.print("Format: [1] Claude SKILL.md folder (skills/<name>/SKILL.md) [2] Flat .md file: ")
        fmt_choice = input().strip()
        self.console.print("Enter skill instructions (type END on a new line to save):")
        lines: List[str] = []
        while True:
            line = input()
            if line.strip() == "END":
                break
            lines.append(line)
        if lines:
            body = "\n".join(lines).strip()
            fm = f"---\nname: {name}\ndescription: {desc or name}\n---\n\n"
            if fmt_choice == "1" or not fmt_choice:
                target_dir = Path.cwd() / "skills" / name
                target_dir.mkdir(parents=True, exist_ok=True)
                (target_dir / "SKILL.md").write_text(fm + body + "\n")
            else:
                SKILLS_DIR.mkdir(parents=True, exist_ok=True)
                (SKILLS_DIR / f"{name}.md").write_text(fm + body + "\n")
            if name not in self.config.active_skills:
                self.config.active_skills.append(name)
                self.config.save()


    def _prompt_in_pane_text(self, title: str, prompt_label: str, hint: str = "") -> Optional[str]:
        """Dedicated in-pane single-line input prompt on the left pane without breaking raw TUI."""
        buf = ""
        c = self.colors
        while True:
            left_content = [
                Text(f"▶ {title}", style=f"bold {c['accent']}"),
                self._rule(),
                Text(prompt_label, style="bold"),
                Text(f"> {buf}█", style=f"bold {c['grad_start']}"),
            ]
            if hint:
                left_content.append(Text(f"  ({hint})", style="dim"))
            left_content.append(self._rule())
            left_content.append(Text("Enter: confirm   Esc / ^X: cancel", style="dim"))

            right_blocks = [
                f"[bold {c['grad_start']}]{title} Wizard[/]",
                self._rule(),
                f"[bold]Creation Target:[/] {title.replace('NEW ', '')}",
                "[dim]Type the name slug on the left pane and press Enter.[/]",
                f"[dim]After naming, the in-pane editor will open on the left to compose instructions.[/]",
                "",
                "[bold]Controls:[/]",
                "  [bold]Enter[/]    Confirm name & open editor",
                "  [bold]Esc / ^X[/] Cancel immediately and return",
            ]
            self._ui_render_split_frame(
                title=title,
                subtitle="Step 1: Identifier",
                left_rows=[],
                right_blocks=right_blocks,
                keycaps=[("Enter", "confirm"), ("Esc/^X", "cancel")],
                left_panel_override=Group(*left_content),
            )
            key = read_key()
            if key in ("ESC", "CTRL_X"):
                return None
            elif key == "ENTER":
                cleaned = re.sub(r"[^a-zA-Z0-9_-]+", "-", buf).strip("-").lower()
                return cleaned if cleaned else None
            elif key == "BACKSPACE":
                buf = buf[:-1]
            elif len(key) == 1 and (key.isalnum() or key in ("-", "_", " ")):
                buf += key.replace(" ", "-").lower()

    def _run_in_pane_editor(
        self,
        title: str,
        filename: str,
        initial_lines: List[str],
        preview_renderer: Any,
        footer_hint: str = "Format: <agent>: <instruction>",
    ) -> Optional[List[str]]:
        """
        Runs a stylistically uniform in-pane editor dedicated entirely inside the left pane.
        - ^O: Save / WriteOut
        - ^X: Cut current line
        - ^V: Paste line / clipboard
        - Up / Down: Navigate lines
        - Enter: Insert new line
        - Backspace: Delete character / merge lines
        - Esc: Exit dialog (Save and Exit / Exit without saving / Cancel)
        """
        lines = list(initial_lines) if initial_lines else [""]
        cur_line = 0
        cut_buffer = ""
        c = self.colors

        while True:
            body_h = max(6, self.console.height - (self._header_row_count() + 4))
            max_edit_rows = max(3, body_h - 4)
            scroll_top = max(0, min(max(0, cur_line - max_edit_rows // 2), max(0, len(lines) - max_edit_rows)))

            left_content: List[Any] = []
            top_bar = Text()
            top_bar.append("  Editor (Thule)  ", style=f"bold black on {c['accent']}")
            top_bar.append(f" {filename} ", style="bold")
            left_content.append(top_bar)
            left_content.append(self._rule())

            for l_idx in range(scroll_top, min(len(lines), scroll_top + max_edit_rows)):
                is_active = (l_idx == cur_line)
                txt_line = Text()
                txt_line.append(f"{l_idx + 1:2d} ", style=f"bold {c['accent']}" if is_active else "dim")
                txt_val = lines[l_idx]
                if is_active:
                    txt_line.append(txt_val, style=f"bold {c['grad_start']}")
                    txt_line.append("█", style=f"bold {c['ok']}")
                else:
                    txt_line.append(txt_val)
                left_content.append(txt_line)

            displayed_cnt = min(len(lines), scroll_top + max_edit_rows) - scroll_top
            for _ in range(max(0, max_edit_rows - displayed_cnt)):
                left_content.append(Text("~", style="dim"))

            left_content.append(self._rule())
            left_content.append(Text(footer_hint[:38], style="dim"))

            sub_title, right_blocks = preview_renderer(lines)

            editor_keycaps = [
                ("^O", "save"),
                ("^X", "cut"),
                ("^V", "paste"),
                ("↑/↓", "line"),
                ("Enter", "newline"),
                ("Esc", "exit/cancel"),
            ]
            self._ui_render_split_frame(
                title=f"Editor: {filename}",
                subtitle=sub_title,
                left_rows=[],
                right_blocks=right_blocks,
                keycaps=editor_keycaps,
                left_panel_override=Group(*left_content),
            )

            key = read_key()
            if key == "ESC":
                # Prompt user: exit with saving, exit without saving, or cancel
                while True:
                    prompt_content = [
                        Text("▶ EXIT CONFIRMATION", style=f"bold {c['accent']}"),
                        self._rule(),
                        Text("Save changes before exiting?", style="bold"),
                        "",
                        Text("  [1] Save & Exit", style=f"bold {c['ok']}"),
                        Text("  [2] Exit without saving (Discard)", style=f"bold {c['err']}"),
                        Text("  [3] Cancel (Return to editor)", style=f"bold {c['warn']}"),
                        self._rule(),
                        Text("Choose: 1 (save), 2 (discard), 3 / Esc (cancel)", style="dim"),
                    ]
                    prompt_blocks = [
                        f"[bold {c['grad_start']}]Exit Editor: {filename}[/]",
                        self._rule(),
                        "Choose an exit option:",
                        f"  [{c['ok']}][1] / [y] / [Enter][/]  Save modifications and apply asset.",
                        f"  [{c['err']}][2] / [n] / [d][/]      Discard all changes and exit.",
                        f"  [{c['warn']}][3] / [c] / [Esc][/]    Cancel and resume editing.",
                    ]
                    self._ui_render_split_frame(
                        title=f"Exit: {filename}",
                        subtitle="Save or Discard?",
                        left_rows=[],
                        right_blocks=prompt_blocks,
                        keycaps=[("1/y", "save & exit"), ("2/n", "discard"), ("3/Esc", "cancel")],
                        left_panel_override=Group(*prompt_content),
                    )
                    act_key = read_key()
                    if act_key in ("1", "y", "Y", "s", "S", "ENTER"):
                        return lines
                    elif act_key in ("2", "n", "N", "d", "D"):
                        return None
                    elif act_key in ("3", "c", "C", "ESC", "CTRL_C"):
                        break
                continue

            elif key in ("CTRL_O", "F2"):
                return lines
            elif key in ("CTRL_X", "CTRL_K"):
                cut_buffer = lines.pop(cur_line) if len(lines) > 1 else lines[0]
                if not lines:
                    lines = [""]
                cur_line = min(cur_line, len(lines) - 1)
            elif key in ("CTRL_V", "CTRL_U") or key.startswith("PASTE:"):
                paste_text = ""
                if key.startswith("PASTE:"):
                    paste_text = key[6:]
                else:
                    for clip_cmd in (["wl-paste", "-n"], ["xclip", "-o", "-selection", "clipboard"], ["xsel", "-ob"], ["pbpaste"]):
                        try:
                            res = subprocess.run(clip_cmd, capture_output=True, text=True, timeout=0.5)
                            if res.returncode == 0 and res.stdout:
                                paste_text = res.stdout
                                break
                        except Exception:
                            pass
                    if not paste_text and cut_buffer:
                        paste_text = cut_buffer
                if paste_text:
                    clean_p = paste_text.replace("\r\n", "\n").replace("\r", "\n")
                    p_lines = clean_p.splitlines()
                    if p_lines:
                        lines[cur_line] += p_lines[0]
                        for extra in p_lines[1:]:
                            cur_line += 1
                            lines.insert(cur_line, extra)
            elif key == "UP":
                cur_line = max(0, cur_line - 1)
            elif key == "DOWN":
                cur_line = min(len(lines) - 1, cur_line + 1)
            elif key == "ENTER":
                cur_line += 1
                lines.insert(cur_line, "")
            elif key == "BACKSPACE":
                if lines[cur_line]:
                    lines[cur_line] = lines[cur_line][:-1]
                elif len(lines) > 1:
                    lines.pop(cur_line)
                    cur_line = max(0, cur_line - 1)
            elif len(key) == 1 and key.isprintable():
                lines[cur_line] += key

    def run_agents_tab(self) -> None:
        idx = 0
        filter_q = ""
        filtering = False
        status_msg = ""

        while self.active_tab == "agents":
            agents, workflows = load_agents_and_workflows()
            skills = load_skills()

            entries: List[Dict[str, Any]] = []
            for name, wf in workflows.items():
                is_act = self.config.active_mode == "workflow" and self.config.active_name == name
                entries.append({
                    "kind": "workflow",
                    "name": name,
                    "obj": wf,
                    "label": f"{'●' if is_act else '○'} {name}",
                    "badge": "ACTIVE" if is_act else "WORKFLOW",
                })
            for name, ag in agents.items():
                is_act = self.config.active_mode == "agent" and self.config.active_name == name
                entries.append({
                    "kind": "agent",
                    "name": name,
                    "obj": ag,
                    "label": f"{'●' if is_act else '○'} {name}",
                    "badge": "ACTIVE" if is_act else "AGENT",
                })
            for sname, scontent in skills.items():
                is_on = sname in self.config.active_skills
                entries.append({
                    "kind": "skill",
                    "name": sname,
                    "obj": scontent,
                    "label": f"{'✓' if is_on else '·'} @{sname}",
                    "badge": "ON" if is_on else "SKILL",
                })
            for pslug, pmeta in PLUGIN_REGISTRY.plugins.items():
                is_en = bool(pmeta.get("enabled", True))
                entries.append({
                    "kind": "plugin",
                    "name": pslug,
                    "obj": pmeta,
                    "label": f"{'⚡' if is_en else '·'} {pslug}",
                    "badge": "ON" if is_en else "OFF",
                })

            if filter_q:
                filtered = [e for e in entries if filter_q.lower() in e["name"].lower()]
                if filtered:
                    entries = filtered

            idx = idx % max(1, len(entries))
            sel = entries[idx]

            left_rows = [(e["label"], i == idx, e["badge"]) for i, e in enumerate(entries)]
            right_blocks: List[Any] = []

            if sel["kind"] == "agent":
                ag: AgentDef = sel["obj"]
                prov, b_url, _, mod = self.resolve_endpoint(ag)
                is_act = sel["badge"] == "ACTIVE"
                right_blocks.append(
                    f"[bold {self.colors['grad_start']}]{ag.name}[/]  "
                    f"[{'bold ' + self.colors['ok'] if is_act else 'dim'}][{sel['badge']}][/]"
                )
                right_blocks.append(f"[dim]{ag.description or 'No description provided.'}[/]")
                right_blocks.append(self._rule())
                right_blocks.append(f"[bold]Binding:[/]   {prov} / [bold]{mod}[/]  [dim]({'override' if (ag.provider or ag.model) else 'inherited'})[/]")
                right_blocks.append(f"[bold]Endpoint:[/]  [dim]{b_url}[/]")
                right_blocks.append(f"[bold]Skills:[/]    {', '.join('@' + s for s in ag.skills) if ag.skills else '[dim]none[/]'}")
                right_blocks.append(f"[bold]Exec Mode:[/] {self.config.execution_mode.upper()}  [dim](Shift+Tab in Prompt)[/]")
                right_blocks.append("")
                right_blocks.append(f"[bold {self.colors['accent']}]System Instructions[/]")
                right_blocks.append(Panel(ag.system_prompt or "(empty)", box=ROUNDED, border_style="dim"))
            elif sel["kind"] == "workflow":
                wf: WorkflowDef = sel["obj"]
                is_act = sel["badge"] == "ACTIVE"
                right_blocks.append(
                    f"[bold {self.colors['grad_end']}]{wf.name}[/]  "
                    f"[{'bold ' + self.colors['ok'] if is_act else 'dim'}][{sel['badge']}][/]"
                )
                right_blocks.append(f"[dim]{wf.description}[/]")
                right_blocks.append(self._rule())
                right_blocks.append(f"[bold {self.colors['accent']}]Pipeline Execution Stages ({len(wf.steps)})[/]")
                for s_i, st in enumerate(wf.steps, 1):
                    st_ag = agents.get(st.agent)
                    st_tag = f"{st_ag.provider or self.config.provider}:{st_ag.model or self.config.model}" if st_ag else "default"
                    right_blocks.append(f"  [bold {self.colors['grad_start']}]{s_i}. {st.agent}[/] [dim]({st_tag})[/]")
                    right_blocks.append(f"     [dim]{st.instruction}[/]")
            elif sel["kind"] == "skill":
                sname = sel["name"]
                sk: SkillDef = sel["obj"]
                is_on = sname in self.config.active_skills
                right_blocks.append(
                    f"[bold {self.colors['grad_start']}]@{sname}[/]  "
                    f"[{'bold ' + self.colors['ok'] if is_on else 'dim'}][{'GLOBAL ACTIVE' if is_on else 'AVAILABLE'}][/]  "
                    f"[dim][{sk.scope}][/]"
                )
                right_blocks.append(f"[dim]{sk.description}[/]")
                meta_bits = [f"Path: {sk.path}", f"Context: {sk.context_mode}"]
                if sk.user_invocable:
                    meta_bits.append(f"Slash: /{sname}")
                else:
                    meta_bits.append("Model-only")
                if sk.disable_model_invocation:
                    meta_bits.append("Manual-only")
                if sk.effort_override:
                    meta_bits.append(f"Effort: {sk.effort_override}")
                if sk.model_override:
                    meta_bits.append(f"Model: {sk.model_override}")
                right_blocks.append(f"[dim]{' | '.join(meta_bits)}[/]")
                if sk.allowed_tools:
                    right_blocks.append(f"[dim]Allowed tools: {', '.join(sk.allowed_tools)}[/]")
                if sk.paths_glob:
                    right_blocks.append(f"[dim]Paths: {', '.join(sk.paths_glob)}[/]")
                if sk.resources:
                    right_blocks.append(f"[dim]Resources: {', '.join(sk.resources[:12])}[/]")
                right_blocks.append(self._rule())
                right_blocks.append(self._markdown(sk.body))
            else:
                pslug = sel["name"]
                pmeta = sel["obj"]
                is_en = bool(pmeta.get("enabled", True))
                p_tools = [t.name for t in PLUGIN_REGISTRY.tools.values() if t.plugin == pslug]
                p_cmds = [c.name for c in PLUGIN_REGISTRY.commands.values() if c.plugin == pslug]
                right_blocks.append(
                    f"[bold {self.colors['grad_start']}]plugin:{pslug}[/]  "
                    f"[{'bold ' + self.colors['ok'] if is_en else 'dim'}][{'ENABLED' if is_en else 'DISABLED'}][/]"
                )
                right_blocks.append(f"[dim]{pmeta.get('description') or 'Custom Python plugin'}[/]")
                right_blocks.append(self._rule())
                right_blocks.append(f"[bold]Path:[/]     [dim]{pmeta.get('path', '')}[/]")
                right_blocks.append(f"[bold]Tools:[/]    {', '.join(p_tools) if p_tools else '[dim]none[/]'}")
                right_blocks.append(f"[bold]Commands:[/] {', '.join(p_cmds) if p_cmds else '[dim]none[/]'}")
                if pslug in PLUGIN_REGISTRY.errors:
                    right_blocks.append(f"[{self.colors['err']}]Load Error: {PLUGIN_REGISTRY.errors[pslug]}[/]")
                elif Path(pmeta.get("path", "")).is_file():
                    right_blocks.append("")
                    right_blocks.append(Panel(Path(pmeta["path"]).read_text()[:1200], box=ROUNDED, border_style="dim"))

            sub = f"filter: /{filter_q}_" if filtering else (f"active: {self.config.active_mode}:{self.config.active_name} · {len(agents)} agents · {len(skills)} skills")
            self._ui_render_split_frame(
                "AGENTS, WORKFLOWS & SKILLS",
                sub,
                left_rows,
                right_blocks,
                [("↑/↓", "nav"), ("Enter", "activate/toggle"), ("e", "edit endpoint"), ("n", "new agent"), ("w", "workflow"), ("s", "skill"), ("/", "filter"), ("←/→", "tabs")],
                status_banner=status_msg,
            )
            status_msg = ""

            key = read_key()
            if key == "RESIZE":
                continue
            if filtering:
                if key in ("ESC", "ENTER"):
                    filtering = False
                    if key == "ESC":
                        filter_q = ""
                elif key == "BACKSPACE":
                    filter_q = filter_q[:-1]
                elif key.startswith("PASTE:"):
                    filter_q += key[6:].replace("\r\n", " ").replace("\r", " ").replace("\n", " ")
                elif len(key) == 1 and key.isprintable():
                    filter_q += key
                continue

            if key.startswith("MOUSE_CLICK:"):
                parts_m = key.split(":")
                if len(parts_m) == 4 and parts_m[1] == "0":
                    act = self._handle_global_mouse_click(int(parts_m[2]), int(parts_m[3]))
                    if act and act.startswith("TAB:"):
                        return
                    if act and act.startswith("ROW:"):
                        clicked_i = int(act.split(":")[1])
                        if "idx" in locals():
                            idx = clicked_i
                        elif "view_idx" in locals():
                            view_idx = clicked_i
                continue
            if key == "LEFT":
                self.switch_tab(-1)
            elif key == "RIGHT":
                self.switch_tab(1)
            elif key == "UP":
                idx = (idx - 1) % len(entries)
            elif key == "DOWN":
                idx = (idx + 1) % len(entries)
            elif key == "/":
                filtering = True
                filter_q = ""
            elif key in ("w", "W"):
                w_name = self._prompt_in_pane_text("NEW WORKFLOW", "Workflow Slug Name:", "e.g. audit-and-fix")
                if not w_name:
                    status_msg = "Workflow creation cancelled"
                else:
                    template_lines = [
                        "planner: Analyze goal and author step-by-step technical plan",
                        "coder: Implement changes cleanly in the workspace",
                        "reviewer: Audit diffs for bugs, missing imports, and run tests",
                    ]
                    def workflow_preview(curr_lines: List[str]) -> tuple[str, List[Any]]:
                        avail_agents, _ = load_agents_and_workflows()
                        parsed_steps: List[tuple[str, str]] = []
                        for ln in curr_lines:
                            cl = ln.strip()
                            if not cl or cl.startswith("#"):
                                continue
                            if ":" in cl:
                                ag, inst = cl.split(":", 1)
                                parsed_steps.append((ag.strip(), inst.strip()))
                            else:
                                parsed_steps.append((cl, "Execute step on context."))
                        blocks: List[Any] = [
                            f"[bold {self.colors['grad_start']}]Workflow Live Preview & Validation[/]",
                            self._rule(),
                        ]
                        if not parsed_steps:
                            blocks.append("[dim]No steps defined yet. Type `<agent>: <instruction>` on the left.[/]")
                        else:
                            flow_str = " ➔ ".join(f"[bold {self.colors['grad_end']}]{ag}[/]" for ag, _ in parsed_steps)
                            blocks.append(f"[bold]Pipeline Flow:[/] {flow_str}")
                            blocks.append("")
                            for s_i, (ag, inst) in enumerate(parsed_steps, 1):
                                is_valid = ag in avail_agents
                                v_badge = f"[{self.colors['ok']}]✓ agent:{ag}[/]" if is_valid else f"[{self.colors['err']}]⚠ unknown agent '{ag}'[/]"
                                blocks.append(f"  [bold]{s_i}.[/] {v_badge}")
                                blocks.append(f"     [dim]{inst}[/]")
                        blocks.append(self._rule())
                        blocks.append(f"[dim]Available agents: {', '.join(sorted(avail_agents.keys()))}[/]")
                        blocks.append(f"[dim]Press ^O or F2 to write/save. Press ^X or Esc to cancel.[/]")
                        return f"Pipeline Steps: {len(parsed_steps)}", blocks

                    res_lines = self._run_in_pane_editor(
                        title="NEW WORKFLOW",
                        filename=f"{w_name}.json",
                        initial_lines=template_lines,
                        preview_renderer=workflow_preview,
                        footer_hint="Format: <agent>: <instruction>",
                    )
                    if res_lines is None:
                        status_msg = "Workflow creation cancelled"
                    else:
                        steps: List[WorkflowStep] = []
                        for ln in res_lines:
                            cl = ln.strip()
                            if not cl or cl.startswith("#"):
                                continue
                            if ":" in cl:
                                ag, inst = cl.split(":", 1)
                                steps.append(WorkflowStep(agent=ag.strip(), instruction=inst.strip()))
                            else:
                                steps.append(WorkflowStep(agent=cl, instruction="Execute step on context."))
                        if not steps:
                            status_msg = "Workflow had no valid steps — not saved"
                        else:
                            wf = WorkflowDef(name=w_name, description=f"Workflow {w_name}", steps=steps, type="workflow")
                            (AGENTS_DIR / f"{w_name}.json").write_text(json.dumps(asdict(wf), indent=2))
                            self.config.active_mode = "workflow"
                            self.config.active_name = w_name
                            self.config.save()
                            status_msg = f"Created & activated workflow '{w_name}' ({len(steps)} steps)"

            elif key in ("n", "N"):
                a_name = self._prompt_in_pane_text("NEW AGENT", "Agent Slug Name:", "e.g. rust-expert")
                if not a_name:
                    status_msg = "Agent creation cancelled"
                else:
                    template_lines = [
                        f"You are a specialized {a_name} coding assistant.",
                        "Inspect code thoroughly with `read_file`, `list_files`, and `search_files`.",
                        "Apply clean, minimal implementations and verify edge cases.",
                    ]
                    def agent_preview(curr_lines: List[str]) -> tuple[str, List[Any]]:
                        pr_text = "\n".join(curr_lines).strip()
                        blocks = [
                            f"[bold {self.colors['grad_start']}]Agent Live Specification Preview[/]",
                            self._rule(),
                            f"[bold]Name:[/]        {a_name}",
                            f"[bold]Provider:[/]    {self.config.provider} [dim](inherited)[/]",
                            f"[bold]Model:[/]       {self.config.model} [dim](inherited)[/]",
                            "",
                            f"[bold {self.colors['accent']}]System Instructions ({len(pr_text)} chars)[/]",
                            Panel(pr_text or "(empty prompt)", box=ROUNDED, border_style="dim"),
                            self._rule(),
                            "[dim]Press ^O or F2 to write/save. Press ^X or Esc to cancel.[/]",
                        ]
                        return f"Agent: {a_name}", blocks

                    res_lines = self._run_in_pane_editor(
                        title="NEW AGENT",
                        filename=f"{a_name}.json",
                        initial_lines=template_lines,
                        preview_renderer=agent_preview,
                        footer_hint="Compose system instructions",
                    )
                    if res_lines is None:
                        status_msg = "Agent creation cancelled"
                    else:
                        sys_prompt = "\n".join(res_lines).strip()
                        new_ag = AgentDef(name=a_name, description=f"Specialized {a_name} assistant", system_prompt=sys_prompt)
                        (AGENTS_DIR / f"{a_name}.json").write_text(json.dumps(asdict(new_ag), indent=2))
                        invalidate_agents_cache()
                        self.config.active_mode = "agent"
                        self.config.active_name = a_name
                        self.config.save()
                        status_msg = f"Created & activated agent '{a_name}'"

            elif key in ("s", "S"):
                s_name = self._prompt_in_pane_text("NEW SKILL", "Skill Slug Name:", "e.g. clean-architecture")
                if not s_name:
                    status_msg = "Skill creation cancelled"
                else:
                    template_lines = [
                        f"# Skill: {s_name}",
                        "- Rule 1: Write modular, idiomatic code.",
                        "- Rule 2: Ensure explicit error handling and input validation.",
                        "- Rule 3: Verify edge cases with comprehensive tests.",
                    ]
                    def skill_preview(curr_lines: List[str]) -> tuple[str, List[Any]]:
                        sk_text = "\n".join(curr_lines).strip()
                        blocks = [
                            f"[bold {self.colors['grad_start']}]Skill Markdown Preview[/]",
                            self._rule(),
                            f"[bold]Skill Identifier:[/] @{s_name}",
                            f"[bold]Target File:[/]      skills/{s_name}/SKILL.md",
                            "",
                            self._markdown(sk_text),
                            self._rule(),
                            "[dim]Press ^O or F2 to write/save. Press ^X or Esc to cancel.[/]",
                        ]
                        return f"Skill: @{s_name}", blocks

                    res_lines = self._run_in_pane_editor(
                        title="NEW SKILL",
                        filename=f"skills/{s_name}/SKILL.md",
                        initial_lines=template_lines,
                        preview_renderer=skill_preview,
                        footer_hint="Compose skill instructions in Markdown",
                    )
                    if res_lines is None:
                        status_msg = "Skill creation cancelled"
                    else:
                        body = "\n".join(res_lines).strip()
                        target_dir = Path.cwd() / "skills" / s_name
                        target_dir.mkdir(parents=True, exist_ok=True)
                        fm = f"---\nname: {s_name}\ndescription: {s_name} skill\n---\n\n"
                        (target_dir / "SKILL.md").write_text(fm + body + "\n")
                        invalidate_skills_cache()
                        if s_name not in self.config.active_skills:
                            self.config.active_skills.append(s_name)
                            self.config.save()
                        status_msg = f"Created & activated Claude skill '@{s_name}'"
            elif key in ("e", "E") and sel["kind"] == "agent":
                self.edit_agent_endpoint_wizard(sel["obj"])
                status_msg = f"Updated endpoint for {sel['name']}"
            elif key in ("ENTER", " "):
                if sel["kind"] in ("agent", "workflow"):
                    self.config.active_mode = sel["kind"]
                    self.config.active_name = sel["name"]
                    self.config.save()
                    self.messages.clear()
                    status_msg = f"Activated {sel['kind']}:{sel['name']}"
                elif sel["kind"] == "skill":
                    if sel["name"] in self.config.active_skills:
                        self.config.active_skills.remove(sel["name"])
                        status_msg = f"Disabled @{sel['name']}"
                    else:
                        self.config.active_skills.append(sel["name"])
                        status_msg = f"Enabled @{sel['name']}"
                    self.config.save()
                elif sel["kind"] == "plugin":
                    pslug = sel["name"]
                    if pslug in self.config.disabled_plugins:
                        self.config.disabled_plugins.remove(pslug)
                        status_msg = f"Enabled plugin {pslug}"
                    else:
                        self.config.disabled_plugins.append(pslug)
                        status_msg = f"Disabled plugin {pslug}"
                    self.config.save()
                    PLUGIN_REGISTRY.reload(self.config.disabled_plugins)

    # --------------------------------------------------------------------------
    # 8. ADVANCED TAB (Reasoning Traces, Context Budget & Active Prompt Inspector)
    # --------------------------------------------------------------------------
    # --------------------------------------------------------------------------
    # 7B. MCP SERVERS TAB (OBSIDIAN, ROBLOX & CUSTOM STDIO MCP SERVERS)
    # --------------------------------------------------------------------------
    def run_mcp_tab(self) -> None:
        idx = 0
        status_msg = ""

        while self.active_tab == "mcp":
            servers = list(MCP_MANAGER.clients.values())
            left_rows: List[Tuple[str, bool, str]] = []
            if not servers:
                left_rows.append(("(no MCP servers configured)", True, "EMPTY"))
            else:
                idx = idx % len(servers)
                for i, srv in enumerate(servers):
                    dot = "●" if srv.status == "ONLINE" else ("✕" if srv.status == "ERROR" else "○")
                    badge = "ACTIVE" if srv.status == "ONLINE" else srv.status
                    left_rows.append((f"{dot} {srv.raw_name}", i == idx, badge))

            right_blocks: List[Any] = []
            if servers:
                cur = servers[idx]
                st_color = (
                    self.colors["ok"]
                    if cur.status == "ONLINE"
                    else (self.colors["err"] if cur.status == "ERROR" else "dim")
                )
                right_blocks.append(
                    f"[bold {self.colors['grad_start']}]{cur.raw_name}[/]  "
                    f"[bold {st_color}][{cur.status}][/]"
                )
                if cur.server_info:
                    s_ver = cur.server_info.get("version", "")
                    s_nm = cur.server_info.get("name", cur.raw_name)
                    right_blocks.append(f"[dim]Server Info: {s_nm} {s_ver}[/]")
                right_blocks.append(self._rule())
                right_blocks.append(f"[bold]Command:[/]    [dim]{cur.command} {' '.join(cur.args)}[/]")
                right_blocks.append(f"[bold]Config:[/]     [dim]{cur.source_file or MCP_CONFIG_FILE}[/]")
                allow_rule = f"mcp:{cur.name}" in self.config.always_allow
                right_blocks.append(
                    f"[bold]Approval:[/]   {'[green]Always Allowed[/]' if allow_rule else '[dim]Prompt on tool call (press a to whitelist)[/]'}"
                )
                if cur.error:
                    right_blocks.append("")
                    right_blocks.append(Panel(f"[{self.colors['err']}]{cur.error}[/]", title="Connection Error", box=ROUNDED, border_style=self.colors["err"]))
                right_blocks.append("")
                right_blocks.append(f"[bold {self.colors['accent']}]Discovered Tools ({len(cur.tools)})[/]")
                if not cur.tools:
                    if cur.status == "DISABLED":
                        right_blocks.append("[dim]Server is disabled. Press Enter/Space to enable & connect, or 'e' to edit paths in mcp.json.[/]")
                    else:
                        right_blocks.append("[dim]No tools exposed by this server yet.[/]")
                else:
                    for t in cur.tools[:14]:
                        tname = t.get("name", "")
                        tdesc = str(t.get("description", "")).strip().splitlines()[0][:72]
                        right_blocks.append(f"  ● [bold]mcp_{cur.name}_{tname}[/] [dim]— {tdesc}[/]")
                    if len(cur.tools) > 14:
                        right_blocks.append(f"  [dim]... +{len(cur.tools) - 14} more tools[/]")
            else:
                right_blocks.append(f"[bold {self.colors['grad_start']}]Model Context Protocol (MCP)[/]")
                right_blocks.append(self._rule())
                right_blocks.append(f"Edit [bold]{MCP_CONFIG_FILE}[/] (press [bold]e[/]) to configure Obsidian, Roblox, or any stdio MCP server.")

            if MCP_MANAGER.load_errors:
                right_blocks.append("")
                right_blocks.append(f"[{self.colors['err']}]Config errors: {'; '.join(MCP_MANAGER.load_errors)}[/]")

            online_cnt = sum(1 for s in servers if s.status == "ONLINE")
            total_tools = len(MCP_MANAGER.tool_definitions())
            self._ui_render_split_frame(
                "MCP SERVERS (OBSIDIAN / ROBLOX)",
                f"{online_cnt}/{len(servers)} online · {total_tools} tools active",
                left_rows,
                right_blocks,
                [("↑/↓", "nav"), ("Enter/Space", "toggle"), ("r", "reconnect"), ("e", "edit mcp.json"), ("a", "always-allow"), ("←/→", "tabs")],
                status_banner=status_msg,
            )
            status_msg = ""

            key = read_key()
            if key == "RESIZE":
                continue
            if key.startswith("MOUSE_CLICK:"):
                parts_m = key.split(":")
                if len(parts_m) == 4 and parts_m[1] == "0":
                    act = self._handle_global_mouse_click(int(parts_m[2]), int(parts_m[3]))
                    if act and act.startswith("TAB:"):
                        return
                    if act and act.startswith("ROW:"):
                        clicked_i = int(act.split(":")[1])
                        if "idx" in locals():
                            idx = clicked_i
                        elif "view_idx" in locals():
                            view_idx = clicked_i
                continue
            if key == "LEFT":
                self.switch_tab(-1)
            elif key == "RIGHT":
                self.switch_tab(1)
            elif key == "UP" and servers:
                idx = (idx - 1) % len(servers)
            elif key == "DOWN" and servers:
                idx = (idx + 1) % len(servers)
            elif key in ("ENTER", " ") and servers:
                status_msg = MCP_MANAGER.toggle_server(servers[idx].name)
            elif key in ("r", "R"):
                MCP_MANAGER.reload()
                status_msg = "Reconnected MCP servers"
            elif key in ("e", "E"):
                cfg_target = Path(servers[idx].source_file) if (servers and servers[idx].source_file) else MCP_CONFIG_FILE
                edited = self.open_external_editor(cfg_target.read_text() if cfg_target.is_file() else "{}")
                if edited:
                    try:
                        json.loads(edited)
                        _atomic_write_text(cfg_target, edited + "\n")
                        MCP_MANAGER.reload()
                        status_msg = f"Saved & reloaded {cfg_target.name}"
                    except json.JSONDecodeError as je:
                        status_msg = f"Invalid JSON (not saved): {je}"
            elif key in ("a", "A") and servers:
                akey = f"mcp:{servers[idx].name}"
                if akey in self.config.always_allow:
                    self.config.always_allow.remove(akey)
                    status_msg = f"Removed always-allow for {akey}"
                else:
                    self.config.always_allow.append(akey)
                    status_msg = f"Always-allowed all tools on {akey}"
                self.config.save()

    def run_advanced_tab(self) -> None:
        view_idx = 0
        scroll = 0
        status_msg = ""
        views = [
            ("1 · Reasoning Traces", "THOUGHTS"),
            ("2 · Context & Tokens", "BUDGET"),
            ("3 · Active Prompt & Tools", "SCHEMA"),
            ("4 · GPU / CPU / RAM Usage", "SYSTEM"),
        ]

        while self.active_tab == "advanced":
            total_tok = self.prompt_tokens + self.completion_tokens
            ctx_limit = max(1, self.config.num_ctx)
            pct = min(100, int((total_tok / ctx_limit) * 100))

            left_rows = [(lbl, i == view_idx, bdg) for i, (lbl, bdg) in enumerate(views)]
            right_blocks: List[Any] = []

            if view_idx == 0:
                right_blocks.append(f"[bold {self.colors['grad_start']}]Captured Reasoning & Thought Blocks[/] [dim]({len(self.thoughts)} traces)[/]")
                right_blocks.append(self._rule())
                if not self.thoughts:
                    right_blocks.append("[dim]No <think> or reasoning_content blocks captured in this session yet.[/]")
                    right_blocks.append("[dim]Models like DeepSeek-R1, Qwen3, and Gemma 4 populate traces automatically.[/]")
                else:
                    shown = list(reversed(self.thoughts))[scroll : scroll + 4]
                    for i, th in enumerate(shown, scroll + 1):
                        lines = th.splitlines()
                        hdr = lines[0] if lines else f"Trace #{i}"
                        body = "\n".join(lines[1:]) if len(lines) > 1 else ""
                        right_blocks.append(f"[bold {self.colors['grad_end']}]#{i} {hdr}[/]")
                        right_blocks.append(Panel(body[:900], box=ROUNDED, border_style="dim"))
            elif view_idx == 1:
                right_blocks.append(f"[bold {self.colors['grad_start']}]Context Window & Token Allocation[/]")
                right_blocks.append(self._rule())
                bar_w = 32
                filled = min(bar_w, int((total_tok / ctx_limit) * bar_w))
                bar_str = ("█" * filled) + ("░" * (bar_w - filled))
                right_blocks.append(f"[bold]Window Usage:[/] [{self.colors['grad_start']}]{bar_str}[/]  [bold]{total_tok:,}[/] / {ctx_limit:,} tok ({pct}%)")
                right_blocks.append(f"[bold]Prompt Tokens:[/] {self.prompt_tokens:,}    [bold]Completion Tokens:[/] {self.completion_tokens:,}")
                right_blocks.append("")
                sys_est = _estimate_message_tokens(self.messages[0]) if self.messages and self.messages[0].get("role") == "system" else 0
                tool_est = sum(_estimate_message_tokens(m) for m in self.messages if m.get("role") == "tool")
                chat_est = sum(_estimate_message_tokens(m) for m in self.messages if m.get("role") in ("user", "assistant"))
                for seg_name, est in (("System + Skills + AGENTS.md", sys_est), ("Conversation Turns", chat_est), ("Tool Read/Shell Outputs", tool_est)):
                    right_blocks.append(f"  [dim]●[/] {seg_name:<28} [bold]~{est:,} tok[/]")
                right_blocks.append("")
                right_blocks.append("[dim]Tip: Run /compact in Prompt tab to summarize older turns when ctx > 75%.[/]")
            elif view_idx == 2:
                agents, _ = load_agents_and_workflows()
                ag = agents.get(self.config.active_name) or AgentDef("default", "", "")
                sys_txt = self.build_system_prompt(ag, [])
                right_blocks.append(f"[bold {self.colors['grad_start']}]Active System Prompt & Registered Tools[/]")
                right_blocks.append(self._rule())
                tool_names = [t["function"]["name"] for t in get_all_tool_definitions()]
                right_blocks.append(f"[bold]Tools ({len(tool_names)}):[/] [dim]{', '.join(tool_names)}[/]")
                right_blocks.append("")
                sys_lines = sys_txt.splitlines()[scroll : scroll + 16]
                right_blocks.append(Panel("\n".join(sys_lines), box=ROUNDED, border_style="dim"))
            else:
                # view_idx == 3: GPU / CPU / RAM Usage
                hw = get_system_hardware_info()
                right_blocks.append(f"[bold {self.colors['grad_start']}]System Hardware & Resource Telemetry[/]")
                right_blocks.append(self._rule())

                # CPU
                cpu_pct = hw["cpu_percent"]
                c_filled = min(25, int(cpu_pct * 0.25))
                c_bar = ("█" * c_filled) + ("░" * (25 - c_filled))
                c_color = self.colors["err"] if cpu_pct > 85 else (self.colors["warn"] if cpu_pct > 60 else self.colors["ok"])
                right_blocks.append(f"[bold]CPU Utilization:[/] [{c_color}]{c_bar}[/] [bold]{cpu_pct:.1f}%[/]  [dim]({hw['cpu_count_logical']} Cores / {hw['cpu_count_physical']} Physical)[/]")
                right_blocks.append(f"[dim]Load Average: 1m={hw['load_avg'][0]:.2f}  5m={hw['load_avg'][1]:.2f}  15m={hw['load_avg'][2]:.2f}[/]")
                right_blocks.append("")

                # RAM & Swap
                ram_pct = hw["ram_percent"]
                r_filled = min(25, int(ram_pct * 0.25))
                r_bar = ("█" * r_filled) + ("░" * (25 - r_filled))
                r_color = self.colors["err"] if ram_pct > 85 else (self.colors["warn"] if ram_pct > 70 else self.colors["ok"])
                right_blocks.append(f"[bold]System RAM:[/]       [{r_color}]{r_bar}[/] [bold]{hw['ram_used_gb']:.1f} GB[/] / {hw['ram_total_gb']:.1f} GB ({ram_pct:.1f}%)")
                sw_pct = hw["swap_percent"]
                s_filled = min(25, int(sw_pct * 0.25))
                s_bar = ("█" * s_filled) + ("░" * (25 - s_filled))
                right_blocks.append(f"[bold]Swap Memory:[/]      [{self.colors['warn']}]{s_bar}[/] {hw['swap_used_gb']:.1f} GB / {hw['swap_total_gb']:.1f} GB ({sw_pct:.1f}%)")
                right_blocks.append("")

                # GPU
                right_blocks.append(f"[bold {self.colors['accent']}]GPU Acceleration & Dedicated VRAM[/]")
                if not hw["gpus"]:
                    right_blocks.append("[dim]No discrete NVIDIA/AMD GPU detected via sysfs/smi. Running CPU inference mode.[/]")
                else:
                    for g_i, gpu in enumerate(hw["gpus"], 1):
                        g_pct = gpu.get("gpu_pct", 0)
                        g_filled = min(25, int(g_pct * 0.25))
                        gpu_bar = ("█" * g_filled) + ("░" * (25 - g_filled))
                        v_used = gpu.get("vram_used_mb", 0)
                        v_total = max(1.0, gpu.get("vram_total_mb", 1))
                        v_pct = min(100.0, (v_used / v_total) * 100)
                        v_filled = min(25, int(v_pct * 0.25))
                        v_bar = ("█" * v_filled) + ("░" * (25 - v_filled))
                        right_blocks.append(f"[bold]GPU #{g_i}:[/] [bold {self.colors['grad_end']}]{gpu['name']}[/]")
                        right_blocks.append(f"  Activity:  [{self.colors['ok']}]{gpu_bar}[/] [bold]{g_pct}%[/]")
                        right_blocks.append(f"  VRAM:      [{self.colors['grad_start']}]{v_bar}[/] [bold]{v_used:,.0f} MB[/] / {v_total:,.0f} MB ({v_pct:.1f}%)")
                right_blocks.append("")

                # LLM Processes
                right_blocks.append(f"[bold {self.colors['grad_start']}]Active Local Inference Processes[/]")
                if not hw["llm_processes"]:
                    right_blocks.append("[dim]No local inference process (ollama, llama-server, vllm) running on localhost.[/]")
                else:
                    for lp in hw["llm_processes"]:
                        right_blocks.append(f"  ● [bold]{lp['name']}[/] (PID: {lp['pid']}) — Memory: [bold]{lp['mem_mb']:.1f} MB[/]")

            self._ui_render_split_frame(
                "ADVANCED DIAGNOSTICS & CONTEXT",
                f"ctx: {total_tok:,}/{ctx_limit:,} ({pct}%) · {self.config.provider}/{self.config.model}",
                left_rows,
                right_blocks,
                [("1..4", "view"), ("↑/↓", "select"), ("j/k", "scroll"), ("y", "yank trace"), ("c", "clear traces"), ("←/→", "tabs")],
                status_banner=status_msg,
            )
            status_msg = ""

            key = read_key()
            if key == "RESIZE":
                continue
            if key.startswith("MOUSE_CLICK:"):
                parts_m = key.split(":")
                if len(parts_m) == 4 and parts_m[1] == "0":
                    act = self._handle_global_mouse_click(int(parts_m[2]), int(parts_m[3]))
                    if act and act.startswith("TAB:"):
                        return
                    if act and act.startswith("ROW:"):
                        clicked_i = int(act.split(":")[1])
                        if "idx" in locals():
                            idx = clicked_i
                        elif "view_idx" in locals():
                            view_idx = clicked_i
                continue
            if key == "LEFT":
                self.switch_tab(-1)
            elif key == "RIGHT":
                self.switch_tab(1)
            elif key in ("1", "2", "3", "4"):
                view_idx = int(key) - 1
                scroll = 0
            elif key == "UP":
                view_idx = (view_idx - 1) % len(views)
                scroll = 0
            elif key == "DOWN":
                view_idx = (view_idx + 1) % len(views)
                scroll = 0
            elif key == "ENTER":
                scroll = 0
            elif key == "TAB":
                view_idx = (view_idx + 1) % len(views)
                scroll = 0
            elif key in ("j", "J", "PGDN", "WHEEL_DOWN"):
                scroll += 3 if key == "PGDN" else 1
            elif key in ("k", "K", "PGUP", "WHEEL_UP"):
                scroll = max(0, scroll - (3 if key == "PGUP" else 1))
            elif key == "g":
                scroll = 0
            elif key in ("y", "Y") and self.thoughts:
                ok, info = copy_to_clipboard(self.thoughts[-1])
                status_msg = f"Copied latest thought via {info}" if ok else f"Copy failed: {info}"
            elif key in ("c", "C"):
                self.thoughts.clear()
                scroll = 0
                status_msg = "Cleared reasoning traces"

    # --------------------------------------------------------------------------
    # 9. HISTORY TAB (Saved Sessions & Action Audit Inspector)
    # --------------------------------------------------------------------------
    def run_history_tab(self) -> None:
        mode = "sessions"
        idx = 0
        filter_q = ""
        filtering = False
        status_msg = ""

        while self.active_tab == "history":
            SESSIONS_DIR.mkdir(parents=True, exist_ok=True)
            sess_files = sorted(SESSIONS_DIR.glob("*.json"), reverse=True)[:60]
            sessions_data: List[Dict[str, Any]] = []
            q_low = filter_q.strip().lower()
            for sf in sess_files:
                try:
                    d = json.loads(sf.read_text())
                    d["_path"] = sf
                    if q_low:
                        hay = f"{d.get('id', '')} {d.get('title', '')} " + " ".join(
                            _message_content_to_text(m.get("content")) for m in d.get("messages", [])
                        )
                        if q_low not in hay.lower():
                            continue
                    sessions_data.append(d)
                except Exception:
                    pass

            audit_items = list(reversed(get_history()[-40:]))

            left_rows: List[tuple[str, bool, str]] = []
            right_blocks: List[Any] = []

            if mode == "sessions":
                if not sessions_data:
                    left_rows.append(("(no saved sessions yet)", True, "EMPTY"))
                    right_blocks.append("[dim]Start chatting in the PROMPT tab — sessions auto-save after each turn.[/]")
                else:
                    idx = idx % len(sessions_data)
                    for i, sd in enumerate(sessions_data):
                        is_cur = sd.get("id") == self.session_id
                        left_rows.append((sd.get("title", "untitled"), i == idx, "ACTIVE" if is_cur else f"{len(sd.get('messages', []))}m"))

                    sel_s = sessions_data[idx]
                    msgs = sel_s.get("messages", [])
                    right_blocks.append(f"[bold {self.colors['grad_start']}]{sel_s.get('title', 'Session')}[/]")
                    right_blocks.append(
                        f"[dim]ID: {sel_s.get('id')} · Updated: {sel_s.get('updated', '')} · "
                        f"Tokens: {sel_s.get('prompt_tokens', 0) + sel_s.get('completion_tokens', 0):,}[/]"
                    )
                    right_blocks.append(self._rule())
                    for m in [x for x in msgs if x.get("role") in ("user", "assistant") and x.get("content")][:8]:
                        r_lbl = ">" if m["role"] == "user" else "AI"
                        r_col = self.colors["grad_start"] if m["role"] == "user" else self.colors["grad_end"]
                        snippet = (_message_content_to_text(m["content"]).strip().splitlines() or [""])[0][:85]
                        right_blocks.append(f"[bold {r_col}]{r_lbl}[/] {snippet}")
            else:
                if not audit_items:
                    left_rows.append(("(no tool actions logged)", True, "EMPTY"))
                    right_blocks.append("[dim]File edits, writes, and shell executions are audited here.[/]")
                else:
                    idx = idx % len(audit_items)
                    for i, it in enumerate(audit_items):
                        st = it.get("status", "INFO")
                        left_rows.append((it.get("cmd", ""), i == idx, st))

                    sel_a = audit_items[idx]
                    st = sel_a.get("status", "")
                    st_col = self.colors["ok"] if st in ("APPROVED", "AUTO") else self.colors["err"]
                    right_blocks.append(f"[bold]{sel_a.get('cmd', '')}[/]  [bold {st_col}][{st}][/]")
                    right_blocks.append(f"[dim]Time: {sel_a.get('time', '')} · Agent: {sel_a.get('agent', 'default')}[/]")
                    right_blocks.append(self._rule())
                    right_blocks.append(f"[bold]Always-allowed prefixes:[/] [dim]{', '.join(self.config.always_allow) or 'none'}[/]")
                    right_blocks.append(f"[bold]Session Checkpoints:[/] {len(self.checkpoints)} saved")
                    if sel_a.get("out"):
                        right_blocks.append("")
                        right_blocks.append(Panel(sel_a["out"][:900], box=ROUNDED, border_style="dim"))

            mode_badge = (
                f"filter: /{filter_q}_"
                if filtering
                else (
                    f"VIEW: SESSIONS{f' (filter: {filter_q})' if filter_q else ''} · '/' search"
                    if mode == "sessions"
                    else "VIEW: AUDIT LOG (press 's' for Sessions)"
                )
            )
            self._ui_render_split_frame(
                "SESSION & AUDIT HISTORY",
                mode_badge,
                left_rows,
                right_blocks,
                [("s/a", "sessions/audit"), ("/", "search"), ("↑/↓", "nav"), ("Enter", "resume"), ("e", "export .md"), ("u", "rewind cp"), ("←/→", "tabs")],
                status_banner=status_msg,
            )
            status_msg = ""

            key = read_key()
            if key == "RESIZE":
                continue
            if filtering:
                if key in ("ESC", "ENTER"):
                    filtering = False
                    if key == "ESC":
                        filter_q = ""
                elif key == "BACKSPACE":
                    filter_q = filter_q[:-1]
                    idx = 0
                elif key.startswith("PASTE:"):
                    filter_q += key[6:].replace("\r\n", " ").replace("\r", " ").replace("\n", " ")
                    idx = 0
                elif len(key) == 1 and key.isprintable():
                    filter_q += key
                    idx = 0
                continue
            if key == "/" and mode == "sessions":
                filtering = True
                idx = 0
                continue
            if key == "RESIZE":
                continue
            if key.startswith("MOUSE_CLICK:"):
                parts_m = key.split(":")
                if len(parts_m) == 4 and parts_m[1] == "0":
                    act = self._handle_global_mouse_click(int(parts_m[2]), int(parts_m[3]))
                    if act and act.startswith("TAB:"):
                        return
                    if act and act.startswith("ROW:"):
                        clicked_i = int(act.split(":")[1])
                        if "idx" in locals():
                            idx = clicked_i
                        elif "view_idx" in locals():
                            view_idx = clicked_i
                continue
            if key == "LEFT":
                self.switch_tab(-1)
            elif key == "RIGHT":
                self.switch_tab(1)
            elif key in ("s", "S"):
                mode = "sessions"
                idx = 0
            elif key in ("a", "A"):
                mode = "audit"
                idx = 0
            elif key == "UP":
                idx = max(0, idx - 1)
            elif key == "DOWN":
                idx += 1
            elif key in ("f", "F") and mode == "sessions" and sessions_data:
                chosen = sessions_data[idx % len(sessions_data)]
                self.session_id = chosen.get("id", self.session_id)
                self.messages = list(chosen.get("messages", []))
                nid = self.fork_current_session()
                status_msg = f"Forked into {self.session_name} ({nid})"
            elif key in ("n", "N") and mode == "sessions":
                self.save_session()
                self.messages.clear()
                self.chat_items.clear()
                self.session_id = datetime.now().strftime("session-%Y%m%d-%H%M%S")
                self.session_name = "session"
                self.active_tab = "prompt"
                return
            elif key in ("d", "D") and mode == "sessions" and sessions_data:
                chosen = sessions_data[idx % len(sessions_data)]
                p_del = chosen.get("_path")
                if isinstance(p_del, Path) and p_del.exists():
                    p_del.unlink(missing_ok=True)
                    status_msg = f"Deleted session {chosen.get('id', '')}"
            elif key in ("u", "U"):
                self.rewind_checkpoint()
                self.active_tab = "prompt"
                return
            elif key in ("e", "E") and mode == "sessions" and sessions_data:
                sel_s = sessions_data[idx % len(sessions_data)]
                out_p = Path.cwd() / f"{sel_s.get('id', 'session')}.md"
                lines = [f"# {sel_s.get('title', 'Thule Session')}\n"]
                for m in sel_s.get("messages", []):
                    if m.get("role") in ("user", "assistant") and m.get("content"):
                        lines.append(f"## {m['role'].capitalize()}\n\n{_message_content_to_text(m['content'])}\n")
                out_p.write_text("\n".join(lines))
                status_msg = f"Exported to {out_p.name}"
            elif key == "ENTER" and mode == "sessions" and sessions_data:
                chosen = sessions_data[idx % len(sessions_data)]
                self.session_id = chosen.get("id", self.session_id)
                self.messages = chosen.get("messages", [])
                self.prompt_tokens = chosen.get("prompt_tokens", 0)
                self.completion_tokens = chosen.get("completion_tokens", 0)
                self._last_request_prompt_tokens = self.estimate_convo_tokens(self.messages)
                self.chat_items.clear()
                self.scroll_offset = 0
                self._invalidate_prompt_screen()
                for m in self.messages:
                    role = m.get("role")
                    content = _message_content_to_text(m.get("content")).strip()
                    if role == "user" and content:
                        if self.chat_items:
                            self.chat_items.append(self._rule())
                        self.chat_items.append(self._format_user_chat_item(content))
                    elif role == "assistant" and content:
                        self.chat_items.append(f"[{self.colors['grad_start']}]{self.config.active_name}:[/]")
                        self.chat_items.append(self._markdown(content))
                self.active_tab = "prompt"
                return

    # --------------------------------------------------------------------------
    # 10. SETTINGS TAB (Unified Split-Pane Config & Endpoint Probe)
    # --------------------------------------------------------------------------
    def run_settings_tab(self) -> None:
        expanded_cat = 0
        idx = 0
        probe_status = "idle ('p' to probe)"
        status_msg = ""

        while self.active_tab == "settings":
            themes = load_themes()
            theme_names = list(themes.keys())
            if self.config.theme not in theme_names:
                self.config.theme = "default"

            plugin_cnt = len(PLUGIN_REGISTRY.plugins)
            store_repo_disp = self.config.plugin_store_repo or DEFAULT_PLUGIN_STORE_REPO

            categories: List[Tuple[str, List[Dict[str, Any]]]] = [
                ("Model & Provider", [
                    {"key": "provider", "label": "Provider", "val": self.config.provider, "default": "ollama", "desc": "Inference backend adapter (ollama, strata, llamacpp, lmstudio, openrouter, trustedrouter, gemini, openai)."},
                    {"key": "base_url", "label": "Base URL", "val": self.config.base_url, "default": "http://localhost:11434/v1", "desc": "OpenAI-compatible /v1 endpoint URL."},
                    {"key": "model", "label": "Model", "val": self.config.model, "default": "qwen3:8b", "desc": "Default model identifier for chat & tool calls."},
                    {"key": "api_key", "label": "API Key", "val": "***" if self.config.api_key else "(none)", "default": "(none)", "desc": "Bearer token for active cloud provider."},
                    {"key": "openrouter_api_key", "label": "OpenRouter API Key", "val": "***" if self._get_openrouter_api_key() else "(none)", "default": "(none)", "desc": "Saved OpenRouter API key (persists across provider switches; enables OpenRouter models in /models)."},
                    {"key": "trustedrouter_api_key", "label": "TrustedRouter API Key", "val": "***" if self._get_trustedrouter_api_key() else "(none)", "default": "(none)", "desc": "Saved TrustedRouter API key (persists across provider switches; enables TrustedRouter models in /models)."},
                    {"key": "temperature", "label": "Temperature", "val": str(self.config.temperature), "default": "0.2", "desc": "Sampling temperature (0.0 = deterministic, higher = creative)."},
                    {"key": "num_ctx", "label": "Context Window", "val": str(self.config.num_ctx), "default": "32768", "desc": "Context size in tokens (Space cycles presets, Enter edits)."},
                    {"key": "max_tokens", "label": "Max Output", "val": str(self.config.max_tokens), "default": "4096", "desc": "Maximum completion tokens per turn."},
                    {"key": "connect", "label": "Endpoint Wizard", "val": "/connect", "default": "wizard", "desc": "Run backend discovery and model picker."},
                ]),
                ("Reasoning & Thoughts", [
                    {"key": "thinking_level", "label": "Thinking Depth", "val": self.config.thinking_level.upper(), "default": "MEDIUM", "desc": "Reasoning effort sent to model (OFF, LOW, MEDIUM, HIGH)."},
                    {"key": "summarize_thoughts", "label": "Thought Summaries", "val": "ON" if self.config.summarize_thoughts else "OFF", "default": "ON", "desc": "Summarize raw <think> traces into crisp 1-line updates."},
                    {"key": "thought_summary_provider", "label": "Summary Provider", "val": self.config.thought_summary_provider or "(same)", "default": "(same)", "desc": "Provider for thought summarization (any provider, blank = active)."},
                    {"key": "thought_summary_model", "label": "Summary Model", "val": self.config.thought_summary_model or "(auto small)", "default": "(auto small)", "desc": "Small/fast model for thought summaries (e.g. qwen3:1.7b, gemini-2.5-flash)."},
                    {"key": "thought_summary_base_url", "label": "Summary Base URL", "val": self.config.thought_summary_base_url or "(preset)", "default": "(preset)", "desc": "Optional custom /v1 URL for the thought summary provider."},
                    {"key": "thought_summary_api_key", "label": "Summary API Key", "val": "***" if self.config.thought_summary_api_key else "(inherit)", "default": "(inherit)", "desc": "Optional API key for the thought summary provider."},
                ]),
                ("Safety & Verification", [
                    {"key": "execution_mode", "label": "Execution Mode", "val": self.config.execution_mode.upper(), "default": "BUILD", "desc": "AUTO (adaptive), DEFAULT, BUILD (edits enabled), or PLAN (read-only)."},
                    {"key": "permission_mode", "label": "Permission Mode", "val": self.config.permission_mode.upper(), "default": "ASK", "desc": "Tool approval policy: ASK, AUTO-EDIT, or YOLO."},
                    {"key": "auto_approve", "label": "Auto-Approve Edits", "val": "ON" if self.config.auto_approve else "OFF", "default": "OFF", "desc": "Skip confirmation prompts for file edits (shell commands still prompt)."},
                    {"key": "auto_commit", "label": "Git Auto-Commit", "val": "ON" if self.config.auto_commit else "OFF", "default": "OFF", "desc": "Automatically commit each approved file edit locally."},
                    {"key": "auto_verify_on_edit", "label": "Post-Edit Checks", "val": "ON" if self.config.auto_verify_on_edit else "OFF", "default": "ON", "desc": "Run fast syntax/lint diagnostics after file edits and report errors inline."},
                    {"key": "auto_verify_gate", "label": "Verify Gate (.thule)", "val": "ON" if self.config.auto_verify_gate else "OFF", "default": "OFF", "desc": "Run .thule/verify.json checks before finishing build turns."},
                    {"key": "tool_output_decay_turns", "label": "Tool Output Decay", "val": f"{self.config.tool_output_decay_turns} turns", "default": "4 turns", "desc": "Collapse old verbose tool outputs after N turns to save context."},
                    {"key": "command_timeout", "label": "Shell Timeout", "val": f"{self.config.command_timeout}s", "default": "60s", "desc": "Maximum seconds a shell command may run."},
                    {"key": "clear_allow", "label": "Always-Allow Rules", "val": f"{len(self.config.always_allow)} rules", "default": "0 rules", "desc": "Clear persisted tool/command prefix approvals."},
                ]),
                ("Appearance & UI", [
                    {"key": "theme", "label": "Visual Theme", "val": self.config.theme, "default": "default", "desc": f"Cycle themes from {THEMES_DIR} (Space/Enter)."},
                    {"key": "theme_editor", "label": "Theme Studio", "val": "Open Editor", "default": "-", "desc": "Edit colors, borders, diff style (split/unified), and layout."},
                    {"key": "show_sidebar", "label": "Right Sidebar", "val": "ON" if self.config.show_sidebar else "OFF", "default": "ON", "desc": "Show OpenCode-style right sidebar (roadmap, context, modified files) when wide."},
                    {"key": "sticky_topbar", "label": "Sticky Topbar & Scroll", "val": "ON" if self.config.sticky_topbar else "OFF", "default": "OFF", "desc": "Pin topbar permanently and use accelerated, cached viewport scrolling (/topbar)."},
                    {"key": "stream", "label": "Stream Responses", "val": "ON" if self.config.stream else "OFF", "default": "ON", "desc": "Stream assistant tokens live to the terminal."},
                    {"key": "mouse_support", "label": "Mouse Support", "val": "ON" if self.config.mouse_support else "OFF", "default": "ON", "desc": "Enable mouse clicks on tabs, lists, and menus."},
                ]),
                ("Web & Search", [
                    {"key": "web_search_privacy", "label": "Privacy Mode", "val": "ON" if self.config.web_search_privacy else "OFF", "default": "OFF", "desc": "Route web search through SearXNG/SOCKS5 proxy with query gatekeeper."},
                    {"key": "web_search_mode", "label": "Search Policy", "val": self.config.web_search_mode.upper(), "default": "AUTO", "desc": "Web tool policy: AUTO, FILTERED, ASK, or OFF."},
                    {"key": "web_search_backend", "label": "Search Backend", "val": self.config.web_search_backend.upper(), "default": "AUTO", "desc": "Backend: AUTO, BRAVE, TAVILY, SEARXNG, or DDG."},
                    {"key": "web_search_eagerness", "label": "Search Eagerness", "val": self.config.web_search_eagerness.upper(), "default": "HIGH", "desc": "How proactively the model searches for current facts (LOW, MEDIUM, HIGH)."},
                    {"key": "web_search_api_key", "label": "Search API Key", "val": "***" if self.config.web_search_api_key else "(none)", "default": "(none)", "desc": "Brave or Tavily API key."},
                    {"key": "web_search_searxng_url", "label": "SearXNG URL", "val": self.config.web_search_searxng_url or "(none)", "default": "(none)", "desc": "Self-hosted SearXNG base URL."},
                    {"key": "web_search_proxy", "label": "Web Proxy", "val": self.config.web_search_proxy or "(none)", "default": "(none)", "desc": "SOCKS5/Tor/VPN proxy URL."},
                    {"key": "web_search_gatekeeper_model", "label": "Gatekeeper Model", "val": self.config.web_search_gatekeeper_model or "(heuristics)", "default": "(heuristics)", "desc": "Optional small model to vet search queries."},
                ]),
                ("Plugins & Alerts", [
                    {"key": "plugin_store", "label": "Plugin Store", "val": f"{plugin_cnt} installed", "default": "Open", "desc": "Browse, install, update, and configure plugins."},
                    {"key": "plugin_store_repo", "label": "Store Repo", "val": store_repo_disp, "default": DEFAULT_PLUGIN_STORE_REPO, "desc": "GitHub repository for plugin catalog."},
                    {"key": "plugin_store_branch", "label": "Store Branch", "val": self.config.plugin_store_branch or "main", "default": "main", "desc": "Branch or tag used when fetching plugins."},
                    {"key": "plugin_store_token", "label": "GitHub Token", "val": "***" if self.config.plugin_store_token else "(none)", "default": "(none)", "desc": "Optional token for private repos / higher rate limits."},
                    {"key": "auto_docs_skills", "label": "Docs & Skills Lookup", "val": "ON" if self.config.auto_docs_skills else "OFF", "default": "ON", "desc": "Allow AI to consult Docs/ and Skills/ on demand."},
                    {"key": "notify_long_turns", "label": "Long-Turn Alerts", "val": "ON" if self.config.notify_long_turns else "OFF", "default": "OFF", "desc": "Bell/desktop notification when a turn exceeds threshold."},
                    {"key": "notify_threshold_sec", "label": "Alert Threshold", "val": f"{self.config.notify_threshold_sec}s", "default": "15s", "desc": "Seconds before firing a long-turn alert."},
                ]),
            ]

            flat_rows: List[Dict[str, Any]] = []
            for c_i, (c_name, c_items) in enumerate(categories):
                is_open = (c_i == expanded_cat)
                glyph = "▾" if is_open else "▸"
                flat_rows.append({"kind": "cat", "cat_idx": c_i, "label": f"{glyph} [{c_i+1}] {c_name}", "val": f"{len(c_items)}", "items": c_items})
                if is_open:
                    for it in c_items:
                        flat_rows.append({"kind": "item", "cat_idx": c_i, "item": it, "label": f"   {it['label']}", "val": it["val"]})

            idx = idx % len(flat_rows)
            cur_row = flat_rows[idx]
            c = self.colors

            left_rows = [(r["label"], i == idx, r["val"]) for i, r in enumerate(flat_rows)]
            if cur_row["kind"] == "cat":
                c_items = cur_row["items"]
                cat_tbl = Table(box=self._table_box(), border_style=self._border_color(), header_style="bold", padding=(0, 1), expand=True)
                cat_tbl.add_column("Setting", no_wrap=True)
                cat_tbl.add_column("Value", overflow="ellipsis")
                for it in c_items:
                    cat_tbl.add_row(it["label"], str(it["val"]))
                right_blocks: List[Any] = [
                    f"[bold {c['grad_start']}]{categories[cur_row['cat_idx']][0]}[/]  [dim]({len(c_items)} settings)[/]",
                    self._rule(),
                    cat_tbl,
                    "",
                    f"[dim]Press Enter to toggle category · 1-6 or Tab to switch[/]",
                ]
            else:
                cur = cur_row["item"]
                right_blocks = [
                    f"[bold {c['grad_start']}]{cur['label']}[/]  [dim]config.{cur['key']}[/]",
                    self._rule(),
                    f"  [dim]Value:[/]    [{c['accent']}]{cur['val']}[/]",
                    f"  [dim]Default:[/]  [dim]{cur['default']}[/]",
                    "",
                    f"  {cur['desc']}",
                    "",
                    self._rule(),
                    f"  [dim]Probe:[/]    {probe_status}",
                    f"  [dim]Config:[/]   [dim]{CONFIG_FILE}[/]",
                ]

            self._ui_render_split_frame(
                "SETTINGS",
                f"{self.config.provider} · {self.config.model}",
                left_rows,
                right_blocks,
                [("↑/↓", "nav"), ("Enter/Space", "toggle/edit"), ("1-6/Tab", "category"), ("p", "probe"), ("←/→", "tabs")],
                status_banner=status_msg,
            )
            status_msg = ""

            key = read_key()
            if key == "RESIZE":
                continue
            if key in ("1", "2", "3", "4", "5", "6"):
                expanded_cat = int(key) - 1
                idx = next((i for i, r in enumerate(flat_rows) if r["kind"] == "cat" and r["cat_idx"] == expanded_cat), 0)
                continue
            if key == "TAB":
                expanded_cat = (expanded_cat + 1) % len(categories)
                idx = next((i for i, r in enumerate(flat_rows) if r["kind"] == "cat" and r["cat_idx"] == expanded_cat), 0)
                continue
            if key.startswith("MOUSE_CLICK:"):
                parts_m = key.split(":")
                if len(parts_m) == 4 and parts_m[1] == "0":
                    act = self._handle_global_mouse_click(int(parts_m[2]), int(parts_m[3]))
                    if act and act.startswith("TAB:"):
                        return
                    if act and act.startswith("ROW:"):
                        clicked_i = int(act.split(":")[1])
                        if 0 <= clicked_i < len(flat_rows):
                            idx = clicked_i
                            if flat_rows[clicked_i]["kind"] == "cat":
                                c_i = flat_rows[clicked_i]["cat_idx"]
                                expanded_cat = -1 if expanded_cat == c_i else c_i
                            elif flat_rows[clicked_i]["item"]["key"] == "plugin_store":
                                self.run_plugin_store()
                continue
            if key == "LEFT":
                self.switch_tab(-1)
            elif key == "RIGHT":
                self.switch_tab(1)
            elif key == "UP":
                idx = (idx - 1) % len(flat_rows)
            elif key == "DOWN":
                idx = (idx + 1) % len(flat_rows)
            elif key in ("p", "P"):
                ok, mods, msg = self._fetch_models_for(self.config.base_url, self.config.api_key)
                probe_status = f"[{c['ok'] if ok else c['err']}]{msg}[/]"
                status_msg = msg
            elif key in ("ENTER", " "):
                if cur_row["kind"] == "cat":
                    c_i = cur_row["cat_idx"]
                    expanded_cat = -1 if expanded_cat == c_i else c_i
                    continue
                cur = cur_row["item"]
                k = cur["key"]
                if k == "theme":
                    self.config.theme = theme_names[(theme_names.index(self.config.theme) + 1) % len(theme_names)]
                    self.console = Console(theme=self._rich_theme())
                    self._invalidate_prompt_screen()
                elif k == "theme_editor":
                    self.open_theme_editor(self.config.theme)
                    continue
                elif k == "show_sidebar":
                    self.config.show_sidebar = not self.config.show_sidebar
                    self._invalidate_prompt_screen()
                elif k == "sticky_topbar":
                    self.config.sticky_topbar = not self.config.sticky_topbar
                    self.scroll_offset = 0
                    self._invalidate_prompt_screen()
                elif k == "execution_mode":
                    self._cycle_execution_mode()
                elif k == "summarize_thoughts":
                    self.config.summarize_thoughts = not self.config.summarize_thoughts
                elif k == "thought_summary_provider":
                    provs = [""] + list(KNOWN_PROVIDERS)
                    cur_p = self.config.thought_summary_provider
                    self.config.thought_summary_provider = provs[(provs.index(cur_p) + 1) % len(provs)] if cur_p in provs else ""
                elif k == "thought_summary_model":
                    self.config.thought_summary_model = self._prompt_line_field("Thought Summary Model (blank = auto small)", self.config.thought_summary_model).strip()
                elif k == "thought_summary_base_url":
                    self.config.thought_summary_base_url = self._prompt_line_field("Thought Summary Base URL (blank = preset)", self.config.thought_summary_base_url).strip().rstrip("/")
                elif k == "thought_summary_api_key":
                    self.config.thought_summary_api_key = self._prompt_line_field("Thought Summary API Key (blank = inherit)", self.config.thought_summary_api_key, mask=True)
                elif k == "auto_verify_on_edit":
                    self.config.auto_verify_on_edit = not self.config.auto_verify_on_edit
                elif k == "auto_verify_gate":
                    self.config.auto_verify_gate = not self.config.auto_verify_gate
                elif k == "tool_output_decay_turns":
                    val = self._prompt_line_field("Collapse tool outputs older than N turns (0 = off)", str(self.config.tool_output_decay_turns))
                    try:
                        self.config.tool_output_decay_turns = max(0, int(val))
                    except ValueError:
                        pass
                elif k == "plugin_store":
                    self.run_plugin_store()
                    continue
                elif k == "plugin_store_repo":
                    val = self._prompt_line_field("Plugin Store GitHub Repo (owner/repo or URL)", self.config.plugin_store_repo or DEFAULT_PLUGIN_STORE_REPO)
                    self.config.plugin_store_repo = val.strip() or DEFAULT_PLUGIN_STORE_REPO
                    PLUGIN_STORE._catalog_fetched_at = 0.0
                    status_msg = f"Plugin Store repo: {self.config.plugin_store_repo}"
                elif k == "plugin_store_branch":
                    val = self._prompt_line_field("Plugin Store Branch", self.config.plugin_store_branch or "main")
                    if val:
                        self.config.plugin_store_branch = val.strip()
                        PLUGIN_STORE._catalog_fetched_at = 0.0
                elif k == "plugin_store_token":
                    self.config.plugin_store_token = self._prompt_line_field("GitHub Store Token (optional)", self.config.plugin_store_token, mask=True)
                elif k == "provider":
                    provs = list(KNOWN_PROVIDERS)
                    prev_prov = self.config.provider
                    cur_i = provs.index(prev_prov) if prev_prov in provs else 0
                    next_prov = provs[(cur_i + 1) % len(provs)]
                    prev_preset = next((p for p in PROVIDER_PRESETS if p["id"] == prev_prov), None)
                    next_preset = next((p for p in PROVIDER_PRESETS if p["id"] == next_prov), None)
                    self.config.provider = next_prov
                    if next_preset and (not self.config.base_url or (prev_preset and self.config.base_url.rstrip("/") == prev_preset["url"].rstrip("/"))):
                        self.config.base_url = next_preset["url"].rstrip("/")
                    if next_prov == "openrouter":
                        or_k = self._get_openrouter_api_key()
                        if or_k:
                            self.config.api_key = or_k
                    elif next_prov == "trustedrouter":
                        tr_k = self._get_trustedrouter_api_key()
                        if tr_k:
                            self.config.api_key = tr_k
                    elif next_prov in LOCAL_PROVIDERS:
                        self.config.api_key = ""
                elif k == "base_url":
                    val = self._prompt_line_field("Base URL", self.config.base_url)
                    if val:
                        self.config.base_url = val.rstrip("/")
                elif k == "model":
                    val = self._prompt_line_field("Model", self.config.model)
                    if val:
                        self.config.model = val
                elif k == "api_key":
                    self.config.api_key = self._prompt_line_field("API Key", self.config.api_key, mask=True)
                    if self.config.provider == "openrouter" and self.config.api_key:
                        self.config.openrouter_api_key = self.config.api_key
                    elif self.config.provider == "trustedrouter" and self.config.api_key:
                        self.config.trustedrouter_api_key = self.config.api_key
                elif k == "openrouter_api_key":
                    val = self._prompt_line_field("OpenRouter API Key", self._get_openrouter_api_key(), mask=True)
                    self.config.openrouter_api_key = val.strip()
                    if val.strip():
                        os.environ["OPENROUTER_API_KEY"] = val.strip()
                    if self.config.provider == "openrouter":
                        self.config.api_key = val.strip()
                elif k == "trustedrouter_api_key":
                    val = self._prompt_line_field("TrustedRouter API Key", self._get_trustedrouter_api_key(), mask=True)
                    self.config.trustedrouter_api_key = val.strip()
                    if val.strip():
                        os.environ["TRUSTEDROUTER_API_KEY"] = val.strip()
                    if self.config.provider == "trustedrouter":
                        self.config.api_key = val.strip()
                elif k == "stream":
                    self.config.stream = not self.config.stream
                elif k == "auto_approve":
                    self.config.auto_approve = not self.config.auto_approve
                elif k == "auto_commit":
                    self.config.auto_commit = not self.config.auto_commit
                elif k == "thinking_level":
                    cur_i = THINKING_LEVELS.index(self.config.thinking_level) if self.config.thinking_level in THINKING_LEVELS else 2
                    self.config.thinking_level = THINKING_LEVELS[(cur_i + 1) % len(THINKING_LEVELS)]
                elif k == "auto_docs_skills":
                    self.config.auto_docs_skills = not self.config.auto_docs_skills
                elif k == "permission_mode":
                    modes = ["ask", "auto-edit", "yolo"]
                    nxt = modes[(modes.index(self.config.permission_mode) + 1) % len(modes)] if self.config.permission_mode in modes else "ask"
                    self.config.permission_mode = nxt
                    self.config.auto_approve = nxt in ("auto-edit", "yolo")
                elif k == "web_search_privacy":
                    self.config.web_search_privacy = not self.config.web_search_privacy
                    tr_s = self._resolve_web_transport()
                    if self.config.web_search_privacy and not tr_s["ready"]:
                        status_msg = "Privacy Mode ON — set SearXNG URL or Web Proxy below!"
                elif k == "web_search_mode":
                    w_modes = ["auto", "filtered", "ask", "off"]
                    self.config.web_search_mode = w_modes[(w_modes.index(self.config.web_search_mode) + 1) % len(w_modes)] if self.config.web_search_mode in w_modes else "auto"
                elif k == "web_search_backend":
                    bks = ["auto", "brave", "tavily", "searxng", "ddg"]
                    self.config.web_search_backend = bks[(bks.index(self.config.web_search_backend) + 1) % len(bks)] if self.config.web_search_backend in bks else "auto"
                elif k == "web_search_api_key":
                    self.config.web_search_api_key = self._prompt_line_field("Brave / Tavily API Key", self.config.web_search_api_key, mask=True)
                elif k == "web_search_searxng_url":
                    self.config.web_search_searxng_url = self._prompt_line_field("SearXNG Base URL", self.config.web_search_searxng_url).rstrip("/")
                elif k == "web_search_proxy":
                    self.config.web_search_proxy = self._prompt_line_field("Web Proxy URL (e.g. socks5h://127.0.0.1:9050)", self.config.web_search_proxy)
                elif k == "web_search_eagerness":
                    e_lvls = ["low", "medium", "high"]
                    self.config.web_search_eagerness = e_lvls[(e_lvls.index(self.config.web_search_eagerness) + 1) % len(e_lvls)] if self.config.web_search_eagerness in e_lvls else "high"
                elif k == "web_search_gatekeeper_model":
                    self.config.web_search_gatekeeper_model = self._prompt_line_field("Gatekeeper Model (blank = heuristics only)", self.config.web_search_gatekeeper_model)
                elif k == "notify_long_turns":
                    self.config.notify_long_turns = not self.config.notify_long_turns
                elif k == "notify_threshold_sec":
                    val = self._prompt_line_field("Notification Threshold (seconds)", str(self.config.notify_threshold_sec))
                    try:
                        self.config.notify_threshold_sec = max(1, int(val))
                    except ValueError:
                        pass
                elif k == "mouse_support":
                    self.config.mouse_support = not self.config.mouse_support
                    if self._in_alt_screen:
                        _write_stdout_all("\033[?1000h\033[?1006h" if self.config.mouse_support else "\033[?1006l\033[?1000l")
                elif k == "temperature":
                    val = self._prompt_line_field("Temperature (0.0 - 2.0)", str(self.config.temperature))
                    try:
                        self.config.temperature = float(val)
                    except ValueError:
                        pass
                elif k == "num_ctx":
                    if key == " ":
                        ladder = [8192, 16384, 32768, 65536]
                        self.config.num_ctx = ladder[(ladder.index(self.config.num_ctx) + 1) % len(ladder)] if self.config.num_ctx in ladder else 32768
                    else:
                        val = self._prompt_line_field("Context Size (num_ctx)", str(self.config.num_ctx))
                        try:
                            self.config.num_ctx = int(val)
                        except ValueError:
                            pass
                elif k == "max_tokens":
                    val = self._prompt_line_field("Max Output Tokens", str(self.config.max_tokens))
                    try:
                        self.config.max_tokens = int(val)
                    except ValueError:
                        pass
                elif k == "command_timeout":
                    val = self._prompt_line_field("Shell Command Timeout (seconds)", str(self.config.command_timeout))
                    try:
                        self.config.command_timeout = max(5, int(val))
                    except ValueError:
                        pass
                elif k == "connect":
                    self.run_setup()
                elif k == "clear_allow":
                    self.config.always_allow.clear()
                    status_msg = "Cleared always-allow rules"
                self.config.save()

    # --------------------------------------------------------------------------
    # 10b. PLUGIN STORE (Manage Plugins, Configure Plugins, GitHub Updates)
    # --------------------------------------------------------------------------
    def _prompt_plugin_store_repo(self) -> str:
        val = self._prompt_line_field(
            "GitHub Plugin Store Repo (owner/repo, URL, or local path)",
            self.config.plugin_store_repo,
        )
        self.config.plugin_store_repo = val.strip()
        if self.config.plugin_store_repo:
            br = self._prompt_line_field("Branch", self.config.plugin_store_branch or "main")
            if br:
                self.config.plugin_store_branch = br.strip()
        self.config.save()
        PLUGIN_STORE._catalog_fetched_at = 0.0
        return f"Store repo set to {self.config.plugin_store_repo or '(none)'}"

    def run_plugin_store(self, initial_section: Optional[str] = None) -> None:
        """Plugin Store entry view: Left hand has 'Manage Plugins' & 'Configure Plugins', Right hand has Tooltips."""
        if initial_section == "manage":
            self._run_manage_plugins()
            return
        if initial_section == "configure":
            self._run_configure_plugins()
            return

        idx = 0
        status_msg = ""
        updates_map: Dict[str, Dict[str, Any]] = {}
        catalog: List[Dict[str, Any]] = []
        store_status = "not configured (press 'g' to set GitHub repo)"

        if self.config.plugin_store_repo:
            ok_c, catalog, store_status = PLUGIN_STORE.fetch_catalog(
                self.config.plugin_store_repo,
                branch=self.config.plugin_store_branch,
                token=self.config.plugin_store_token,
                force=False,
            )
            if ok_c:
                updates_map = PLUGIN_STORE.check_updates(catalog)

        while True:
            PLUGIN_REGISTRY.reload(self.config.disabled_plugins)
            inst_count = len(PLUGIN_REGISTRY.plugins)
            cfg_count = sum(1 for slug in PLUGIN_REGISTRY.plugins if PLUGIN_REGISTRY.settings.get(slug))
            upd_count = len(updates_map)
            avail_count = sum(1 for e in catalog if e.get("slug") not in PLUGIN_REGISTRY.plugins)

            manage_badge = f"{inst_count} inst · {upd_count} upd" if upd_count else f"{inst_count} installed"
            cfg_badge = f"{cfg_count} configurable"

            left_rows = [
                ("Manage Plugins", idx == 0, manage_badge),
                ("Configure Plugins", idx == 1, cfg_badge),
            ]

            c = self.colors
            repo_disp = self.config.plugin_store_repo or "(not configured)"
            br_disp = self.config.plugin_store_branch or "main"

            if idx == 0:
                inst_tbl = Table(box=self._table_box(), border_style=self._border_color(), header_style="bold", padding=(0, 1), expand=True)
                inst_tbl.add_column("Plugin", no_wrap=True)
                inst_tbl.add_column("Ver", width=8, no_wrap=True)
                inst_tbl.add_column("State", width=8, no_wrap=True)
                inst_tbl.add_column("Update", width=10, no_wrap=True)
                if PLUGIN_REGISTRY.plugins:
                    for slug, pmeta in sorted(PLUGIN_REGISTRY.plugins.items()):
                        is_dis = slug in self.config.disabled_plugins
                        st_txt = Text("OFF", style="dim") if is_dis else Text("ON", style=c["ok"])
                        upd_info = updates_map.get(slug)
                        upd_txt = Text(upd_info.get("version", "upd"), style=c["warn"]) if upd_info else Text("-", style="dim")
                        inst_tbl.add_row(slug, str(pmeta.get("version", "?")), st_txt, upd_txt)
                else:
                    inst_tbl.add_row("[dim](none installed)[/]", "-", "-", "-")

                avail_list = [e for e in catalog if e.get("slug") not in PLUGIN_REGISTRY.plugins]
                avail_tbl = Table(box=self._table_box(), border_style=self._border_color(), header_style="bold", padding=(0, 1), expand=True)
                avail_tbl.add_column("Available in Store", no_wrap=True)
                avail_tbl.add_column("Description", overflow="ellipsis")
                if avail_list:
                    for e in avail_list[:6]:
                        avail_tbl.add_row(str(e.get("slug", "")), str(e.get("description", ""))[:54])
                else:
                    avail_tbl.add_row("[dim](none / offline)[/]", f"[dim]{store_status}[/]")

                right_blocks: List[Any] = [
                    f"[bold {c['grad_start']}]Installed ({inst_count}) · Available ({avail_count}) · Updates ({upd_count})[/]",
                    self._rule(),
                    inst_tbl,
                    "",
                    avail_tbl,
                    "",
                    f"[dim]Repo:[/] [{c['user']}]{repo_disp}[/] [dim]@ {br_disp} · {store_status}[/]",
                ]
            else:
                cfg_tbl = Table(box=self._table_box(), border_style=self._border_color(), header_style="bold", padding=(0, 1), expand=True)
                cfg_tbl.add_column("Configurable Plugin", no_wrap=True)
                cfg_tbl.add_column("Settings", width=10, justify="right")
                cfg_rows = 0
                for slug in sorted(PLUGIN_REGISTRY.plugins):
                    specs = PLUGIN_REGISTRY.settings.get(slug) or []
                    if specs:
                        cfg_tbl.add_row(slug, str(len(specs)))
                        cfg_rows += 1
                if cfg_rows == 0:
                    cfg_tbl.add_row("[dim](no configurable plugins)[/]", "0")

                right_blocks = [
                    f"[bold {c['grad_start']}]Plugin Configuration[/]",
                    self._rule(),
                    cfg_tbl,
                    "",
                    f"[dim]Storage: {PLUGIN_CONFIG_FILE}[/]",
                ]

            self._ui_render_split_frame(
                "PLUGIN STORE",
                f"{inst_count} installed · {avail_count} store",
                left_rows,
                right_blocks,
                [
                    ("↑/↓", "nav"),
                    ("Enter", "open"),
                    ("g", "repo"),
                    ("u", "check updates"),
                    ("Esc", "back"),
                ],
                status_banner=status_msg,
            )
            status_msg = ""

            key = read_key()
            if key == "RESIZE":
                continue
            if key.startswith("MOUSE_CLICK:"):
                parts_m = key.split(":")
                if len(parts_m) == 4 and parts_m[1] == "0":
                    act = self._handle_global_mouse_click(int(parts_m[2]), int(parts_m[3]))
                    if act and act.startswith("TAB:"):
                        return
                    if act and act.startswith("ROW:"):
                        clicked_i = int(act.split(":")[1])
                        if 0 <= clicked_i <= 1:
                            if clicked_i == idx:
                                if idx == 0:
                                    self._run_manage_plugins()
                                else:
                                    self._run_configure_plugins()
                            else:
                                idx = clicked_i
                continue
            if key in ("ESC", "q", "Q", "BACKSPACE"):
                return
            elif key in ("UP", "DOWN"):
                idx = (idx + (1 if key == "DOWN" else -1)) % 2
            elif key in ("g", "G"):
                status_msg = self._prompt_plugin_store_repo()
                if self.config.plugin_store_repo:
                    ok_c, catalog, store_status = PLUGIN_STORE.fetch_catalog(
                        self.config.plugin_store_repo,
                        branch=self.config.plugin_store_branch,
                        token=self.config.plugin_store_token,
                        force=True,
                    )
                    updates_map = PLUGIN_STORE.check_updates(catalog) if ok_c else {}
                else:
                    catalog, updates_map = [], {}
                    store_status = "not configured"
            elif key in ("u", "U"):
                if not self.config.plugin_store_repo:
                    status_msg = "Set a GitHub store repo first (press 'g')."
                else:
                    ok_c, catalog, store_status = PLUGIN_STORE.fetch_catalog(
                        self.config.plugin_store_repo,
                        branch=self.config.plugin_store_branch,
                        token=self.config.plugin_store_token,
                        force=True,
                    )
                    if ok_c:
                        updates_map = PLUGIN_STORE.check_updates(catalog)
                        status_msg = (
                            f"Found {len(updates_map)} plugin update(s)!"
                            if updates_map
                            else "All installed plugins are up to date."
                        )
                    else:
                        status_msg = store_status
            elif key in ("ENTER", " "):
                if idx == 0:
                    self._run_manage_plugins()
                    # Refresh updates badge after returning from Manage Plugins
                    if self.config.plugin_store_repo:
                        ok_c, catalog, store_status = PLUGIN_STORE.fetch_catalog(
                            self.config.plugin_store_repo,
                            branch=self.config.plugin_store_branch,
                            token=self.config.plugin_store_token,
                            force=False,
                        )
                        updates_map = PLUGIN_STORE.check_updates(catalog) if ok_c else {}
                else:
                    self._run_configure_plugins()

    def _render_manage_plugins_frame(
        self,
        installed_list: List[Tuple[str, Dict[str, Any]]],
        available_list: List[Dict[str, Any]],
        updates_map: Dict[str, Dict[str, Any]],
        focus: str,
        left_idx: int,
        right_idx: int,
        repo_label: str,
        store_status: str,
        status_banner: str = "",
        confirm_uninstall: str = "",
    ) -> Tuple[List[Tuple[int, int, int, int, int]], List[Tuple[int, int, int, int, int]]]:
        """Dedicated dual-pane renderer for Manage Plugins:
        - Left pane: Currently installed plugins
        - Right pane: Uninstalled plugins from store + slight bottom section with Description and Author.
        Returns (left_hits, right_hits) for mouse support.
        """
        left_hits: List[Tuple[int, int, int, int, int]] = []
        right_hits: List[Tuple[int, int, int, int, int]] = []

        self._begin_sync_frame()
        try:
            sys.stdout.write("\033[H\033[?25l")
            self.render_header()
            c = self.colors
            w = max(48, self.console.width)
            h = max(16, self.console.height)
            hdr_rows = self._header_row_count()
            body_h = max(10, h - (hdr_rows + 4))
            box_type = self._box_style() or ROUNDED

            left_w = max(28, int(w * 0.46))
            right_w = max(28, w - left_w - 1)
            left_inner_w = max(16, left_w - 4)
            right_inner_w = max(16, right_w - 4)

            # ---- LEFT PANE: INSTALLED PLUGINS ----
            left_footer_rows = 3
            left_max_items = max(2, body_h - 2 - left_footer_rows)
            l_total = len(installed_list)
            l_scroll = max(0, min(max(0, left_idx - left_max_items // 2), max(0, l_total - left_max_items)))
            left_lines: List[Any] = []
            row_y = hdr_rows + 2
            for i in range(l_scroll, min(l_total, l_scroll + left_max_items)):
                slug, pmeta = installed_list[i]
                left_hits.append((row_y, row_y, 1, left_w, i))
                row_y += 1
                is_sel = i == left_idx
                is_en = bool(pmeta.get("enabled", True))
                ver = str(pmeta.get("version") or "0.1.0")
                if slug in PLUGIN_REGISTRY.errors:
                    badge = "ERR"
                    b_style = f"bold {c['err']}"
                elif slug in updates_map:
                    badge = "UPDATE"
                    b_style = f"bold {c['warn']}"
                elif is_en:
                    badge = "ON"
                    b_style = f"bold {c['ok']}"
                else:
                    badge = "OFF"
                    b_style = "dim"
                icon = "⚡" if is_en else "·"
                label = f"{icon} {pmeta.get('name', slug)} v{ver}"
                badge_str = f"  [{badge}]"
                avail_w = max(6, left_inner_w - 2 - len(badge_str))
                shown = (label[: avail_w - 1] + "…") if len(label) > avail_w else label
                line = Text(no_wrap=True)
                marker = "▶ " if (is_sel and focus == "left") else ("● " if is_sel else "  ")
                line.append(marker, style=f"bold {c['accent']}" if (is_sel and focus == "left") else "dim")
                line.append(shown, style=f"bold {c['grad_start']}" if is_sel else "")
                line.append(badge_str, style=b_style)
                left_lines.append(line)

            if not left_lines:
                left_lines.append(Text("  No plugins installed yet.", style="dim"))
                left_lines.append(Text("  Press → or Tab to install from Store.", style="dim"))

            # Pad left list so bottom summary sits cleanly at the bottom of the left pane
            while len(left_lines) < left_max_items:
                left_lines.append(Text(""))

            left_lines.append(self._rule())
            if installed_list:
                sel_slug, sel_meta = installed_list[left_idx]
                t_cnt = sum(1 for t in PLUGIN_REGISTRY.tools.values() if t.plugin == sel_slug)
                c_cnt = sum(1 for cm in PLUGIN_REGISTRY.commands.values() if cm.plugin == sel_slug)
                tab_cnt = sum(1 for tb in PLUGIN_REGISTRY.tabs.values() if tb.plugin == sel_slug)
                wf_cnt = sum(1 for wf in PLUGIN_REGISTRY.workflows.values() if wf.source_plugin == sel_slug)
                upd_info = updates_map.get(sel_slug)
                if confirm_uninstall == sel_slug:
                    left_lines.append(Text(f"Uninstall '{sel_slug}'? Press [y] confirm / [n] cancel", style=f"bold {c['err']}", no_wrap=True))
                elif sel_slug in PLUGIN_REGISTRY.errors:
                    err_s = PLUGIN_REGISTRY.errors[sel_slug][: max(10, left_inner_w - 8)]
                    left_lines.append(Text(f"Error: {err_s}", style=c["err"], no_wrap=True))
                elif upd_info:
                    left_lines.append(Text(f"Update available: {upd_info['reason']}  (press 'u')", style=f"bold {c['warn']}", no_wrap=True))
                else:
                    left_lines.append(
                        Text(
                            f"Author: {sel_meta.get('author', 'Unknown')} · {t_cnt} tools · {c_cnt} cmds · {tab_cnt} tabs · {wf_cnt} wf",
                            style="dim",
                            no_wrap=True,
                        )
                    )
                desc_line = str(sel_meta.get("description") or "No description.")
                left_lines.append(Text(desc_line[: max(10, left_inner_w)], style="dim", no_wrap=True))
            else:
                left_lines.append(Text(f"Dir: {PLUGINS_DIR}", style="dim", no_wrap=True))
                left_lines.append(Text("", style="dim"))

            # ---- RIGHT PANE: AVAILABLE (NOT INSTALLED) PLUGINS + BOTTOM AUTHOR/DESC SECTION ----
            # Slight section at the bottom of the right hand side: Rule + Author/Version + 2 lines Description = 4 lines
            right_footer_rows = 4
            right_max_items = max(2, body_h - 2 - right_footer_rows)
            r_total = len(available_list)
            r_scroll = max(0, min(max(0, right_idx - right_max_items // 2), max(0, r_total - right_max_items)))
            right_lines: List[Any] = []
            r_row_y = hdr_rows + 2
            right_x_start = left_w + 2
            for i in range(r_scroll, min(r_total, r_scroll + right_max_items)):
                entry = available_list[i]
                right_hits.append((r_row_y, r_row_y, right_x_start, w, i))
                r_row_y += 1
                is_sel = i == right_idx
                ver = str(entry.get("version") or "0.1.0")
                tags = entry.get("tags") or []
                tag_badge = f"  [{', '.join(str(t) for t in tags[:2])}]" if tags else "  [INSTALL]"
                label = f"+ {entry.get('name', entry.get('slug', ''))} v{ver}"
                avail_w = max(6, right_inner_w - 2 - len(tag_badge))
                shown = (label[: avail_w - 1] + "…") if len(label) > avail_w else label
                line = Text(no_wrap=True)
                marker = "▶ " if (is_sel and focus == "right") else ("● " if is_sel else "  ")
                line.append(marker, style=f"bold {c['accent']}" if (is_sel and focus == "right") else "dim")
                line.append(shown, style=f"bold {c['grad_end']}" if is_sel else "")
                line.append(tag_badge, style=f"bold {c['ok']}" if (is_sel and focus == "right") else "dim")
                right_lines.append(line)

            if not right_lines:
                if not self.config.plugin_store_repo:
                    right_lines.append(Text("  No GitHub store repository configured.", style="dim"))
                    right_lines.append(Text("  Press [g] to set a GitHub repo (e.g. owner/repo).", style=c["warn"]))
                elif PLUGIN_STORE._last_error:
                    right_lines.append(Text(f"  {PLUGIN_STORE._last_error[: right_inner_w - 2]}", style=c["err"]))
                    right_lines.append(Text("  Press [r] to retry or [g] to change repository.", style="dim"))
                else:
                    right_lines.append(Text("  All plugins from this repo are already installed!", style=c["ok"]))
                    right_lines.append(Text("  Press [r] to refresh or [g] to switch repo.", style="dim"))

            while len(right_lines) < right_max_items:
                right_lines.append(Text(""))

            # Slight section at the bottom of the right hand side: Author + Description
            right_lines.append(self._rule())
            if available_list:
                sel_av = available_list[right_idx]
                av_author = str(sel_av.get("author") or "Community")
                av_ver = str(sel_av.get("version") or "0.1.0")
                av_desc = str(sel_av.get("description") or "No description provided.").replace("\n", " ").strip()
                hdr_line = Text(no_wrap=True)
                hdr_line.append("Author: ", style=f"bold {c['accent']}")
                hdr_line.append(av_author, style="bold")
                hdr_line.append(f"   v{av_ver}", style="dim")
                if sel_av.get("dependencies"):
                    deps_s = ", ".join(str(d) for d in sel_av["dependencies"][:3])
                    hdr_line.append(f"   deps: {deps_s}", style="dim")
                right_lines.append(hdr_line)
                wrapped_desc = textwrap.wrap(av_desc, width=max(16, right_inner_w - 13)) or ["No description provided."]
                d1 = Text(no_wrap=True)
                d1.append("Description: ", style=f"bold {c['accent']}")
                d1.append(wrapped_desc[0])
                right_lines.append(d1)
                if len(wrapped_desc) > 1:
                    d2_txt = wrapped_desc[1]
                    if len(wrapped_desc) > 2:
                        d2_txt = d2_txt[: max(4, right_inner_w - 16)] + "…"
                    right_lines.append(Text("             " + d2_txt, style="dim", no_wrap=True))
                else:
                    right_lines.append(Text("", no_wrap=True))
            else:
                right_lines.append(Text(f"Store: {repo_label}", style="dim", no_wrap=True))
                right_lines.append(Text(f"Status: {store_status}"[: max(10, right_inner_w)], style="dim", no_wrap=True))
                right_lines.append(Text("", no_wrap=True))

            left_title = f"[bold]INSTALLED PLUGINS[/bold] ({l_total})" + (" [dim]●[/]" if focus == "left" else "")
            right_title = f"[bold]AVAILABLE PLUGINS[/bold] ({r_total}) [dim]· {repo_label}[/]" + (" [dim]●[/]" if focus == "right" else "")

            grid = Table.grid(padding=(0, 0))
            grid.add_column(width=left_w)
            grid.add_column(width=1)
            grid.add_column(width=right_w)
            grid.add_row(
                Panel(
                    Group(*left_lines),
                    title=left_title,
                    border_style=c["accent"] if focus == "left" else "dim",
                    box=box_type,
                    width=left_w,
                    height=body_h,
                ),
                "",
                Panel(
                    Group(*right_lines),
                    title=right_title,
                    border_style=c["accent"] if focus == "right" else "dim",
                    box=box_type,
                    width=right_w,
                    height=body_h,
                ),
            )
            self.console.print(grid)

            # Footer keycaps
            sys.stdout.write(f"\033[{h - 2};1H\033[K")
            sys.stdout.flush()
            self.console.print(self._rule(), end="")
            sys.stdout.write(f"\033[{h - 1};1H\033[K")
            sys.stdout.flush()
            if status_banner:
                ft = Text(status_banner, style=f"bold {c['ok']}")
            else:
                if focus == "left":
                    kc = [
                        ("←/→/Tab", "switch pane"),
                        ("↑/↓", "nav"),
                        ("Enter", "toggle"),
                        ("u/U", "update/all"),
                        ("c", "config"),
                        ("d", "uninstall"),
                        ("g", "repo"),
                        ("r", "refresh"),
                        ("Esc", "back"),
                    ]
                else:
                    kc = [
                        ("←/→/Tab", "switch pane"),
                        ("↑/↓", "nav"),
                        ("Enter/i", "install"),
                        ("g", "set repo"),
                        ("r", "refresh"),
                        ("Esc", "back"),
                    ]
                ft = Text("  ".join(f"[{k}] {desc}" for k, desc in kc), style="dim")
            ft.truncate(w - 2, overflow="ellipsis")
            self.console.print(Align.center(ft), end="", no_wrap=True)
            sys.stdout.write("\033[J")
        finally:
            self._end_sync_frame(restore_cursor=False)

        return left_hits, right_hits

    def _run_manage_plugins(self) -> None:
        focus = "left"
        left_idx = 0
        right_idx = 0
        status_msg = ""
        confirm_uninstall = ""
        catalog: List[Dict[str, Any]] = []
        updates_map: Dict[str, Dict[str, Any]] = {}
        store_status = "not configured"

        def _refresh_remote(force: bool = False) -> None:
            nonlocal catalog, updates_map, store_status
            if not self.config.plugin_store_repo:
                catalog = []
                updates_map = {}
                store_status = "not configured (press 'g')"
                return
            ok_c, cat, msg_c = PLUGIN_STORE.fetch_catalog(
                self.config.plugin_store_repo,
                branch=self.config.plugin_store_branch,
                token=self.config.plugin_store_token,
                force=force,
            )
            store_status = msg_c
            if ok_c:
                catalog = cat
                updates_map = PLUGIN_STORE.check_updates(catalog)
            else:
                catalog = []
                updates_map = {}

        _refresh_remote(force=False)

        while True:
            PLUGIN_REGISTRY.reload(self.config.disabled_plugins)
            installed_list = sorted(PLUGIN_REGISTRY.plugins.items(), key=lambda kv: kv[0])
            installed_slugs = {s for s, _ in installed_list}
            available_list = [e for e in catalog if e.get("slug") not in installed_slugs]
            if catalog:
                updates_map = PLUGIN_STORE.check_updates(catalog)

            if installed_list:
                left_idx = left_idx % len(installed_list)
            else:
                left_idx = 0
            if available_list:
                right_idx = right_idx % len(available_list)
            else:
                right_idx = 0

            parsed_r = PLUGIN_STORE.parse_repo_spec(self.config.plugin_store_repo, self.config.plugin_store_branch)
            repo_label = parsed_r.get("label") or "(no repo)"

            l_hits, r_hits = self._render_manage_plugins_frame(
                installed_list=installed_list,
                available_list=available_list,
                updates_map=updates_map,
                focus=focus,
                left_idx=left_idx,
                right_idx=right_idx,
                repo_label=repo_label,
                store_status=store_status,
                status_banner=status_msg,
                confirm_uninstall=confirm_uninstall,
            )
            status_msg = ""

            key = read_key()
            if key == "RESIZE":
                continue

            if confirm_uninstall:
                target_slug = confirm_uninstall
                confirm_uninstall = ""
                if key in ("y", "Y"):
                    ok_d, msg_d = PLUGIN_STORE.uninstall_plugin(target_slug, disabled_plugins=self.config.disabled_plugins)
                    if target_slug in self.config.disabled_plugins:
                        self.config.disabled_plugins.remove(target_slug)
                        self.config.save()
                    status_msg = msg_d
                else:
                    status_msg = "Uninstall cancelled."
                continue

            if key.startswith("MOUSE_CLICK:"):
                parts_m = key.split(":")
                if len(parts_m) == 4 and parts_m[1] == "0":
                    col, row = int(parts_m[2]), int(parts_m[3])
                    for x1, x2, tab_name in getattr(self, "_last_nav_hits", []):
                        if row in (1, 2) and x1 <= col <= x2:
                            self.active_tab = tab_name
                            return
                    hit = False
                    for y1, y2, x1, x2, idx_i in l_hits:
                        if y1 <= row <= y2 and x1 <= col <= x2:
                            focus = "left"
                            left_idx = idx_i
                            hit = True
                            break
                    if not hit:
                        for y1, y2, x1, x2, idx_i in r_hits:
                            if y1 <= row <= y2 and x1 <= col <= x2:
                                focus = "right"
                                right_idx = idx_i
                                break
                continue

            if key in ("ESC", "q", "Q"):
                return
            elif key in ("TAB", "SHIFT_TAB"):
                focus = "right" if focus == "left" else "left"
            elif key == "LEFT":
                focus = "left"
            elif key == "RIGHT":
                focus = "right"
            elif key == "UP":
                if focus == "left" and installed_list:
                    left_idx = (left_idx - 1) % len(installed_list)
                elif focus == "right" and available_list:
                    right_idx = (right_idx - 1) % len(available_list)
            elif key == "DOWN":
                if focus == "left" and installed_list:
                    left_idx = (left_idx + 1) % len(installed_list)
                elif focus == "right" and available_list:
                    right_idx = (right_idx + 1) % len(available_list)
            elif key in ("g", "G"):
                status_msg = self._prompt_plugin_store_repo()
                _refresh_remote(force=True)
            elif key in ("r", "R"):
                PLUGIN_REGISTRY.reload(self.config.disabled_plugins)
                _refresh_remote(force=True)
                status_msg = f"Refreshed: {len(PLUGIN_REGISTRY.plugins)} installed, {len(available_list)} available"
            elif key in ("ENTER", " ") and focus == "left" and installed_list:
                slug, _ = installed_list[left_idx]
                if slug in self.config.disabled_plugins:
                    self.config.disabled_plugins.remove(slug)
                    status_msg = f"Enabled plugin:{slug}"
                else:
                    self.config.disabled_plugins.append(slug)
                    status_msg = f"Disabled plugin:{slug}"
                self.config.save()
                PLUGIN_REGISTRY.reload(self.config.disabled_plugins)
            elif key in ("ENTER", " ", "i", "I") and focus == "right" and available_list:
                entry = available_list[right_idx]
                ok_i, msg_i = PLUGIN_STORE.install_plugin(
                    entry,
                    self.config.plugin_store_repo,
                    branch=self.config.plugin_store_branch,
                    token=self.config.plugin_store_token,
                )
                PLUGIN_REGISTRY.reload(self.config.disabled_plugins)
                if ok_i and entry["slug"] in PLUGIN_REGISTRY.errors:
                    status_msg = f"Installed {entry['slug']}, load warning: {PLUGIN_REGISTRY.errors[entry['slug']]}"
                else:
                    status_msg = msg_i
            elif key == "u" and focus == "left" and installed_list:
                slug, _ = installed_list[left_idx]
                entry = (updates_map.get(slug) or {}).get("entry") or next((e for e in catalog if e.get("slug") == slug), None)
                if not entry:
                    status_msg = f"Plugin '{slug}' not found in configured store repo."
                else:
                    ok_u, msg_u = PLUGIN_STORE.update_plugin(
                        slug,
                        entry,
                        self.config.plugin_store_repo,
                        branch=self.config.plugin_store_branch,
                        token=self.config.plugin_store_token,
                        disabled_plugins=self.config.disabled_plugins,
                    )
                    status_msg = msg_u
            elif key == "U":
                if not updates_map:
                    status_msg = "All installed plugins are already up to date."
                else:
                    ok_cnt, fail_cnt = 0, 0
                    for uslug, uinfo in list(updates_map.items()):
                        ok_u, _ = PLUGIN_STORE.update_plugin(
                            uslug,
                            uinfo["entry"],
                            self.config.plugin_store_repo,
                            branch=self.config.plugin_store_branch,
                            token=self.config.plugin_store_token,
                            disabled_plugins=self.config.disabled_plugins,
                        )
                        if ok_u:
                            ok_cnt += 1
                        else:
                            fail_cnt += 1
                    status_msg = f"Updated {ok_cnt} plugin(s)" + (f", {fail_cnt} failed" if fail_cnt else "")
            elif key in ("c", "C") and focus == "left" and installed_list:
                slug, _ = installed_list[left_idx]
                if PLUGIN_REGISTRY.settings.get(slug):
                    self._run_configure_plugins(initial_slug=slug)
                else:
                    status_msg = f"Plugin '{slug}' has no configurable settings."
            elif key in ("d", "D", "DELETE") and focus == "left" and installed_list:
                slug, _ = installed_list[left_idx]
                confirm_uninstall = slug

    def _run_configure_plugins(self, initial_slug: Optional[str] = None) -> None:
        """Configure Plugins view: pick a plugin (or open directly) and edit its declared settings."""
        active_slug: Optional[str] = initial_slug
        plug_idx = 0
        opt_idx = 0
        status_msg = ""

        while True:
            PLUGIN_REGISTRY.reload(self.config.disabled_plugins)
            installed_list = sorted(PLUGIN_REGISTRY.plugins.items(), key=lambda kv: kv[0])
            c = self.colors

            if active_slug is None:
                if not installed_list:
                    left_rows = [("(no plugins installed)", True, "EMPTY")]
                    right_blocks: List[Any] = [
                        f"[bold {c['grad_start']}]Tooltip: Configure Plugins[/]",
                        self._rule(),
                        "[dim]Install a plugin first from 'Manage Plugins' to configure its settings here.[/]",
                    ]
                else:
                    plug_idx = plug_idx % len(installed_list)
                    left_rows = []
                    for i, (slug, pmeta) in enumerate(installed_list):
                        n_cfg = len(PLUGIN_REGISTRY.settings.get(slug, []))
                        badge = f"{n_cfg} opts" if n_cfg else "no config"
                        left_rows.append((f"{pmeta.get('name', slug)}", i == plug_idx, badge))

                    sel_slug, sel_meta = installed_list[plug_idx]
                    specs = PLUGIN_REGISTRY.settings.get(sel_slug, [])
                    cur_vals = PLUGIN_REGISTRY.get_all_plugin_settings(sel_slug)
                    right_blocks = [
                        f"[bold {c['grad_start']}]{sel_meta.get('name', sel_slug)}[/]  [dim]v{sel_meta.get('version', '0.1.0')} · by {sel_meta.get('author', 'Unknown')}[/]",
                        self._rule(),
                        str(sel_meta.get("description") or "No description provided."),
                        "",
                        f"[bold {c['accent']}]Configurable Settings ({len(specs)})[/]",
                    ]
                    if specs:
                        for sp in specs[:12]:
                            v = cur_vals.get(sp.key, sp.default)
                            if sp.setting_type == "secret":
                                disp = "***" if v else "(none)"
                            elif sp.setting_type == "bool":
                                disp = "ON" if v else "OFF"
                            else:
                                disp = str(v) if str(v) != "" else "(blank)"
                            right_blocks.append(f"  ● [bold]{sp.label}:[/] [{c['grad_end']}]{disp}[/]")
                        if len(specs) > 12:
                            right_blocks.append(f"  [dim]... and {len(specs) - 12} more settings[/]")
                        right_blocks.append("")
                        right_blocks.append("[dim]Press [Enter] to edit settings for this plugin.[/]")
                    else:
                        right_blocks.append("[dim]This plugin has not registered any configurable settings.[/]")

                self._ui_render_split_frame(
                    "CONFIGURE PLUGINS",
                    "TOOLTIPS & SETTINGS PREVIEW",
                    left_rows,
                    right_blocks,
                    [("↑/↓", "nav"), ("Enter", "edit plugin settings"), ("Esc", "back to store")],
                    status_banner=status_msg,
                )
                status_msg = ""

                key = read_key()
                if key == "RESIZE":
                    continue
                if key.startswith("MOUSE_CLICK:"):
                    parts_m = key.split(":")
                    if len(parts_m) == 4 and parts_m[1] == "0":
                        act = self._handle_global_mouse_click(int(parts_m[2]), int(parts_m[3]))
                        if act and act.startswith("TAB:"):
                            return
                        if act and act.startswith("ROW:") and installed_list:
                            clicked_i = int(act.split(":")[1])
                            if 0 <= clicked_i < len(installed_list):
                                plug_idx = clicked_i
                    continue
                if key in ("ESC", "q", "Q", "BACKSPACE"):
                    return
                elif key == "UP" and installed_list:
                    plug_idx = (plug_idx - 1) % len(installed_list)
                elif key == "DOWN" and installed_list:
                    plug_idx = (plug_idx + 1) % len(installed_list)
                elif key in ("ENTER", " ") and installed_list:
                    sel_slug, _ = installed_list[plug_idx]
                    if PLUGIN_REGISTRY.settings.get(sel_slug):
                        active_slug = sel_slug
                        opt_idx = 0
                    else:
                        status_msg = f"'{sel_slug}' has no configurable settings."
            else:
                specs = PLUGIN_REGISTRY.settings.get(active_slug, [])
                pmeta = PLUGIN_REGISTRY.plugins.get(active_slug, {"name": active_slug})
                if not specs:
                    if initial_slug:
                        return
                    active_slug = None
                    continue

                opt_idx = opt_idx % len(specs)
                cur_spec = specs[opt_idx]
                left_rows = []
                for i, sp in enumerate(specs):
                    val = PLUGIN_REGISTRY.get_plugin_setting(active_slug, sp.key, sp.default)
                    if sp.setting_type == "secret":
                        val_disp = "***" if val else "(none)"
                    elif sp.setting_type == "bool":
                        val_disp = "ON" if val else "OFF"
                    else:
                        val_disp = str(val) if str(val) != "" else "(blank)"
                    left_rows.append((sp.label, i == opt_idx, val_disp))

                cur_val = PLUGIN_REGISTRY.get_plugin_setting(active_slug, cur_spec.key, cur_spec.default)
                if cur_spec.setting_type == "secret":
                    cur_val_disp = "***" if cur_val else "(none)"
                    def_val_disp = "(none)"
                elif cur_spec.setting_type == "bool":
                    cur_val_disp = "ON" if cur_val else "OFF"
                    def_val_disp = "ON" if cur_spec.default else "OFF"
                elif cur_spec.setting_type == "model":
                    cur_val_disp = str(cur_val) if str(cur_val) != "" else "(inherit active)"
                    def_val_disp = str(cur_spec.default) if str(cur_spec.default) != "" else "(inherit active)"
                else:
                    cur_val_disp = str(cur_val) if str(cur_val) != "" else "(blank)"
                    def_val_disp = str(cur_spec.default) if str(cur_spec.default) != "" else "(blank)"

                right_blocks = [
                    f"[bold {c['grad_start']}]{cur_spec.label}[/]  [dim]({active_slug}.{cur_spec.key})[/]",
                    self._rule(),
                    f"[bold]Current Value:[/]  [{c['grad_end']}]{cur_val_disp}[/]",
                    f"[bold]Default Value:[/]  [dim]{def_val_disp}[/]",
                    f"[bold]Setting Type:[/]   [dim]{cur_spec.setting_type}{' (interactive models list)' if cur_spec.setting_type == 'model' else ''}[/]",
                ]
                if cur_spec.options:
                    opt_parts = [
                        f"[bold {c['ok']}]{o}[/]" if str(o) == str(cur_val) else f"[dim]{o}[/]"
                        for o in cur_spec.options
                    ]
                    right_blocks.append(f"[bold]Options:[/]        " + " · ".join(opt_parts))
                right_blocks.extend([
                    "",
                    f"[bold {c['accent']}]Tooltip / Description[/]",
                    cur_spec.description or "No description provided.",
                    "",
                    self._rule(),
                    f"[bold]Config File:[/]    [dim]{PLUGIN_CONFIG_FILE}[/]",
                ])

                self._ui_render_split_frame(
                    f"CONFIGURE: {str(pmeta.get('name', active_slug)).upper()}",
                    f"TOOLTIP · plugin:{active_slug}",
                    left_rows,
                    right_blocks,
                    [
                        ("↑/↓", "nav"),
                        ("Space/Enter", "toggle/edit"),
                        ("x", "reset option"),
                        ("R", "reset all"),
                        ("Esc", "back"),
                    ],
                    status_banner=status_msg,
                )
                status_msg = ""

                key = read_key()
                if key == "RESIZE":
                    continue
                if key.startswith("MOUSE_CLICK:"):
                    parts_m = key.split(":")
                    if len(parts_m) == 4 and parts_m[1] == "0":
                        act = self._handle_global_mouse_click(int(parts_m[2]), int(parts_m[3]))
                        if act and act.startswith("TAB:"):
                            return
                        if act and act.startswith("ROW:"):
                            clicked_i = int(act.split(":")[1])
                            if 0 <= clicked_i < len(specs):
                                opt_idx = clicked_i
                    continue
                if key in ("ESC", "q", "Q"):
                    if initial_slug:
                        return
                    active_slug = None
                    continue
                elif key == "UP":
                    opt_idx = (opt_idx - 1) % len(specs)
                elif key == "DOWN":
                    opt_idx = (opt_idx + 1) % len(specs)
                elif key in ("x", "X"):
                    PLUGIN_REGISTRY.reset_plugin_setting(active_slug, cur_spec.key)
                    status_msg = f"Reset '{cur_spec.label}' to default"
                elif key == "R":
                    PLUGIN_REGISTRY.reset_all_plugin_settings(active_slug)
                    status_msg = f"Reset all settings for '{active_slug}' to defaults"
                elif key in ("ENTER", " "):
                    st = cur_spec.setting_type
                    if st == "bool":
                        new_v = not bool(cur_val)
                        PLUGIN_REGISTRY.set_plugin_setting(active_slug, cur_spec.key, new_v)
                        status_msg = f"{cur_spec.label}: {'ON' if new_v else 'OFF'}"
                    elif st == "select" and cur_spec.options:
                        opts = cur_spec.options
                        cur_i = opts.index(cur_val) if cur_val in opts else -1
                        new_v = opts[(cur_i + 1) % len(opts)]
                        PLUGIN_REGISTRY.set_plugin_setting(active_slug, cur_spec.key, new_v)
                        status_msg = f"{cur_spec.label}: {new_v}"
                    elif st == "model":
                        c_url = str(PLUGIN_REGISTRY.get_plugin_setting(active_slug, cur_spec.base_url_key, "") or "") if cur_spec.base_url_key else ""
                        c_key = str(PLUGIN_REGISTRY.get_plugin_setting(active_slug, cur_spec.api_key_key, "") or "") if cur_spec.api_key_key else ""
                        picked = self.pick_model_from_list(
                            f"Select {cur_spec.label} (current: {cur_val or 'inherit active'}):",
                            current_value=str(cur_val or ""),
                            custom_base_url=c_url,
                            custom_api_key=c_key,
                            allow_inherit=True,
                        )
                        if picked is not None:
                            PLUGIN_REGISTRY.set_plugin_setting(active_slug, cur_spec.key, picked)
                            status_msg = f"{cur_spec.label}: {picked or '(inherit active)'}"
                    elif st == "secret":
                        val = self._prompt_line_field(cur_spec.label, str(cur_val or ""), mask=True)
                        PLUGIN_REGISTRY.set_plugin_setting(active_slug, cur_spec.key, val)
                        status_msg = f"Updated {cur_spec.label}"
                    elif st == "int":
                        val = self._prompt_line_field(cur_spec.label, str(cur_val))
                        try:
                            iv = int(val)
                            if cur_spec.min_val is not None:
                                iv = max(int(cur_spec.min_val), iv)
                            if cur_spec.max_val is not None:
                                iv = min(int(cur_spec.max_val), iv)
                            PLUGIN_REGISTRY.set_plugin_setting(active_slug, cur_spec.key, iv)
                            status_msg = f"{cur_spec.label}: {iv}"
                        except ValueError:
                            status_msg = "Invalid integer value."
                    elif st == "float":
                        val = self._prompt_line_field(cur_spec.label, str(cur_val))
                        try:
                            fv = float(val)
                            if cur_spec.min_val is not None:
                                fv = max(float(cur_spec.min_val), fv)
                            if cur_spec.max_val is not None:
                                fv = min(float(cur_spec.max_val), fv)
                            PLUGIN_REGISTRY.set_plugin_setting(active_slug, cur_spec.key, fv)
                            status_msg = f"{cur_spec.label}: {fv}"
                        except ValueError:
                            status_msg = "Invalid numeric value."
                    else:
                        val = self._prompt_line_field(cur_spec.label, str(cur_val or ""))
                        PLUGIN_REGISTRY.set_plugin_setting(active_slug, cur_spec.key, val)
                        status_msg = f"Updated {cur_spec.label}"

    def run_plugin_tab(self, tab_name: str) -> None:
        status_msg = ""
        while self.active_tab == tab_name:
            spec = PLUGIN_REGISTRY.tabs.get(tab_name)
            if spec is None:
                self.active_tab = "prompt"
                return

            left_rows: List[tuple[str, bool, str]] = []
            right_blocks: List[Any] = []
            subtitle = f"plugin:{spec.plugin}"
            keycaps: List[tuple[str, str]] = [("←/→", "tabs"), ("r", "reload plugin")]
            api = PLUGIN_REGISTRY.get_api(spec.plugin)

            try:
                sig = inspect.signature(spec.render_fn)
                n_p = len(sig.parameters)
                if n_p >= 2:
                    res = spec.render_fn(self, api)
                elif n_p == 1:
                    res = spec.render_fn(self)
                else:
                    res = spec.render_fn()
                if isinstance(res, dict):
                    subtitle = str(res.get("subtitle", subtitle))
                    left_rows = list(res.get("left_rows") or [])
                    right_blocks = list(res.get("right_blocks") or [])
                    if res.get("keycaps"):
                        keycaps = list(res["keycaps"]) + [("←/→", "tabs")]
                elif isinstance(res, list):
                    left_rows = [(spec.title, True, "PLUGIN")]
                    right_blocks = res
                else:
                    left_rows = [(spec.title, True, "PLUGIN")]
                    right_blocks = [self._markdown(str(res)) if isinstance(res, str) else res]
            except Exception as exc:
                left_rows = [(spec.title, True, "ERROR")]
                right_blocks = [f"[{self.colors['err']}]Plugin tab render error: {exc}[/]"]

            if not left_rows:
                left_rows = [(spec.title, True, "PLUGIN")]

            self._ui_render_split_frame(
                spec.title.upper(),
                subtitle,
                left_rows,
                right_blocks,
                keycaps,
                status_banner=status_msg,
            )
            status_msg = ""

            key = read_key()
            if key == "RESIZE":
                continue
            if key.startswith("MOUSE_CLICK:"):
                parts_m = key.split(":")
                if len(parts_m) == 4 and parts_m[1] == "0":
                    act = self._handle_global_mouse_click(int(parts_m[2]), int(parts_m[3]))
                    if act and act.startswith("TAB:"):
                        return
                    if act and act.startswith("ROW:") and callable(spec.on_key):
                        clicked_i = int(act.split(":")[1])
                        try:
                            ksig = inspect.signature(spec.on_key)
                            kn = len(ksig.parameters)
                            row_ev = f"MOUSE_ROW:{clicked_i}"
                            if kn >= 3:
                                ret = spec.on_key(row_ev, self, api)
                            elif kn == 2:
                                ret = spec.on_key(row_ev, self)
                            else:
                                ret = spec.on_key(row_ev)
                            if isinstance(ret, str) and ret:
                                status_msg = ret
                        except Exception as exc:
                            status_msg = f"Mouse handler error: {exc}"
                continue
            if key == "LEFT":
                self.switch_tab(-1)
            elif key == "RIGHT":
                self.switch_tab(1)
            elif key in ("r", "R") and spec.on_key is None:
                PLUGIN_REGISTRY.reload(self.config.disabled_plugins)
                status_msg = f"Reloaded plugin:{spec.plugin}"
            elif callable(spec.on_key):
                try:
                    ksig = inspect.signature(spec.on_key)
                    kn = len(ksig.parameters)
                    if kn >= 3:
                        ret = spec.on_key(key, self, api)
                    elif kn == 2:
                        ret = spec.on_key(key, self)
                    else:
                        ret = spec.on_key(key)
                    if isinstance(ret, str) and ret:
                        status_msg = ret
                except Exception as exc:
                    status_msg = f"Key handler error: {exc}"

    # --------------------------------------------------------------------------
    # MAIN LOOP
    # --------------------------------------------------------------------------
    def load_session_by_id(self, session_ref: str) -> bool:
        SESSIONS_DIR.mkdir(parents=True, exist_ok=True)
        files = sorted(SESSIONS_DIR.glob("*.json"), reverse=True)
        if not files:
            return False
        target_file = files[0] if session_ref == "latest" else next(
            (f for f in files if f.stem == session_ref or session_ref in f.stem), None
        )
        if target_file is None or not target_file.is_file():
            return False
        try:
            chosen = json.loads(target_file.read_text(encoding="utf-8"))
            self.load_session_data(target_file, chosen)
            return True
        except Exception:
            return False

    async def run_headless(self, prompt_text: str) -> int:
        prev_stream = self.config.stream
        self.config.stream = False
        try:
            await self.dispatch_prompt(prompt_text)
            self.save_session()
            for m in reversed(self.messages):
                if m.get("role") == "assistant" and m.get("content"):
                    clean = re.sub(r"<think>.*?</think>", "", str(m["content"]), flags=re.DOTALL).strip()
                    print(clean)
                    return 0
            return 1
        except Exception as exc:
            print(f"thule error: {exc}", file=sys.stderr)
            return 1
        finally:
            self.config.stream = prev_stream

    def start(self, skip_setup: bool = False) -> None:
        global _TUI_ACTIVE
        _TUI_ACTIVE = True
        if os.name == "nt":
            _enable_vt_mode_windows()
        # Stay on main screen for native terminal scrollback, but hide everything before Thule.
        _write_stdout_all("\033[?2004h\033[?1006l\033[?1000l")
        self._hide_pre_thule_scrollback()
        try:
            if not skip_setup:
                self.run_setup()
            while True:
                if self.active_tab == "prompt":
                    self._enter_main_screen()
                    self.run_prompt_tab()
                elif self.active_tab == "agents":
                    self._enter_alt_screen(enable_mouse=True)
                    self.run_agents_tab()
                elif self.active_tab == "mcp":
                    self._enter_alt_screen(enable_mouse=True)
                    self.run_mcp_tab()
                elif self.active_tab == "advanced":
                    self._enter_alt_screen(enable_mouse=True)
                    self.run_advanced_tab()
                elif self.active_tab == "history":
                    self._enter_alt_screen(enable_mouse=True)
                    self.run_history_tab()
                elif self.active_tab == "settings":
                    self._enter_alt_screen(enable_mouse=True)
                    self.run_settings_tab()
                elif self.active_tab in PLUGIN_REGISTRY.tabs:
                    self._enter_alt_screen(enable_mouse=True)
                    self.run_plugin_tab(self.active_tab)
                else:
                    self.active_tab = "prompt"
        except KeyboardInterrupt:
            pass
        finally:
            if not self._in_alt_screen and self._zone_total_rows > 0:
                down = max(0, (self._zone_total_rows - 1) - self._zone_cursor_row)
                down_seq = f"\033[{down}B" if down > 0 else ""
                _write_stdout_all(f"{down_seq}\r\n")
            _restore_terminal_state()
            print("Exited Thule Local AI CLI.")


def run_doctor() -> int:
    print(f"Thule v{__version__} Diagnostics")
    print("=" * 42)
    ok_all = True
    try:
        BASE_DIR.mkdir(parents=True, exist_ok=True)
        probe_f = BASE_DIR / f".doctor_{os.getpid()}.tmp"
        probe_f.write_text("ok")
        probe_f.unlink(missing_ok=True)
        print(f"[OK]   THULE_HOME writable: {BASE_DIR}")
    except Exception as exc:
        ok_all = False
        print(f"[FAIL] THULE_HOME not writable ({BASE_DIR}): {exc}")

    print(f"[OK]   Python: {sys.version.split()[0]}")
    for mod_name, req in (("rich", True), ("httpx", True), ("psutil", False)):
        try:
            __import__(mod_name)
            print(f"[OK]   Dependency '{mod_name}' installed")
        except ImportError:
            if req:
                ok_all = False
            print(f"[{'FAIL' if req else 'WARN'}] Dependency '{mod_name}' missing")

    editor = os.environ.get("EDITOR") or os.environ.get("VISUAL") or "nano"
    ed_bin = shlex.split(editor)[0] if editor else "nano"
    print(f"[{'OK' if shutil.which(ed_bin) else 'WARN'}] $EDITOR: {editor}")
    print(f"[{'OK' if shutil.which('git') else 'WARN'}] git: {shutil.which('git') or 'not found'}")

    cfg = Config.load()
    print(f"[INFO] Active config: provider={cfg.provider} model={cfg.model} url={cfg.base_url} num_ctx={cfg.num_ctx}")
    cli = LocalAICLI()
    ok_cfg, mods_cfg, msg_cfg = cli._fetch_models_for(cfg.base_url, cfg.api_key)
    print(f"[{'OK' if ok_cfg else 'WARN'}] Configured endpoint ({cfg.base_url}): {msg_cfg}")
    if ok_cfg and mods_cfg:
        print(f"       Models: {', '.join(mods_cfg[:8])}{' ...' if len(mods_cfg) > 8 else ''}")

    for pid, pinfo in cli._probe_endpoints().items():
        if pinfo.get("online"):
            print(f"[OK]   Local probe {pid} ({pinfo.get('url')}): online ({len(pinfo.get('models') or [])} models)")

    PLUGIN_REGISTRY.reload(cfg.disabled_plugins)
    if PLUGIN_REGISTRY.errors:
        ok_all = False
        for slug, err in PLUGIN_REGISTRY.errors.items():
            print(f"[FAIL] Plugin '{slug}' load error: {err}")
    else:
        print(f"[OK]   Plugins loaded: {len(PLUGIN_REGISTRY.plugins)} (0 errors)")
    return 0 if ok_all else 1


def build_arg_parser() -> argparse.ArgumentParser:
    p = argparse.ArgumentParser(
        prog="thule",
        description="Thule Local AI CLI — minimalist terminal coding assistant & agent orchestrator.",
    )
    p.add_argument("-V", "--version", action="version", version=f"%(prog)s {__version__}")
    p.add_argument("--changelog", action="store_true", help="Print the Thule changelog and exit")
    p.add_argument("-p", "--prompt", help="Run a one-shot headless prompt without launching the TUI")
    p.add_argument("--doctor", action="store_true", help="Run environment, endpoint, and plugin diagnostics")
    p.add_argument("--provider", help="Override provider (ollama, strata, llamacpp, lmstudio, openrouter, trustedrouter, gemini, openai)")
    p.add_argument("--base-url", dest="base_url", help="Override OpenAI-compatible base URL")
    p.add_argument("--model", help="Override model identifier")
    p.add_argument("--agent", help="Activate a specific agent by name")
    p.add_argument("--workflow", help="Activate a specific workflow by name")
    p.add_argument("--mode", choices=["auto", "default", "plan", "build"], help="Set execution mode (auto, default, plan, or build)")
    p.add_argument("--resume", metavar="SESSION_ID", help="Resume a saved session ID (or 'latest')")
    p.add_argument("--auto-approve", action="store_true", help="Auto-approve file edits")
    p.add_argument("--no-docs-skills", action="store_true", help="Disable AI on-demand docs & skills lookup tools")
    p.add_argument("--no-setup", action="store_true", help="Skip startup endpoint wizard and enter TUI directly")
    return p


def main(argv: Optional[List[str]] = None) -> int:
    args = build_arg_parser().parse_args(argv)
    if args.changelog:
        print(format_changelog_markdown(), end="")
        return 0
    if args.doctor:
        return run_doctor()

    cli = LocalAICLI()
    if args.provider:
        cli.config.provider = args.provider
        if not args.base_url:
            preset = next((pr for pr in PROVIDER_PRESETS if pr["id"] == args.provider), None)
            if preset:
                cli.config.base_url = preset["url"].rstrip("/")
    if args.base_url:
        cli.config.base_url = args.base_url.rstrip("/")
    if args.model:
        cli.config.model = args.model
    if args.agent or args.workflow:
        avail_agents, avail_workflows = load_agents_and_workflows()
        if args.agent:
            if args.agent not in avail_agents:
                print(
                    f"Warning: agent '{args.agent}' not found (available: {', '.join(sorted(avail_agents)) or 'none'}).",
                    file=sys.stderr,
                )
            cli.config.active_mode = "agent"
            cli.config.active_name = args.agent
        if args.workflow:
            if args.workflow not in avail_workflows:
                print(
                    f"Warning: workflow '{args.workflow}' not found (available: {', '.join(sorted(avail_workflows)) or 'none'}).",
                    file=sys.stderr,
                )
            cli.config.active_mode = "workflow"
            cli.config.active_name = args.workflow
    if getattr(args, "thinking", None):
        cfg.thinking_level = args.thinking
    if args.mode:
        cli.config.execution_mode = args.mode
    if args.auto_approve:
        cli.config.auto_approve = True
    if args.no_docs_skills:
        cli.config.auto_docs_skills = False

    if args.resume and not cli.load_session_by_id(args.resume):
        print(f"Warning: session '{args.resume}' not found.", file=sys.stderr)

    piped_stdin = ""
    if not sys.stdin.isatty():
        try:
            piped_stdin = sys.stdin.read().strip()
        except Exception:
            piped_stdin = ""

    if args.prompt is not None or piped_stdin:
        full_prompt = "\n\n".join(x for x in (args.prompt, piped_stdin) if x).strip()
        return asyncio.run(cli.run_headless(full_prompt)) if full_prompt else 0

    skip_setup = bool(
        args.no_setup or args.resume or args.model or args.provider or args.base_url or args.agent or args.workflow
    )
    cli.start(skip_setup=skip_setup)
    return 0


if __name__ == "__main__":
    raise SystemExit(main())

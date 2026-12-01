#!/usr/bin/env python3
# Required Notice: Copyright (c) 2026 Siddhakam Palmal (sidpalmal@gmail.com)
#
# RavenX is free for personal, academic, research and other noncommercial use
# under the PolyForm Noncommercial License 1.0.0:
#   https://polyformproject.org/licenses/noncommercial/1.0.0
# Commercial use requires a separate license: contact sidpalmal@gmail.com.
# See the LICENSE file for the full terms.
"""
RavenX: parallel, verified folder transfers over SSH.
Send a raven, get it back intact.

Each immediate subfolder is copied by its own rsync job (in parallel), and with
--verify each folder is checksum-compared right after its copy. Works in both
directions (--pull / --push), falls back to tar over SSH when rsync is missing,
and needs only Python 3 and ssh (Rich or tqdm are optional, for nicer output).

Examples:
  ravenx --pull -s user@server:/data/project -d ~/backup/project -V
  ravenx --push -s ~/results -d labserver:/work/results_copy -V
  ravenx --install        # copy this script to your bin folder as `ravenx`

Remote syntax is SSH_TARGET:/absolute/remote/path, where SSH_TARGET can be
user@hostname, hostname, an SSH config alias, or a bracketed IPv6 address
([addr] or user@[addr]).

Authentication: key-based SSH (optionally via ssh-agent) is tried first.
If it is not available, ONE interactive SSH login is opened (password, 2FA,
host-key confirmation as usual) and all transfers share that connection
through SSH ControlMaster. The password is handled only by ssh itself.
"""

from __future__ import annotations

import argparse
import codecs
import hashlib
import json
import os
import re
import shlex
import shutil
import signal
import stat
import subprocess
import sys
import tempfile
import threading
import time
from concurrent.futures import ThreadPoolExecutor, as_completed
from dataclasses import dataclass, field
from datetime import datetime
from pathlib import Path
from typing import Tuple

VERSION = "0.1.0"
PROG = "ravenx"
MIN_PYTHON = (3, 8)  # tested on CPython 3.8 to 3.15

if sys.version_info < MIN_PYTHON:
    sys.stderr.write(
        f"{PROG} needs Python {MIN_PYTHON[0]}.{MIN_PYTHON[1]} or newer; this is "
        f"Python {sys.version.split()[0]} ({sys.executable}).\n"
    )
    raise SystemExit(2)

# Display backend globals, bound by load_ui() after argument parsing
# (so --help works without Rich or tqdm installed).
console = None

# Options for every non-interactive ssh connection (checks, rsync, verify).
# BatchMode makes ssh fail instead of prompting. In shared-login mode,
# setup_connection() adds the ControlMaster socket options to this list.
CONNECT_TIMEOUT = ["-o", "ConnectTimeout=20"]  # fail fast on an unreachable server
SSH_OPTS: list[str] = ["-o", "BatchMode=yes", *CONNECT_TIMEOUT]

# sshd's default MaxSessions is 10: at most 10 sessions can share one
# connection, so shared-login mode caps the number of parallel workers.
SHARED_MAX_WORKERS = 10

# Shared-login (ControlMaster) state, set by setup_connection().
_MUX_DIR: str | None = None
_MUX_SOCKET: str | None = None
_MUX_TARGET: str | None = None

# Minimum spacing between rsync launches. sshd's default MaxStartups (10:30:100)
# starts randomly refusing connections when more than 10 are unauthenticated
# at the same time; staggering keeps the number of simultaneous handshakes low.
START_SPACING_S = 0.5

# Result codes used by this script (rsync's own codes are 0-35).
CODE_SCRIPT_ERROR = 99
CODE_CANCELLED = -2

TOP_LEVEL_LABEL = "(top-level files)"

# progress2 line, e.g. "  69.04M  23%   60.08MB/s    0:00:03" (with -h)
# or "1,234,567  45%  12.34kB/s  0:01:00" (without -h).
PROGRESS_RE = re.compile(
    r"^\s*([\d.,]+[KMGTP]?)\s+(\d+)%\s+([\d.]+\s*[kKMGTP]?B/s)\s+([\d:]+)"
)

# --itemize-changes output: YXcstpoguax (unchanged positions may be spaces),
# then a space and the name.
ITEMIZE_RE = re.compile(r"^([<>ch.*])([fdLDS])(.{9}) ")

# rsync (without -D) does not copy pipes, sockets or device files, and says so.
SKIP_NONREG_RE = re.compile(r'^skipping non-regular file "(.*)"$')

# End of a progress2 line: "(xfr#6, to-chk=0/9)" -> 9 items in the job.
TO_CHK_RE = re.compile(r"(?:to|ir)-chk=\d+/(\d+)")

# Interruption state: _STOP blocks new work; _PROCS holds live children to terminate.
_STOP = threading.Event()
_PROCS: set[subprocess.Popen] = set()
_PROCS_LOCK = threading.Lock()
_START_LOCK = threading.Lock()
_next_start = 0.0


# ---------------------------------------------------------------------------
# User interface
#
# Three interchangeable display backends, chosen at start-up:
#   rich  - full live table of progress bars (preferred)
#   tqdm  - one overall bar plus one bar per running transfer
#   plain - standard library only: event lines plus ONE live status line in a
#           terminal (never more, so the display cannot garble), or periodic
#           timestamped lines when output is redirected to a file or pipe.
# All messages in this script use a small subset of Rich markup
# ([bold], [red], ...). The tqdm and plain backends translate that markup to
# ANSI colours (terminal) or strip it (no colour / redirected output).
# ---------------------------------------------------------------------------

UI_BACKEND = "plain"
_UI_NOTE = ""  # fallback-display notice, printed after the banner
_LITERAL_BRACKET = ""  # stands in for an escaped "[" in plain markup
_MARKUP_TAG_RE = re.compile(r"\[(/?)((?:[a-z]+)(?: [a-z]+)*)?\]")
_ANSI_CODES = {"bold": "1", "dim": "2", "red": "31", "green": "32",
               "yellow": "33", "cyan": "36"}
_TERMINAL_STATUSES = ("complete", "verified", "VERIFY", "FAILED", "SCRIPT ERROR",
                      "cancelled", "interrupted")
_OK_STATUSES = ("complete", "verified")


def _plain_escape(text: str) -> str:
    """Escape '[' for the plain/tqdm renderer (PlainConsole.render restores it)."""
    return text.replace("[", _LITERAL_BRACKET)


def _is_terminal_status(status: str | None) -> bool:
    """True if a status string marks a finished job (success or failure)."""
    return bool(status) and status.startswith(_TERMINAL_STATUSES)


def _fmt_elapsed(seconds: float) -> str:
    """Format seconds as H:MM:SS."""
    seconds = int(seconds)
    return f"{seconds // 3600}:{seconds % 3600 // 60:02d}:{seconds % 60:02d}"


class PlainTable:
    """Minimal stand-in for rich.table.Table (title, columns, rows)."""

    def __init__(self, title: str = "") -> None:
        """Empty table with an optional title."""
        self.title = title
        self.columns: list[str] = []
        self.rows: list[tuple[str, ...]] = []

    def add_column(self, header: str, style: str | None = None) -> None:
        """Add a column header (style is accepted for Rich compatibility, ignored)."""
        self.columns.append(header)

    def add_row(self, *cells: str) -> None:
        """Append one row of markup cells."""
        self.rows.append(tuple(cells))

    def render(self, console: "PlainConsole") -> str:
        """Render as aligned text; widths are measured on markup-free text."""
        visible = lambda markup: console.render(markup, color=False)
        widths = [len(visible(h)) for h in self.columns]
        for row in self.rows:
            for i, cell in enumerate(row):
                widths[i] = max(widths[i], len(visible(cell)))

        def line(cells, bold=False):
            """One row with cells padded to column width, optionally bold."""
            parts = []
            for i, cell in enumerate(cells):
                pad = " " * (widths[i] - len(visible(cell)))
                text = console.render(cell) + pad
                parts.append(console.render(f"[bold]{_plain_escape(cell)}[/bold]") + pad if bold else text)
            return "  ".join(parts).rstrip()

        total_width = sum(widths) + 2 * (len(widths) - 1)
        out = []
        if self.title:
            out.append(console.render(f"[bold]{self.title}[/bold]"))
        out.append(line(self.columns, bold=True))
        out.append(console.rule_char * total_width)
        out.extend(line(row) for row in self.rows)
        return "\n".join(out)


class PlainConsole:
    """Minimal stand-in for rich.console.Console: print, rule, input."""

    def __init__(self) -> None:
        """Detect colour and UTF-8 support of stdout; set up shared output state."""
        self.color = (
            sys.stdout.isatty()
            and "NO_COLOR" not in os.environ
            and os.environ.get("TERM") != "dumb"
        )
        encoding = (sys.stdout.encoding or "").lower().replace("-", "")
        self.rule_char = "─" if encoding == "utf8" else "-"
        self.lock = threading.RLock()
        self.writer = None   # tqdm.write while tqdm bars are on screen
        self.status = None   # PlainProgress while its status line is shown

    def render(self, markup: str, color: bool | None = None) -> str:
        """Translate the supported Rich markup subset to ANSI codes, or strip it."""
        color = self.color if color is None else color
        out: list[str] = []
        stack: list[str] = []
        pos = 0
        # Walk the tags with a style stack so nested/closing tags restore styles.
        for match in _MARKUP_TAG_RE.finditer(markup):
            out.append(markup[pos:match.start()])
            pos = match.end()
            closing, names = match.group(1), (match.group(2) or "").split()
            if names and not all(n in _ANSI_CODES for n in names):
                out.append(match.group(0))  # not one of our tags: keep as text
                continue
            if closing:
                if stack:
                    stack.pop()
            else:
                stack.append(";".join(_ANSI_CODES[n] for n in names))
            if color:
                out.append("\x1b[0m" + "".join(f"\x1b[{c}m" for c in stack))
        out.append(markup[pos:])
        if color and stack:
            out.append("\x1b[0m")
        return "".join(out).replace(_LITERAL_BRACKET, "[")

    def print(self, obj: object = "") -> None:
        """Print markup or a PlainTable via tqdm.write, or around the plain status line."""
        text = obj.render(self) if isinstance(obj, PlainTable) else self.render(str(obj))
        with self.lock:
            if self.writer is not None:
                self.writer(text)
                return
            if self.status is not None:
                self.status.clear_line()
            print(text, flush=True)
            if self.status is not None:
                self.status.draw_line()

    def rule(self, title: str = "") -> None:
        """Full-width horizontal rule with a centred title."""
        width = shutil.get_terminal_size((80, 24)).columns
        label = f" {self.render(title, color=False)} " if title else ""
        side = max(3, (width - len(label)) // 2)
        self.print(f"[bold cyan]{self.rule_char * side}{_plain_escape(label)}"
                   f"{self.rule_char * side}[/bold cyan]")

    def input(self, prompt: str) -> str:
        """input() with a markup prompt."""
        return input(self.render(prompt))


class TqdmProgress:
    """tqdm backend: an overall job bar plus one bar per running transfer.

    Bars are placed in fixed slots (one per worker), so at most
    worker_count + 1 lines are ever redrawn.
    """

    def __init__(self, console: PlainConsole, tqdm_cls, worker_count: int) -> None:
        """Bar slots: position 0 is the overall bar, 1..worker_count are job bars."""
        self.console = console
        self.tqdm = tqdm_cls
        self.lock = threading.RLock()
        self.tasks: dict[int, dict] = {}
        self.free_slots = list(range(1, worker_count + 1))
        self.overall = None
        self.name_width = 12

    def __enter__(self):
        """Create the overall bar and route console output through tqdm.write."""
        self.overall = self.tqdm(
            total=0, desc="All jobs", unit="job", position=0, leave=True,
            dynamic_ncols=True, ascii=self.console.rule_char == "-",
            bar_format="{desc}: {bar} {n_fmt}/{total_fmt} jobs [{elapsed}]",
        )
        self.console.writer = self.tqdm.write
        return self

    def __exit__(self, *exc) -> None:
        """Close all bars and restore normal console output."""
        with self.lock:
            for task in self.tasks.values():
                if task["bar"] is not None:
                    task["bar"].close()
                    task["bar"] = None
            self.overall.close()
            self.console.writer = None

    def add_task(self, description: str, total: int = 100, completed: int = 0,
                 speed: str = "", status: str = "") -> int:
        """Register a job (Rich Progress signature); its bar appears when it starts."""
        with self.lock:
            task_id = len(self.tasks)
            name = self.console.render(description, color=False)
            self.tasks[task_id] = {"name": name, "bar": None, "slot": None, "start": None}
            self.name_width = min(30, max(self.name_width, len(name)))
            self.overall.total = len(self.tasks)
            self.overall.refresh()
            return task_id

    def _label(self, name: str) -> str:
        """Job name truncated to the shared label width."""
        width = self.name_width
        return name if len(name) <= width else name[: width - 1] + "~"

    def update(self, task_id: int, completed: int | None = None,
               speed: str | None = None, status: str | None = None) -> None:
        """Rich Progress-style update: create the bar on start; on finish close it
        and print one result line."""
        with self.lock:
            task = self.tasks[task_id]
            if task["bar"] is None and status in ("starting", "transferring", "finishing"):
                task["slot"] = self.free_slots.pop(0) if self.free_slots else None
                task["start"] = time.monotonic()
                task["bar"] = self.tqdm(
                    total=100, position=task["slot"], leave=False, dynamic_ncols=True,
                    desc=self._label(task["name"]).ljust(self.name_width),
                    ascii=self.console.rule_char == "-",
                )
            bar = task["bar"]
            if bar is not None:
                if completed is not None:
                    bar.n = completed
                if speed is not None:
                    task["speed"] = "" if speed == "—" else speed
                text = f"{task.get('speed', '')} {status or ''}".strip()
                # Literal text in the format string (tqdm's {postfix} adds ", ").
                text = text.replace("{", "{{").replace("}", "}}")
                bar.bar_format = "  {desc} {bar} {percentage:3.0f}% " + text
                bar.refresh()
            if _is_terminal_status(status) and not task.get("done"):
                task["done"] = True
                if bar is not None:
                    bar.close()
                    task["bar"] = None
                if task["slot"] is not None:
                    self.free_slots.append(task["slot"])
                    self.free_slots.sort()
                elapsed = _fmt_elapsed(time.monotonic() - task["start"]) if task["start"] else "-"
                ok = status.startswith(_OK_STATUSES)
                self.overall.update(1)
                label = (f"[green]{_plain_escape(status)}[/green]" if ok
                         else f"[red]{_plain_escape(status)}[/red]")
                self.tqdm.write(self.console.render(
                    f"  {label} {_plain_escape(task['name'])}  ({elapsed})"
                ))


class PlainProgress:
    """Standard-library backend.

    Terminal: one line per event (started / finished / failed) plus a single
    status line at the bottom, redrawn in place and truncated to the terminal
    width so it never wraps. Redirected output: event lines plus a summary
    line every 30 seconds, with timestamps, and no control characters.
    """

    def __init__(self, console: PlainConsole) -> None:
        """Job state plus a status ticker (1 s on a terminal, 30 s when redirected)."""
        self.console = console
        self.lock = threading.RLock()
        self.tasks: dict[int, dict] = {}
        self.done = 0
        self.interactive = sys.stdout.isatty()
        self.interval = 1.0 if self.interactive else 30.0
        self._stop = threading.Event()
        self._thread = threading.Thread(target=self._ticker, daemon=True)
        self._line_shown = False
        self._started = time.monotonic()

    def __enter__(self):
        """Start the ticker and claim the bottom status line (terminal only)."""
        if self.interactive:
            self.console.status = self
        self._thread.start()
        return self

    def __exit__(self, *exc) -> None:
        """Stop the ticker and clear the status line."""
        self._stop.set()
        self._thread.join()
        with self.console.lock:
            self.clear_line()
            self.console.status = None

    def add_task(self, description: str, total: int = 100, completed: int = 0,
                 speed: str = "", status: str = "") -> int:
        """Register a job (Rich Progress signature)."""
        with self.lock:
            task_id = len(self.tasks)
            self.tasks[task_id] = {
                "name": self.console.render(description, color=False),
                "pct": completed, "speed": "", "status": status, "start": None,
            }
            return task_id

    def update(self, task_id: int, completed: int | None = None,
               speed: str | None = None, status: str | None = None) -> None:
        """Rich Progress-style update; prints one event line on start, verify start
        and finish."""
        event = None
        with self.lock:
            task = self.tasks[task_id]
            if completed is not None:
                task["pct"] = completed
            if speed is not None:
                task["speed"] = "" if speed == "—" else speed
            if status is not None and status != task["status"]:
                if status == "starting":
                    task["start"] = time.monotonic()
                    event = ("[cyan]start [/cyan]", task["name"], "")
                elif status == "verifying":
                    elapsed = _fmt_elapsed(time.monotonic() - task["start"]) if task["start"] else "-"
                    event = ("[cyan]copied[/cyan]", task["name"], f"({elapsed}), now verifying")
                elif _is_terminal_status(status) and not _is_terminal_status(task["status"]):
                    self.done += 1
                    elapsed = _fmt_elapsed(time.monotonic() - task["start"]) if task["start"] else "-"
                    if status.startswith(_OK_STATUSES):
                        event = (f"[green]{_plain_escape(status)}[/green]", task["name"], f"({elapsed})")
                    else:
                        event = (f"[red]{_plain_escape(status)}[/red]", task["name"], f"({elapsed})")
                task["status"] = status
        if event:
            self._event(*event)

    def _event(self, label: str, name: str, extra: str) -> None:
        """Print '[done/total] label name extra' (timestamped when redirected)."""
        with self.lock:
            counter = f"[{self.done:>{len(str(len(self.tasks)))}}/{len(self.tasks)}]"
        stamp = "" if self.interactive else time.strftime("%H:%M:%S ")
        self.console.print(
            f"{stamp}{_plain_escape(counter)} {label} {_plain_escape(name)}  {extra}".rstrip()
        )

    def _summary(self, width: int) -> str:
        """One-line summary of running jobs, truncated to width."""
        with self.lock:
            active = [t for t in self.tasks.values()
                      if t["start"] is not None and not _is_terminal_status(t["status"])]
            head = (f"{self.done}/{len(self.tasks)} done, {len(active)} running, "
                    f"{_fmt_elapsed(time.monotonic() - self._started)}")
            parts = [
                f"{t['name']} " + (t["status"] if t["status"].startswith("verifying")
                                   else f"{t['pct']}%" + (f" {t['speed']}" if t["speed"] else ""))
                for t in active
            ]
        text = head + (" | " + " | ".join(parts) if parts else "")
        return text if len(text) <= width else text[: max(0, width - 3)] + "..."

    def clear_line(self) -> None:
        """Erase the status line before other output is printed."""
        if self._line_shown:
            sys.stdout.write("\r\x1b[2K")
            sys.stdout.flush()
            self._line_shown = False

    def draw_line(self) -> None:
        """Redraw the status line in place (terminal only)."""
        if not self.interactive or self._stop.is_set():
            return
        width = shutil.get_terminal_size((80, 24)).columns - 1
        sys.stdout.write("\r\x1b[2K" + self._summary(width))
        sys.stdout.flush()
        self._line_shown = True

    def _ticker(self) -> None:
        """Thread: refresh the status line, or print a periodic summary when redirected."""
        while not self._stop.wait(self.interval):
            if self.interactive:
                with self.console.lock:
                    self.draw_line()
            else:
                self.console.print(time.strftime("%H:%M:%S ") + "status: "
                                   + _plain_escape(self._summary(10_000)))


def load_ui(choice: str = "auto") -> None:
    """Select the display backend: rich, then tqdm, then plain."""
    global console, escape, Table, UI_BACKEND, _tqdm_cls, _UI_NOTE

    if choice in ("auto", "rich"):
        try:
            from rich.console import Console
            from rich.markup import escape as rich_escape
            from rich.table import Table as RichTable
        except ImportError:
            if choice == "rich":
                print("--ui rich requested, but Rich is not installed "
                      "(python3 -m pip install rich).", file=sys.stderr)
                raise SystemExit(2)
        else:
            console, escape, Table, UI_BACKEND = Console(), rich_escape, RichTable, "rich"
            return

    console, escape, Table = PlainConsole(), _plain_escape, PlainTable
    if choice in ("auto", "tqdm"):
        try:
            from tqdm import tqdm as tqdm_cls
        except ImportError:
            if choice == "tqdm":
                print("--ui tqdm requested, but tqdm is not installed "
                      "(python3 -m pip install tqdm).", file=sys.stderr)
                raise SystemExit(2)
        else:
            _tqdm_cls, UI_BACKEND = tqdm_cls, "tqdm"
            if choice == "auto":
                _UI_NOTE = ("[dim]Rich not installed; using the tqdm display "
                            "(python3 -m pip install rich for the full display).[/dim]")
            return

    UI_BACKEND = "plain"
    if choice == "auto":
        _UI_NOTE = ("[dim]Rich and tqdm not installed; using the plain display "
                    "(python3 -m pip install rich for the full display).[/dim]")


def make_progress(worker_count: int):
    """Progress display for the transfer phase, for the selected backend."""
    if UI_BACKEND == "rich":
        from rich.progress import (BarColumn, Progress, SpinnerColumn,
                                   TaskProgressColumn, TextColumn, TimeElapsedColumn)
        return Progress(
            SpinnerColumn(),
            TextColumn("[bold]{task.description}"),
            BarColumn(bar_width=24),
            TaskProgressColumn(),
            TextColumn("{task.fields[speed]:>9}"),
            TextColumn("{task.fields[status]}"),
            TimeElapsedColumn(),
            console=console,
            refresh_per_second=5,
        )
    if UI_BACKEND == "tqdm":
        return TqdmProgress(console, _tqdm_cls, worker_count)
    return PlainProgress(console)


def esc(value: object) -> str:
    """Make any value safe to embed in this script's markup and printable.

    Names decoded with surrogateescape (non-UTF-8 bytes) are shown with
    replacement characters instead of raising UnicodeEncodeError.
    """
    text = str(value)
    text = text.encode("utf-8", errors="surrogateescape").decode("utf-8", errors="replace")
    return escape(text)


# ---------------------------------------------------------------------------
# Prerequisites, remote path parsing and SSH connection
#
# setup_connection() decides how every later ssh/rsync call authenticates:
# key-based (BatchMode) or one shared ControlMaster login. SSH_OPTS carries
# the result to all callers.
# ---------------------------------------------------------------------------

def require_local_program(name: str) -> str:
    """Fail early with a clear message if a required local executable is absent."""
    executable = shutil.which(name)
    if executable is None:
        console.print(
            f"[bold red]PRECHECK FAILED:[/bold red] '{esc(name)}' was not found "
            "on the machine running this script."
        )
        if name == "rsync":
            console.print("Install it locally with: sudo apt update && sudo apt install rsync")
        raise SystemExit(2)
    console.print(f"[green]Local {esc(name)} found:[/green] {esc(executable)}")
    return executable


def check_remote_rsync(ssh_target: str) -> bool:
    """Check rsync on the remote host after SSH connectivity is confirmed."""
    console.print(f"[bold]Checking for rsync on remote machine ({esc(ssh_target)})...[/bold]")
    result = run_remote(
        ssh_target,
        "if command -v rsync >/dev/null 2>&1; then rsync --version; "
        "else echo 'RSYNC_NOT_FOUND'; exit 127; fi",
    )
    if result.returncode == 0:
        first_line = result.stdout.decode("utf-8", errors="replace").splitlines()
        version = first_line[0].strip() if first_line else "version available"
        console.print(f"[green]Remote rsync found:[/green] {esc(version)}")
        return True

    output = (result.stdout + result.stderr).decode("utf-8", errors="replace").strip()
    if result.returncode == 127 or "RSYNC_NOT_FOUND" in output:
        console.print(f"[yellow]rsync not found on the remote machine ({esc(ssh_target)}).[/yellow]")
        return False
    raise RuntimeError(
        f"PRECHECK FAILED: could not run rsync on remote machine '{ssh_target}' "
        f"(SSH command exit code {result.returncode}). Response: {output or '(no output)'}"
    )


def parse_source(value: str, option: str = "--source") -> tuple[str, str, str]:
    """
    Parse:
      user@host:/absolute/path
      host:/absolute/path
      ssh_alias:/absolute/path
      [IPv6-address]:/absolute/path
      user@[IPv6-address]:/absolute/path

    Returns (ssh_target, rsync_target, remote_path). They differ only for IPv6:
    ssh takes the bare address, rsync needs it in brackets.
    """
    ipv6 = re.fullmatch(r"((?:[^@\s\[\]]+@)?)\[([0-9A-Fa-f:.%]+)\]:(.*)", value, re.DOTALL)
    if ipv6:
        user, host, remote_path = ipv6.groups()
        ssh_target = f"{user}{host}"
        rsync_target = f"{user}[{host}]"
    else:
        if ":" not in value:
            raise ValueError(
                f"Invalid {option}. Use SSH_DESTINATION:/absolute/remote/path, "
                "for example gateway:/home/user/data"
            )
        ssh_target, remote_path = value.split(":", 1)
        if "[" in ssh_target or "]" in ssh_target:
            raise ValueError(
                f"Invalid {option}. Write IPv6 addresses in brackets followed by "
                "':', e.g. user@[2001:db8::10]:/data"
            )
        rsync_target = ssh_target

    if not ssh_target or not remote_path.startswith("/"):
        raise ValueError(
            f"Invalid {option}. The SSH target must precede ':' and the "
            "remote path must be absolute, e.g. user@server:/data/results"
        )
    if ssh_target.startswith("-"):
        # Would otherwise be read by ssh/rsync as a command-line option.
        raise ValueError("The SSH destination must not start with '-'.")
    if any(ch.isspace() for ch in ssh_target):
        raise ValueError("Whitespace is not supported in the SSH destination.")
    if "\x00" in remote_path:
        raise ValueError("The remote path contains an invalid NUL character.")
    return ssh_target, rsync_target, remote_path.rstrip("/") or "/"


def run_remote(ssh_target: str, remote_command: str,
               timeout: float | None = None) -> subprocess.CompletedProcess:
    """Run a command on the server. With a timeout, a command that does not
    finish in time is killed and reported with exit code 124."""
    command = ["ssh", *SSH_OPTS, ssh_target, remote_command]
    try:
        return subprocess.run(command, stdin=subprocess.DEVNULL, stdout=subprocess.PIPE,
                              stderr=subprocess.PIPE, check=False, timeout=timeout)
    except subprocess.TimeoutExpired:
        return subprocess.CompletedProcess(command, 124, b"", b"timed out")


def rsync_rsh() -> str:
    """The ssh command rsync should use, with the current connection options."""
    return shlex.join(["ssh", *SSH_OPTS])


def setup_connection(ssh_target: str) -> str:
    """Establish how all later connections authenticate.

    Returns "key" when a non-interactive (key/ssh-agent) login works, or
    "shared" after opening one interactive login that every later connection
    reuses through an SSH ControlMaster socket.
    """
    global _MUX_DIR, _MUX_SOCKET, _MUX_TARGET

    console.print(f"[bold]Checking SSH connection:[/bold] {esc(ssh_target)}")
    batch = subprocess.run(
        ["ssh", "-o", "BatchMode=yes", *CONNECT_TIMEOUT, ssh_target, "true"],
        stdin=subprocess.DEVNULL,
        stdout=subprocess.DEVNULL,
        stderr=subprocess.PIPE,
        check=False,
    )
    if batch.returncode == 0:
        console.print("[green]Key-based SSH login works; using it for all transfers.[/green]")
        return "key"

    detail = batch.stderr.decode("utf-8", errors="replace").strip()
    console.print(
        "[yellow]Key-based (non-interactive) SSH login is not available"
        + (f": {esc(detail)}" if detail else "")
        + "[/yellow]"
    )
    console.print(
        "[bold]Opening one shared SSH login.[/bold] SSH may ask you to confirm the "
        "host key and/or enter your password once; all transfers then reuse "
        "this connection."
    )

    # Short private directory: Unix socket paths are limited to ~104 bytes,
    # and mkdtemp creates the directory with mode 0700.
    _MUX_DIR = tempfile.mkdtemp(prefix="ravenx-", dir="/tmp" if os.path.isdir("/tmp") else None)
    _MUX_SOCKET = os.path.join(_MUX_DIR, "cm")
    _MUX_TARGET = ssh_target

    master = subprocess.run(
        [
            "ssh",
            "-o", "ControlMaster=yes",
            "-o", f"ControlPath={_MUX_SOCKET}",
            # Closed explicitly by close_shared_connection(). As a safety net
            # (e.g. after `kill -9`), the master also exits by itself once it
            # has had no sessions for 10 minutes.
            "-o", "ControlPersist=10m",
            "-o", "ServerAliveInterval=30",
            "-o", "ServerAliveCountMax=4",
            *CONNECT_TIMEOUT,
            "-f", "-N",  # authenticate in the foreground, then go to background
            ssh_target,
        ],
        check=False,
    )
    if master.returncode != 0:
        close_shared_connection()
        raise RuntimeError(
            f"SSH connection/authentication failed for '{ssh_target}' "
            f"(exit code {master.returncode}). Check DNS/network/VPN, SSH "
            "port access, username, host key, and password."
        )

    check = subprocess.run(
        ["ssh", "-o", f"ControlPath={_MUX_SOCKET}", "-O", "check", ssh_target],
        stdin=subprocess.DEVNULL,
        stdout=subprocess.DEVNULL,
        stderr=subprocess.PIPE,
        check=False,
    )
    if check.returncode != 0:
        detail = check.stderr.decode("utf-8", errors="replace").strip()
        close_shared_connection()
        raise RuntimeError(
            "The shared SSH connection could not be confirmed after login"
            + (f": {detail}" if detail else ".")
        )

    # Every later connection goes through the socket. BatchMode stays on, so
    # if the shared connection is lost, transfers fail instead of prompting.
    SSH_OPTS[:] = [
        "-o", "BatchMode=yes",
        *CONNECT_TIMEOUT,
        "-o", "ControlMaster=no",
        "-o", f"ControlPath={_MUX_SOCKET}",
    ]
    console.print("[green]Shared SSH login established.[/green]")
    return "shared"


def close_shared_connection() -> None:
    """Close the shared login (if any) and remove its socket directory."""
    global _MUX_DIR, _MUX_SOCKET, _MUX_TARGET
    if _MUX_SOCKET and _MUX_TARGET and os.path.exists(_MUX_SOCKET):
        subprocess.run(
            ["ssh", "-o", f"ControlPath={_MUX_SOCKET}", "-O", "exit", _MUX_TARGET],
            stdin=subprocess.DEVNULL,
            stdout=subprocess.DEVNULL,
            stderr=subprocess.DEVNULL,
            check=False,
        )
    if _MUX_DIR:
        shutil.rmtree(_MUX_DIR, ignore_errors=True)
    _MUX_DIR = _MUX_SOCKET = _MUX_TARGET = None


# ---------------------------------------------------------------------------
# Source discovery and destination checks
#
# Destinations are only checked here; they are created after the user
# confirms the plan (create_destination / create_remote_destination).
# ---------------------------------------------------------------------------

def _remote_find(ssh_target: str, remote_path: str, type_test: str) -> list[str]:
    """List immediate entries of remote_path matching a find type test.

    Uses only POSIX/BSD-compatible find options (no GNU -printf), so it also
    works on macOS/BSD remotes. Output is NUL-separated for unusual names.
    """
    quoted_path = shlex.quote(remote_path)
    command = (
        f"cd {quoted_path} && "
        f"find . -mindepth 1 -maxdepth 1 {type_test} -print0"
    )
    result = run_remote(ssh_target, command)
    if result.returncode != 0:
        stderr = result.stderr.decode("utf-8", errors="replace").strip()
        raise RuntimeError(
            f"Remote source directory is missing or inaccessible: {remote_path}"
            + (f"\nRemote response: {stderr}" if stderr else "")
        )
    names = []
    for raw in result.stdout.split(b"\0"):
        if not raw:
            continue
        if raw.startswith(b"./"):
            raw = raw[2:]
        names.append(raw.decode("utf-8", errors="surrogateescape"))
    return sorted(names)


def discover_remote_folders(ssh_target: str, remote_path: str) -> tuple[list[str], int]:
    """Return (immediate subdirectories, count of other top-level entries).

    Other top-level entries are regular files, symlinks (including symlinks to
    directories, which are copied as symlinks) and special files.
    """
    folders = _remote_find(ssh_target, remote_path, "-type d")
    top_level_others = _remote_find(ssh_target, remote_path, "! -type d")
    if not folders and not top_level_others:
        raise RuntimeError(f"The remote source directory is empty: {remote_path}")
    return folders, len(top_level_others)


def discover_local_folders(source: str) -> tuple[Path, list[str], int, int]:
    """Push mode: (resolved source, immediate subfolders, count of other
    top-level entries, total size in bytes). Symlinks are not followed: a
    symlink to a directory is an 'other' entry and is copied as a symlink."""
    root = Path(source).expanduser()
    if not root.is_dir():
        raise RuntimeError(f"Local source is missing or not a directory: {root}")
    root = root.resolve()
    folders: list[str] = []
    others = 0
    try:
        with os.scandir(root) as entries:
            for entry in entries:
                if entry.is_dir(follow_symlinks=False):
                    folders.append(entry.name)
                else:
                    others += 1
    except OSError as exc:
        raise RuntimeError(f"Cannot read local source '{root}': {exc}") from exc
    if not folders and not others:
        raise RuntimeError(f"The local source directory is empty: {root}")

    # Total size of regular files (lstat: symlinks are not followed).
    total = 0
    for dirpath, _dirs, files in os.walk(root, onerror=lambda e: None):
        for name in files:
            try:
                total += os.lstat(os.path.join(dirpath, name)).st_size
            except OSError:
                pass  # unreadable files are reported by rsync itself
    return root, sorted(folders), others, total


def prepare_remote_destination(ssh_target: str, remote_path: str) -> Tuple[int, bool]:
    """Push mode: check (without creating anything) that the remote destination,
    or its nearest existing parent, accepts a write. Returns (free bytes,
    destination already exists). Creation happens only after confirmation."""
    quoted = shlex.quote(remote_path)
    command = (
        f"d={quoted}; while [ ! -e \"$d\" ]; do d=$(dirname -- \"$d\"); done; "
        "[ -d \"$d\" ] || { echo \"not a directory: $d\" >&2; exit 4; }; "
        "cd -- \"$d\" && p=.ravenx_write_test_$$ && : > \"$p\" && rm -f -- \"$p\" || exit 5; "
        "printf '__RX_FREE=%s\\n' \"$(df -Pk . | awk 'NR==2 {print $4}')\"; "
        f"[ -e {quoted} ] && echo __RX_EXISTS=yes; true"
    )
    result = run_remote(ssh_target, command)
    stderr = result.stderr.decode("utf-8", errors="replace").strip()
    if result.returncode != 0:
        raise RuntimeError(
            f"Remote destination is not writable or cannot be created: "
            f"{remote_path}" + (f"\nRemote response: {stderr}" if stderr else "")
        )
    output = result.stdout.decode("utf-8", errors="replace")
    free = re.search(r"^__RX_FREE=(\d+)$", output, re.M)
    if not free:
        raise RuntimeError(f"Could not read free space for remote destination {remote_path}.")
    return int(free.group(1)) * 1024, "__RX_EXISTS=yes" in output


def create_remote_destination(ssh_target: str, remote_path: str) -> None:
    """Push mode: mkdir -p the remote destination (only after confirmation)."""
    result = run_remote(ssh_target, f"mkdir -p -- {shlex.quote(remote_path)}")
    if result.returncode != 0:
        detail = result.stderr.decode("utf-8", errors="replace").strip()
        raise RuntimeError(f"Could not create remote destination {remote_path}: {detail}")


def _fmt_bytes(n: float) -> str:
    """Human-readable size using 1024-based units."""
    for unit in ("B", "KB", "MB", "GB", "TB"):
        if n < 1024 or unit == "TB":
            return f"{n:.1f} {unit}" if unit != "B" else f"{int(n)} B"
        n /= 1024
    return f"{n:.1f} TB"


def prepare_destination(destination: str) -> Tuple[Path, bool]:
    """Pull mode: check (without creating anything) that the destination, or its
    nearest existing parent, accepts a write. Returns (resolved destination,
    already exists). Creation happens only after confirmation."""
    target = Path(destination).expanduser().resolve()
    if target.exists():
        if not target.is_dir():
            raise RuntimeError(f"Destination exists but is not a directory: {target}")
        probe_dir, existed = target, True
    else:
        probe_dir = target.parent
        while not probe_dir.exists():
            probe_dir = probe_dir.parent
        if not probe_dir.is_dir():
            raise RuntimeError(f"Cannot create destination {target}: {probe_dir} is not a directory.")
        existed = False

    probe = probe_dir / f".ravenx_write_test_{os.getpid()}"
    try:
        with probe.open("x", encoding="utf-8") as handle:
            handle.write("write test\n")
            handle.flush()
            os.fsync(handle.fileno())
        probe.unlink()
    except OSError as exc:
        try:
            probe.unlink()
        except OSError:
            pass
        raise RuntimeError(
            f"Destination is not writable: a test file could not be created in "
            f"'{probe_dir}' ({exc}). Check mount status, permissions and free space."
        ) from exc
    return target, existed


def create_destination(target: Path) -> None:
    """Pull mode: create the local destination (only after confirmation)."""
    try:
        target.mkdir(parents=True, exist_ok=True)
    except OSError as exc:
        raise RuntimeError(f"Could not create destination '{target}': {exc}") from exc


# ---------------------------------------------------------------------------
# Job scheduling and the rsync copy/verify jobs
#
# One job per immediate subfolder (+ one for top-level files). Each worker
# runs copy then, with --verify, a checksum dry run of the same job.
# ---------------------------------------------------------------------------

def _wait_for_start_slot() -> bool:
    """Space out rsync launches. Returns False if the run was interrupted."""
    global _next_start
    with _START_LOCK:
        delay = _next_start - time.monotonic()
        if delay > 0 and _STOP.wait(delay):
            return False
        _next_start = max(_next_start, time.monotonic()) + START_SPACING_S
    return not _STOP.is_set()


def terminate_all_transfers() -> None:
    """Stop queued transfers from starting and terminate running rsyncs."""
    _STOP.set()
    with _PROCS_LOCK:
        procs = list(_PROCS)
    for proc in procs:
        try:
            proc.terminate()
        except OSError:
            pass


@dataclass
class JobResult:
    """Outcome of one job: the copy and, with --verify, its checksum check."""
    label: str
    code: int                 # rsync exit code of the copy (or CODE_*)
    log_path: Path
    verify: str = "not requested"  # not requested | skipped | verified | differences | error | cancelled
    checked: int = 0               # items compared by the checksum check
    differences: list[str] = field(default_factory=list)
    verify_detail: str = ""
    skipped_special: int = 0       # pipes/sockets/devices: never copied, by design


def _stream_rsync(command: list[str], on_line, raw_log=None, stderr=subprocess.STDOUT) -> int:
    """Run rsync, call on_line() for every output line (\\r or \\n separated)."""
    proc = subprocess.Popen(
        command,
        stdin=subprocess.DEVNULL,
        stdout=subprocess.PIPE,
        stderr=stderr,
        bufsize=0,
    )
    with _PROCS_LOCK:
        _PROCS.add(proc)
    if _STOP.is_set():  # interrupted between the caller's check and Popen
        proc.terminate()
    try:
        assert proc.stdout is not None
        decoder = codecs.getincrementaldecoder("utf-8")(errors="replace")
        buffer = ""
        # Read raw chunks: progress2 updates end in '\r', not '\n'.
        while True:
            chunk = os.read(proc.stdout.fileno(), 65536)
            decoded = decoder.decode(chunk, final=not chunk)
            if decoded:
                if raw_log is not None:
                    raw_log.write(decoded)
                    raw_log.flush()
                buffer += decoded
                parts = re.split(r"[\r\n]+", buffer)
                buffer = parts.pop()
                for line in parts:
                    on_line(line)
            if not chunk:
                break
        if buffer:
            on_line(buffer)
        return proc.wait()
    finally:
        if proc.stdout is not None:
            proc.stdout.close()  # read to the end above; release the pipe now
        with _PROCS_LOCK:
            _PROCS.discard(proc)


def _job_paths(push: bool, rsync_target: str, remote_path: str, local_root: Path,
               folder: str | None) -> tuple[str, str, list[str], Path | None]:
    """(rsync source, rsync destination, extra rsync args, local folder to
    create first or None) for one job, in either direction."""
    base = remote_path.rstrip("/")
    remote = f"{rsync_target}:{base}/" + (f"{folder}/" if folder is not None else "")
    local_dir = local_root if folder is None else local_root / folder
    local = str(local_dir) + "/"
    # Directories are handled by their own jobs; the top-level job covers only
    # the other top-level entries (files, symlinks, special files).
    extra = ["--exclude=*/"] if folder is None else []
    if push:
        # rsync creates the last path component on the server; the parent
        # (the destination root) was created by create_remote_destination().
        return local, remote, extra, None
    return remote, local, extra, local_dir


def _verify_job(src: str, dst: str, extra: list[str], log,
                result: JobResult, total_items: int | None,
                progress, task_id: int) -> None:
    """Checksum-compare one job's source and destination (read-only dry run).

    rsync lists every item (--info=name2). Per rsync's itemize format, an item
    whose first character is '.' is not being updated (at most attributes
    differ, which this script does not preserve); anything else means the
    destination copy is missing or differs in content.
    """
    command = [
        "rsync",
        "-rlnc",  # same file types as the copy; -n: change nothing; -c: compare contents
        "--no-inc-recursive",
        "--itemize-changes",
        "--out-format=%i %n",
        "--info=name2",  # also list unchanged items, so progress can be counted
        "-s",
        "-e", rsync_rsh(),
        *extra,
        src,
        dst,
    ]
    log.write("\n\n=== CHECKSUM VERIFICATION ===\nCOMMAND: " + shlex.join(command) + "\n")
    log.flush()

    unrecognised: list[str] = []
    last_shown = 0.0
    started = time.monotonic()

    def show(force: bool = False) -> None:
        """Throttled (0.5 s) progress update; force=True bypasses the throttle."""
        nonlocal last_shown
        now = time.monotonic()
        if not force and now - last_shown < 0.5:
            return
        last_shown = now
        if result.checked == 0:
            # With -c, the sending side checksums every file of the job before
            # rsync reports any item, so there is no per-item count yet.
            progress.update(task_id, completed=0, speed="—",
                            status=f"verifying: source checksums {_fmt_elapsed(now - started)}")
        elif total_items:
            pct = min(99, int(result.checked * 100 / total_items))
            progress.update(task_id, completed=pct, speed="—",
                            status=f"verifying {result.checked:,}/{total_items:,}")
        else:
            progress.update(task_id, speed="—", status=f"verifying {result.checked:,} items")

    skipped: list[str] = []

    def on_line(line: str) -> None:
        """Classify one rsync line: skipped special file, itemized entry, or unrecognised."""
        if not line.strip():
            return
        if SKIP_NONREG_RE.match(line):
            skipped.append(line)  # special file: not copied by design, not a difference
            return
        match = ITEMIZE_RE.match(line)
        if match is None:
            unrecognised.append(line)
            return
        result.checked += 1
        if match.group(1) != ".":
            result.differences.append(line)
        show()

    progress.update(task_id, completed=0, speed="—", status="verifying")
    heartbeat_stop = threading.Event()

    def heartbeat() -> None:
        # Keeps the display moving while rsync is silent (remote checksum phase).
        """Thread: tick the display every second while rsync is silent."""
        while not heartbeat_stop.wait(1.0):
            if result.checked == 0:
                show(force=True)

    beat = threading.Thread(target=heartbeat, daemon=True)
    beat.start()
    try:
        with tempfile.TemporaryFile() as err:
            code = _stream_rsync(command, on_line, stderr=err)
            err.seek(0)
            stderr_text = err.read().decode("utf-8", errors="replace").strip()
    finally:
        heartbeat_stop.set()
        beat.join()
    show(force=True)

    result.skipped_special = len(skipped)
    log.write(f"Items compared: {result.checked}\n")
    if skipped:
        log.write(f"Special files skipped (pipes/sockets/devices are not copied) "
                  f"({len(skipped)}):\n" + "\n".join(skipped) + "\n")
    if result.differences:
        log.write(f"Missing or different ({len(result.differences)}):\n")
        log.write("\n".join(result.differences) + "\n")
    if unrecognised:
        log.write(f"Unrecognised output ({len(unrecognised)}):\n" + "\n".join(unrecognised) + "\n")
    if stderr_text:
        log.write("rsync messages:\n" + stderr_text + "\n")
    log.write(f"Verification rsync exit code: {code}\n")
    log.flush()

    if _STOP.is_set():
        result.verify = "cancelled"
    elif code != 0:
        result.verify = "error"
        result.verify_detail = f"rsync exit {code}"
    elif unrecognised:
        # Do not guess what these lines mean: the check is not confirmed.
        result.verify = "error"
        result.verify_detail = f"{len(unrecognised)} unrecognised output line(s)"
    elif result.differences:
        result.verify = "differences"
    else:
        result.verify = "verified"


def transfer_folder(
    label: str,
    folder: str | None,
    rsync_target: str,
    remote_path: str,
    destination: Path,
    log_path: Path,
    progress,
    task_id: int,
    verify: bool,
    push: bool = False,
) -> JobResult:
    """Copy one immediate subfolder (or, folder=None, the top-level files),
    then, if requested, checksum-verify that same job right away."""
    src, dst, extra, local_mkdir = _job_paths(push, rsync_target, remote_path, destination, folder)
    command = [
        "rsync",
        "-rltvh",
        "--partial",
        "--info=progress2",
        "--no-inc-recursive",  # stable overall percentage for progress2
        "--outbuf=L",
        "-s",  # protect remote paths/arguments from remote-shell interpretation
        "-e", rsync_rsh(),
        *extra,
        src,
        dst,
    ]
    result = JobResult(label, CODE_SCRIPT_ERROR, log_path,
                       verify="not requested" if not verify else "skipped")

    try:
        if not _wait_for_start_slot():
            progress.update(task_id, speed="—", status="cancelled")
            result.code = CODE_CANCELLED
            return result

        progress.update(task_id, status="starting", speed="—")
        if local_mkdir is not None:
            local_mkdir.mkdir(parents=True, exist_ok=True)
        total_items: int | None = None

        def on_line(line: str) -> None:
            """Parse progress2 lines: percent/speed for display, to-chk total for verify."""
            nonlocal total_items
            match = PROGRESS_RE.match(line)
            if match:
                progress.update(task_id, completed=int(match.group(2)),
                                speed=match.group(3).strip(), status="transferring")
            # progress2 ends with "(xfr#N, to-chk=0/TOTAL)": TOTAL is the number
            # of items in this job, used as the total for verification progress.
            chk = TO_CHK_RE.search(line)
            if chk:
                total_items = int(chk.group(1))

        with log_path.open("w", encoding="utf-8", errors="replace") as log:
            log.write("COMMAND: " + shlex.join(command) + "\n\n")
            log.flush()
            result.code = _stream_rsync(command, on_line, raw_log=log)

            if result.code != 0:
                if _STOP.is_set():
                    status = "interrupted"
                elif result.code == 24:
                    status = "FAILED (24: source files vanished)"
                else:
                    status = f"FAILED ({result.code})"
                progress.update(task_id, speed="—", status=status)
                return result  # verify stays "skipped": the copy did not succeed

            if not verify:
                progress.update(task_id, completed=100, speed="—", status="complete")
                return result

            if _STOP.is_set():
                result.verify = "cancelled"
                progress.update(task_id, speed="—", status="interrupted")
                return result
            _verify_job(src, dst, extra, log, result,
                        total_items, progress, task_id)

        _final_verify_status(result, progress, task_id)
        return result

    except Exception as exc:
        try:
            with log_path.open("a", encoding="utf-8", errors="replace") as log:
                log.write(f"\nSCRIPT ERROR: {exc}\n")
        except OSError:
            pass  # the error is still reported through the result
        progress.update(task_id, speed="—", status="SCRIPT ERROR")
        if result.code == 0:
            result.verify, result.verify_detail = "error", f"script error: {exc}"
        else:
            result.code = CODE_SCRIPT_ERROR
        return result


def _final_verify_status(result: JobResult, progress, task_id: int) -> None:
    """Set a job's final display status from JobResult.verify."""
    if result.verify == "verified":
        progress.update(task_id, completed=100, speed="—",
                        status=f"verified ({_items(result.checked)})")
    elif result.verify == "differences":
        progress.update(task_id, speed="—",
                        status=f"VERIFY: {len(result.differences):,} differ")
    elif result.verify == "cancelled":
        progress.update(task_id, speed="—", status="interrupted")
    else:
        detail = result.verify_detail.replace("[", "(").replace("]", ")")
        progress.update(task_id, speed="—", status=f"VERIFY FAILED ({detail})")


# ---------------------------------------------------------------------------
# tar-over-SSH fallback (used when rsync is missing on either machine)
#
# Per job: list both sides (type, size, mtime, symlink target), send only
# entries that are missing or differ (size or whole-second mtime; symlink
# target), streamed as ONE tar stream through ssh. Nothing is deleted.
# Verification: sha256sum (or md5sum) on the remote side, Python hashlib
# locally, compared file by file.
# Requirements (checked up front): GNU tar on both machines, GNU find on the
# remote machine, and for --verify, sha256sum or md5sum on the remote machine.
# ---------------------------------------------------------------------------

COPY_METHOD = "rsync"          # "rsync" or "tar", set in main()
REMOTE_HASH_TOOL: str | None = None   # "sha256sum" or "md5sum" (tar mode, --verify)

# One manifest entry: (type, size, mtime in whole seconds, symlink target)
Entry = Tuple[str, int, int, str]  # typing.Tuple: Python 3.8 compatible


def _remote_manifest(ssh_target: str, remote_dir: str, top_level: bool) -> dict[str, Entry]:
    """List remote_dir (recursively, or only its non-directory top level).
    A missing directory gives an empty manifest."""
    q = shlex.quote(remote_dir)
    depth = "-maxdepth 1 ! -type d " if top_level else ""
    command = (
        f"if [ -d {q} ]; then cd {q} && "
        f"find . -mindepth 1 {depth}-printf '%y\\0%s\\0%T@\\0%l\\0%P\\0'; "
        "else exit 3; fi"
    )
    result = run_remote(ssh_target, command)
    if result.returncode == 3:
        return {}
    if result.returncode != 0:
        detail = result.stderr.decode("utf-8", errors="replace").strip()
        raise RuntimeError(f"Could not list remote folder {remote_dir}: {detail or 'exit ' + str(result.returncode)}")
    fields = result.stdout.split(b"\0")
    manifest: dict[str, Entry] = {}
    # -printf emits 5 NUL-terminated fields per entry.
    for i in range(0, len(fields) - 4, 5):
        kind, size, mtime, link, path = fields[i:i + 5]
        name = path.decode("utf-8", errors="surrogateescape")
        manifest[name] = (
            kind.decode(), int(size), int(float(mtime)),
            link.decode("utf-8", errors="surrogateescape"),
        )
    return manifest


def _local_manifest(local_dir: Path, top_level: bool) -> dict[str, Entry]:
    """Local counterpart of _remote_manifest: {relpath: Entry}, symlinks not followed;
    top_level lists only non-directory entries."""
    manifest: dict[str, Entry] = {}
    if not local_dir.is_dir():
        return manifest

    def add(full: str, rel: str) -> None:
        """Add one path by lstat() type; unreadable paths are skipped."""
        try:
            st = os.lstat(full)
        except OSError:
            return
        if stat.S_ISDIR(st.st_mode):
            manifest[rel] = ("d", 0, int(st.st_mtime), "")
        elif stat.S_ISREG(st.st_mode):
            manifest[rel] = ("f", st.st_size, int(st.st_mtime), "")
        elif stat.S_ISLNK(st.st_mode):
            manifest[rel] = ("l", 0, int(st.st_mtime), os.readlink(full))
        else:
            manifest[rel] = ("s", 0, int(st.st_mtime), "")  # special: never copied

    if top_level:
        with os.scandir(local_dir) as entries:
            for e in entries:
                if not e.is_dir(follow_symlinks=False):
                    add(e.path, e.name)
        return manifest
    root = str(local_dir)
    for dirpath, dirnames, filenames in os.walk(root, followlinks=False):
        rel_dir = os.path.relpath(dirpath, root)
        for name in dirnames + filenames:
            rel = name if rel_dir == "." else f"{rel_dir}/{name}"
            add(os.path.join(dirpath, name), rel)
    return manifest


def _entries_to_send(src: dict[str, Entry], dst: dict[str, Entry]) -> list[str]:
    """Paths to send: missing at the destination or different (rsync-like
    quick check: size and whole-second modification time; symlink target)."""
    send = []
    for path in sorted(src):
        kind, size, mtime, link = src[path]
        if kind not in ("f", "d", "l"):
            continue
        other = dst.get(path)
        if other is None or other[0] != kind:
            send.append(path)
        elif kind == "f" and (other[1] != size or other[2] != mtime):
            send.append(path)
        elif kind == "l" and other[3] != link:
            send.append(path)
    return send


def _tar_create() -> list[str]:
    # Option order matters: --null/--no-recursion must precede -T.
    """GNU tar argv: archive a NUL-separated path list from stdin, no recursion."""
    return ["tar", "--null", "--no-recursion", "-cf", "-", "-T", "-"]


def _tar_extract() -> list[str]:
    """GNU tar argv: extract stdin into the cwd without archive ownership."""
    return ["tar", "-xf", "-", "--no-same-owner"]


def _spawn(command: list[str], **kwargs) -> subprocess.Popen:
    """Popen that registers the process for terminate_all_transfers()."""
    proc = subprocess.Popen(command, **kwargs)
    with _PROCS_LOCK:
        _PROCS.add(proc)
    if _STOP.is_set():
        proc.terminate()
    return proc


def _forget(*procs: subprocess.Popen) -> None:
    """Unregister processes started with _spawn() after they exited."""
    with _PROCS_LOCK:
        for p in procs:
            _PROCS.discard(p)


def _tar_stream(push: bool, ssh_target: str, remote_dir: str, local_dir: Path,
                paths: list[str], total_bytes: int, log, progress, task_id: int) -> int:
    """Send `paths` as one tar stream. Returns 0 on success, else the first
    non-zero exit code (producer side first)."""
    q = shlex.quote(remote_dir)
    if push:
        producer_cmd = _tar_create()
        consumer_cmd = ["ssh", *SSH_OPTS, ssh_target,
                        f"mkdir -p -- {q} && cd -- {q} && " + " ".join(_tar_extract())]
        producer_cwd, consumer_cwd = str(local_dir), None
    else:
        local_dir.mkdir(parents=True, exist_ok=True)
        producer_cmd = ["ssh", *SSH_OPTS, ssh_target, f"cd -- {q} && " + " ".join(_tar_create())]
        consumer_cmd = _tar_extract()
        producer_cwd, consumer_cwd = None, str(local_dir)
    log.write(f"PRODUCER: {shlex.join(producer_cmd)}\nCONSUMER: {shlex.join(consumer_cmd)}\n"
              f"Entries to send: {len(paths)} ({_fmt_bytes(total_bytes)})\n")
    log.flush()

    with tempfile.TemporaryFile() as perr, tempfile.TemporaryFile() as cerr:
        producer = _spawn(producer_cmd, cwd=producer_cwd, stdin=subprocess.PIPE,
                          stdout=subprocess.PIPE, stderr=perr)
        consumer = _spawn(consumer_cmd, cwd=consumer_cwd, stdin=subprocess.PIPE,
                          stdout=subprocess.DEVNULL, stderr=cerr)

        def feed_list() -> None:
            """Thread: write the NUL-separated path list to tar's stdin, then close it."""
            try:
                for p in paths:
                    producer.stdin.write(p.encode("utf-8", errors="surrogateescape") + b"\0")
                producer.stdin.close()
            except (BrokenPipeError, OSError):
                pass

        feeder = threading.Thread(target=feed_list, daemon=True)
        feeder.start()
        # tar adds a 512-byte header per entry and pads files to 512 bytes.
        expected = max(1, total_bytes + 1024 * len(paths))
        sent, t0, last = 0, time.monotonic(), 0.0
        try:
            # Relay producer -> consumer in 1 MiB chunks, counting bytes for progress.
            while True:
                chunk = producer.stdout.read(1 << 20)
                if not chunk:
                    break
                consumer.stdin.write(chunk)
                sent += len(chunk)
                now = time.monotonic()
                if now - last >= 0.5:
                    last = now
                    rate = sent / max(now - t0, 1e-6)
                    progress.update(task_id, completed=min(99, int(sent * 100 / expected)),
                                    speed=_fmt_bytes(rate) + "/s", status="transferring")
        except (BrokenPipeError, OSError):
            pass  # the failing side's exit code and stderr are reported below
        finally:
            try:
                consumer.stdin.close()
            except OSError:
                pass
            feeder.join()
            p_code, c_code = producer.wait(), consumer.wait()
            producer.stdout.close()
            _forget(producer, consumer)
        for label, f in (("producer", perr), ("consumer", cerr)):
            f.seek(0)
            text = f.read().decode("utf-8", errors="replace").strip()
            if text:
                log.write(f"{label} messages:\n{text}\n")
        log.write(f"producer exit {p_code}, consumer exit {c_code}; {sent} bytes streamed\n")
        log.flush()
    return p_code or c_code


def _parse_hash_line(line: bytes) -> tuple[str, str] | None:
    """Parse 'HASH  name' from sha256sum/md5sum; names with backslash or
    newline are escaped and the line starts with a backslash."""
    escaped = line.startswith(b"\\")
    if escaped:
        line = line[1:]
    digest, sep, name = line.partition(b"  ")
    if not sep or not digest:
        return None
    text = name.decode("utf-8", errors="surrogateescape")
    if escaped:
        out, i = [], 0
        while i < len(text):
            if text[i] == "\\" and i + 1 < len(text):
                out.append({"n": "\n", "\\": "\\"}.get(text[i + 1], text[i + 1]))
                i += 2
            else:
                out.append(text[i])
                i += 1
        text = "".join(out)
    return text, digest.decode("ascii", errors="replace").lower()


def _verify_tar_job(push: bool, ssh_target: str, remote_dir: str, local_dir: Path,
                    top_level: bool, log, result: JobResult, progress, task_id: int) -> None:
    """Compare every source entry with the destination: directories exist,
    symlink targets match, file contents match by hash."""
    remote = _remote_manifest(ssh_target, remote_dir, top_level)
    local = _local_manifest(local_dir, top_level)
    src, dst = (local, remote) if push else (remote, local)
    files = sorted(p for p, e in src.items() if e[0] == "f")
    specials = sorted(p for p, e in src.items() if e[0] not in ("f", "d", "l"))
    result.skipped_special = len(specials)
    total_steps = max(1, 2 * len(files))
    done = 0
    lock = threading.Lock()
    last = [0.0]

    def tick() -> None:
        """Count one hashed file (either side); update progress at most every 0.5 s."""
        nonlocal done
        with lock:
            done += 1
            now = time.monotonic()
            if now - last[0] >= 0.5:
                last[0] = now
                progress.update(task_id, completed=min(99, done * 100 // total_steps), speed="—",
                                status=f"verifying {done // 2:,}/{len(files):,} files")

    algo = REMOTE_HASH_TOOL or "sha256sum"
    q = shlex.quote(remote_dir)
    # Hash exactly the source's files (sent as a NUL-separated list), never
    # unrelated files that happen to exist in a push destination.
    remote_cmd = ["ssh", *SSH_OPTS, ssh_target, f"cd -- {q} && xargs -0 -r {algo} --"]
    log.write(f"\n\n=== CHECKSUM VERIFICATION ({algo}) ===\nREMOTE: {shlex.join(remote_cmd)}\n")
    log.flush()

    remote_hashes: dict[str, str] = {}
    unrecognised: list[str] = []
    progress.update(task_id, completed=0, speed="—", status="verifying")
    with tempfile.TemporaryFile() as err:
        proc = _spawn(remote_cmd, stdin=subprocess.PIPE, stdout=subprocess.PIPE, stderr=err)

        def feed_list() -> None:
            """Thread: send the NUL-separated file list to the remote hash command."""
            try:
                for p in files:
                    proc.stdin.write(p.encode("utf-8", errors="surrogateescape") + b"\0")
                proc.stdin.close()
            except (BrokenPipeError, OSError):
                pass

        feeder = threading.Thread(target=feed_list, daemon=True)
        feeder.start()

        def read_remote() -> None:
            """Thread: parse remote 'HASH  name' lines into remote_hashes."""
            for raw in proc.stdout:
                parsed = _parse_hash_line(raw.rstrip(b"\n"))
                if parsed is None:
                    unrecognised.append(raw.decode("utf-8", errors="replace").rstrip())
                else:
                    remote_hashes[parsed[0]] = parsed[1]
                    tick()

        reader = threading.Thread(target=read_remote, daemon=True)
        reader.start()
        local_hashes: dict[str, str] = {}
        local_errors: list[str] = []
        # Hash locally only the source's files that exist here as regular files.
        local_paths = [p for p in files if local.get(p, ("",))[0] == "f"]
        for path in local_paths:
            if _STOP.is_set():
                break
            h = hashlib.new(algo.replace("sum", ""))
            try:
                with open(local_dir / path, "rb") as f:
                    for block in iter(lambda: f.read(1 << 20), b""):
                        h.update(block)
                local_hashes[path] = h.hexdigest()
            except OSError as exc:
                local_errors.append(f"unreadable  {path}  ({exc})")
            tick()
        feeder.join()
        reader.join()
        code = proc.wait()
        proc.stdout.close()
        _forget(proc)
        err.seek(0)
        stderr_text = err.read().decode("utf-8", errors="replace").strip()

    # Compare every source entry with its destination counterpart.
    src_hash, dst_hash = (local_hashes, remote_hashes) if push else (remote_hashes, local_hashes)
    for path in sorted(src):
        kind, _size, _mtime, link = src[path]
        if kind not in ("f", "d", "l"):
            continue
        result.checked += 1
        other = dst.get(path)
        if other is None:
            result.differences.append(f"missing   {path}")
        elif other[0] != kind:
            result.differences.append(f"type      {path}")
        elif kind == "l" and other[3] != link:
            result.differences.append(f"link      {path}")
        elif kind == "f":
            a, b = src_hash.get(path), dst_hash.get(path)
            if a is None or b is None:
                result.differences.append(f"unhashed  {path}")
            elif a != b:
                result.differences.append(f"differs   {path}")

    log.write(f"Items compared: {result.checked}\n")
    if specials:
        log.write(f"Special files skipped (pipes/sockets/devices are not copied) "
                  f"({len(specials)}):\n" + "\n".join(specials) + "\n")
    if result.differences:
        log.write(f"Missing or different ({len(result.differences)}):\n" + "\n".join(result.differences) + "\n")
    for title, items in (("Unrecognised remote output", unrecognised), ("Local read errors", local_errors)):
        if items:
            log.write(f"{title} ({len(items)}):\n" + "\n".join(items) + "\n")
    if stderr_text:
        log.write("remote messages:\n" + stderr_text + "\n")
    log.write(f"remote hashing exit code: {code}\n")
    log.flush()

    if _STOP.is_set():
        result.verify = "cancelled"
    elif unrecognised:
        result.verify, result.verify_detail = "error", f"{len(unrecognised)} unrecognised output line(s)"
    elif result.differences:
        result.verify = "differences"
    elif code != 0 or local_errors:
        result.verify, result.verify_detail = "error", f"hashing exit {code}" if code else "local read errors"
    else:
        result.verify = "verified"


def tar_transfer_job(label: str, folder: str | None, ssh_target: str, remote_path: str,
                     local_root: Path, log_path: Path, progress, task_id: int,
                     verify: bool, push: bool) -> JobResult:
    """tar-over-SSH equivalent of transfer_folder()."""
    base = remote_path.rstrip("/") or ""
    top_level = folder is None
    remote_dir = (base or "/") if top_level else f"{base}/{folder}"
    local_dir = local_root if top_level else local_root / folder
    result = JobResult(label, CODE_SCRIPT_ERROR, log_path,
                       verify="not requested" if not verify else "skipped")
    try:
        if not _wait_for_start_slot():
            progress.update(task_id, speed="—", status="cancelled")
            result.code = CODE_CANCELLED
            return result
        progress.update(task_id, status="starting", speed="—")
        with log_path.open("w", encoding="utf-8", errors="replace") as log:
            log.write(f"METHOD: tar over SSH ({'push' if push else 'pull'})\n"
                      f"REMOTE: {ssh_target}:{remote_dir}\nLOCAL: {local_dir}\n")
            remote = _remote_manifest(ssh_target, remote_dir, top_level)
            local = _local_manifest(local_dir, top_level)
            src, dst = (local, remote) if push else (remote, local)
            paths = _entries_to_send(src, dst)
            total_bytes = sum(src[p][1] for p in paths if src[p][0] == "f")
            specials = sorted(p for p, e in src.items() if e[0] not in ("f", "d", "l"))
            log.write(f"Source entries: {len(src)}; to send: {len(paths)}\n")
            if specials:
                log.write(f"Special files skipped (pipes/sockets/devices are not copied) "
                          f"({len(specials)}):\n" + "\n".join(specials) + "\n")
            if paths and not _STOP.is_set():
                result.code = _tar_stream(push, ssh_target, remote_dir, local_dir, paths,
                                          total_bytes, log, progress, task_id)
            else:
                if not push:
                    local_dir.mkdir(parents=True, exist_ok=True)
                result.code = CODE_CANCELLED if _STOP.is_set() else 0

            if result.code != 0:
                status = "interrupted" if _STOP.is_set() else f"FAILED ({result.code})"
                progress.update(task_id, speed="—", status=status)
                return result
            if not verify:
                progress.update(task_id, completed=100, speed="—", status="complete")
                return result
            _verify_tar_job(push, ssh_target, remote_dir, local_dir, top_level,
                            log, result, progress, task_id)
        _final_verify_status(result, progress, task_id)
        return result
    except Exception as exc:
        try:
            with log_path.open("a", encoding="utf-8", errors="replace") as log:
                log.write(f"\nSCRIPT ERROR: {exc}\n")
        except OSError:
            pass
        progress.update(task_id, speed="—", status="SCRIPT ERROR")
        if result.code == 0:
            result.verify, result.verify_detail = "error", f"script error: {exc}"
        else:
            result.code = CODE_SCRIPT_ERROR
        return result


def check_tar_fallback(ssh_target: str, verify: bool) -> None:
    """Confirm everything the tar fallback needs, on both machines."""
    global REMOTE_HASH_TOOL
    local_tar = shutil.which("tar")
    if local_tar is None:
        raise RuntimeError("PRECHECK FAILED: neither rsync nor tar is available on this machine.")
    version = subprocess.run(["tar", "--version"], stdout=subprocess.PIPE,
                             stderr=subprocess.DEVNULL, check=False).stdout.decode(errors="replace")
    if "GNU tar" not in version:
        raise RuntimeError("PRECHECK FAILED: the tar fallback needs GNU tar on this machine "
                           f"(found: {version.splitlines()[0] if version else 'unknown'}).")
    probe = run_remote(
        ssh_target,
        "tar --version 2>/dev/null | head -n 1; "
        "find . -maxdepth 0 -printf 'FIND_PRINTF_OK\\n' 2>/dev/null; "
        "command -v sha256sum >/dev/null 2>&1 && echo HASH=sha256sum || "
        "{ command -v md5sum >/dev/null 2>&1 && echo HASH=md5sum; }",
    )
    out = probe.stdout.decode("utf-8", errors="replace")
    if "GNU tar" not in out:
        raise RuntimeError("PRECHECK FAILED: the tar fallback needs GNU tar on the remote "
                           f"machine (got: {out.splitlines()[0] if out.strip() else 'no tar'}).")
    if "FIND_PRINTF_OK" not in out:
        raise RuntimeError("PRECHECK FAILED: the tar fallback needs GNU find (with -printf) "
                           "on the remote machine.")
    match = re.search(r"HASH=(\w+)", out)
    REMOTE_HASH_TOOL = match.group(1) if match else None
    if verify and REMOTE_HASH_TOOL is None:
        raise RuntimeError("PRECHECK FAILED: --verify in tar mode needs sha256sum or md5sum on "
                           "the remote machine. Run without --verify, or install coreutils there.")


def safe_log_name(name: str) -> str:
    """Filesystem-safe log file stem for a job label (max 160 chars)."""
    cleaned = re.sub(r"[^A-Za-z0-9._-]+", "_", name).strip("._")
    return cleaned[:160] or "folder"


def describe_code(code: int) -> str:
    """Results-table markup for a copy exit code (rsync code or CODE_*)."""
    if code == 0:
        return "[green]SUCCESS[/green]"
    if code == CODE_CANCELLED:
        return "[yellow]CANCELLED[/yellow]"
    if code == CODE_SCRIPT_ERROR:
        return f"[red]SCRIPT ERROR ({code})[/red]"
    if code == 24:
        return "[red]FAILED (24: source files vanished during transfer)[/red]"
    return f"[red]FAILED ({code})[/red]"


def _items(n: int) -> str:
    """'1 item' / 'N items' with thousands separators."""
    return f"{n:,} item" + ("" if n == 1 else "s")


def describe_verify(result: JobResult) -> str:
    """Results-table markup for a JobResult verification outcome."""
    if result.verify == "verified":
        extra = f"; {result.skipped_special} special skipped" if result.skipped_special else ""
        return f"[green]OK ({_items(result.checked)}{extra})[/green]"
    if result.verify == "differences":
        return f"[red]{len(result.differences):,} DIFFER[/red]"
    if result.verify == "error":
        return f"[red]NOT CONFIRMED ({esc(result.verify_detail)})[/red]"
    if result.verify == "skipped":
        return "[yellow]skipped (copy failed)[/yellow]"
    if result.verify == "cancelled":
        return "[yellow]cancelled[/yellow]"
    return "[dim]—[/dim]"


def write_verification_report(results: list[JobResult], log_dir: Path, push: bool = False) -> Path:
    """One combined report of every job's verification outcome."""
    report = log_dir / "verification_report.txt"
    lines = ["Checksum verification report", ""]
    for r in results:
        lines.append(f"{r.label}: {r.verify}"
                     + (f" ({r.verify_detail})" if r.verify_detail else "")
                     + f", {r.checked} items compared, {len(r.differences)} missing/different"
                     + f"  [log: {r.log_path.name}]")
        lines.extend(f"    {d}" for d in r.differences)
    where = "on the remote destination" if push else "in the local destination"
    if COPY_METHOD == "tar":
        legend = (f"Labels: 'missing' = missing {where}, 'differs' = content differs "
                  "(hash mismatch), 'type' = different kind of entry, 'link' = different "
                  "symlink target, 'unhashed' = could not be hashed on one side.")
    else:
        legend = (f"Itemize codes: '<f+++++++++' / '>f+++++++++' = missing {where}, "
                  "'<fc...' / '>fc...' = content differs.")
    lines += ["", legend,
              "Items only present at the destination are not reported (nothing is ever deleted)."]
    report.write_text("\n".join(lines) + "\n", encoding="utf-8", errors="replace")
    return report


# ---------------------------------------------------------------------------
# Tab completion
#
# Built in (default): a small bash completion script, printed by
# `ravenx --completion bash` and installed by --install where the standard
# bash-completion package loads it automatically. It completes options and
# their values, local folders, SSH host names, and folders on the server
# after "host:" (key-based login needed for that; it never prompts).
# argcomplete (optional): if installed and registered explicitly with
# `eval "$(register-python-argcomplete ravenx)"`, it is used instead in that
# shell. A system-wide ("global") argcomplete does not take over.
# ---------------------------------------------------------------------------

BASH_COMPLETION = r'''# bash completion for ravenx (built in; generated by `ravenx --completion bash`)
_ravenx_hosts() {
    # Host names from ~/.ssh/config (no wildcards) and ~/.ssh/known_hosts (unhashed).
    local IFS=$' \t\n' f h key   # callers may have changed IFS; `read` needs spaces
    for f in ~/.ssh/config ~/.ssh/config.d/*; do
        [[ -r $f ]] || continue
        while read -r key h; do
            [[ ${key,,} == host ]] || continue
            for h in $h; do [[ $h == *[*?!]* ]] || printf '%s\n' "$h"; done
        done < "$f"
    done
    [[ -r ~/.ssh/known_hosts ]] && while read -r h _; do
        [[ $h == \|* || $h == @* ]] && continue
        h=${h%%,*}; h=${h#[}; h=${h%]*}
        [[ -n $h ]] && printf '%s\n' "$h"
    done < ~/.ssh/known_hosts
}

_ravenx_remote_dirs() {
    # Directories on the server matching the path typed after "host:".
    # Uses ssh in batch mode with a short timeout: needs key-based login,
    # never prompts, and gives up quietly if the server does not answer.
    local host=${1%%:*} path=${1#*:} line
    path=${path//\\/}            # what was typed is shell-escaped (odd\ dir): unescape
    [[ -z $path ]] && path=/
    local glob
    glob=$(printf '%q' "$path")
    while IFS= read -r line; do
        # re-escape for the command line, so names with spaces insert correctly
        [[ $line == */ ]] && printf '%s:%q\n' "$host" "$line"
    done < <(ssh -o BatchMode=yes -o ConnectTimeout=5 "$host" \
             "command ls -1dp -- ${glob}* 2>/dev/null" 2>/dev/null </dev/null)
}

_ravenx() {
    local cur prev before line=${COMP_LINE:0:COMP_POINT}
    # Work from the typed text, splitting on spaces only: bash's own word list
    # splits "host:/path" at the ':' into three pieces.
    cur=${line##*[[:space:]]}
    before=${line%"$cur"}
    before=${before%"${before##*[![:space:]]}"}
    prev=${before##*[[:space:]]}
    local opts="--pull --push --source --dest --max-workers --verify --yes --method --ui
                --install --completion --version --help -s -d -j -V -y -h"
    COMPREPLY=()

    case $prev in
        --method) COMPREPLY=($(compgen -W "auto rsync tar" -- "$cur")); return ;;
        --ui) COMPREPLY=($(compgen -W "auto rich tqdm plain" -- "$cur")); return ;;
        --completion) COMPREPLY=($(compgen -W "bash" -- "$cur")); return ;;
        -j|--max-workers) COMPREPLY=($(compgen -W "1 2 4 8 12 16" -- "$cur")); return ;;
        -s|--source|-d|--dest)
            if [[ " ${COMP_WORDS[*]} " == *" --install "* ]]; then
                # --install -s takes only a server name.
                COMPREPLY=($(compgen -W "$(_ravenx_hosts)" -- "$cur"))
                return
            fi
            if [[ $cur == *:* && $cur != [/.~]* ]]; then
                local IFS=$'\n'
                COMPREPLY=($(_ravenx_remote_dirs "$cur"))
                compopt -o nospace 2>/dev/null
            else
                local IFS=$'\n'
                local hosts=($(compgen -W "$(_ravenx_hosts | sed 's/$/:/')" -- "$cur"))
                COMPREPLY=($(compgen -d -- "$cur"))
                if ((${#COMPREPLY[@]})); then
                    compopt -o filenames 2>/dev/null   # local folders: bash escapes and adds '/'
                fi
                COMPREPLY+=("${hosts[@]}")
                compopt -o nospace 2>/dev/null
            fi
            # bash replaces only the part after the last ':'; trim our replies to match.
            if [[ $cur == *:* ]]; then
                local prefix=${cur%"${cur##*:}"} i
                for i in "${!COMPREPLY[@]}"; do COMPREPLY[i]=${COMPREPLY[i]#"$prefix"}; done
            fi
            return ;;
    esac
    if [[ $cur == -* ]]; then
        COMPREPLY=($(compgen -W "$opts" -- "$cur"))
    fi
}
complete -F _ravenx ravenx ravenx.py
'''


def _completion_user_dir() -> Path:
    """Where bash-completion looks for per-user completions."""
    explicit = os.environ.get("BASH_COMPLETION_USER_DIR")
    if explicit:
        return Path(explicit) / "completions"
    data = os.environ.get("XDG_DATA_HOME") or str(Path.home() / ".local" / "share")
    return Path(data) / "bash-completion" / "completions"


def install_completion_local(dry_run: bool = False) -> Tuple[Path, str]:
    """Install the bash completion file for this user (idempotent).
    Returns (file, status): installed | updated | unchanged | failed: <reason>."""
    target = _completion_user_dir() / PROG
    try:
        if target.is_file() and target.read_text(errors="replace") == BASH_COMPLETION:
            return target, "unchanged"
        status = "updated" if target.exists() else "installed"
        if dry_run:
            return target, status
        target.parent.mkdir(parents=True, exist_ok=True)
        temp = target.parent / f".{PROG}.completion.{os.getpid()}"
        temp.write_text(BASH_COMPLETION, encoding="utf-8")
        os.replace(temp, target)
        return target, status
    except OSError as exc:
        return target, f"failed: {exc}"


def _bash_completion_package(root: str = "") -> bool:
    """True if the bash-completion package (which auto-loads user completions) exists."""
    return os.path.isfile(root + "/usr/share/bash-completion/bash_completion")


# ---------------------------------------------------------------------------
# ~/.bashrc setup and change reporting for --install
#
# When something is not active by itself (install folder not on PATH, or the
# bash-completion package missing), --install adds ONE marked block to
# ~/.bashrc, after making a timestamped backup. Re-running updates the block in
# place and never duplicates it; lines it added earlier are kept. The same
# code (RC_UPDATER_SRC) runs locally and, sent over ssh, on a server.
# ---------------------------------------------------------------------------

RC_UPDATER_SRC = r'''
def update_bashrc(home, wanted, dry_run=False):
    import os, shutil, time
    begin, end = "# >>> ravenx >>>", "# <<< ravenx <<<"
    note = "# Added by `ravenx --install`. To undo, delete this whole block."
    path = os.path.join(home, ".bashrc")
    real = os.path.realpath(path)  # edit the real file if ~/.bashrc is a symlink
    existed = os.path.exists(real)
    text = ""
    if existed:
        with open(real, encoding="utf-8", errors="surrogateescape") as f:
            text = f.read()
    lines = text.splitlines()
    b = e = None
    if begin in lines:
        b = lines.index(begin)
        if end in lines[b:]:
            e = lines.index(end, b)
        else:
            b = None
    existing = [l for l in lines[b + 1:e] if l.strip() and not l.startswith("#")] if b is not None else []
    merged = existing + [w for w in wanted if w not in existing]
    result = {"path": path, "real": real, "backup": "", "lines": merged, "action": "not needed"}
    if not merged:
        return result
    block = [begin, note] + merged + [end]
    if b is not None:
        new_lines, action = lines[:b] + block + lines[e + 1:], "updated"
    else:
        new_lines, action = lines + ([""] if lines and lines[-1].strip() else []) + block, "added"
    new_text = "\n".join(new_lines) + "\n"
    if new_text == text:
        result["action"] = "unchanged"
        return result
    if dry_run:
        result["action"] = action if existed else "created"
        return result
    if existed:
        base = real + ".ravenx-backup-" + time.strftime("%Y%m%d-%H%M%S")
        backup, n = base, 1
        while os.path.exists(backup):  # never overwrite an earlier backup
            backup, n = "%s.%d" % (base, n), n + 1
        shutil.copy2(real, backup)
        result["backup"] = backup
    mode = (os.stat(real).st_mode & 0o7777) if existed else 0o644
    tmp = real + ".ravenx-tmp-%d" % os.getpid()
    try:
        with open(tmp, "w", encoding="utf-8", errors="surrogateescape") as f:
            f.write(new_text)
        os.chmod(tmp, mode)
        os.replace(tmp, real)
    except BaseException:
        try:
            os.unlink(tmp)
        except OSError:
            pass
        raise
    result["action"] = action if existed else "created"
    return result
'''

_rc_namespace: dict = {}
exec(RC_UPDATER_SRC, _rc_namespace)
update_bashrc = _rc_namespace["update_bashrc"]


def _sh_dq_path(path: str, home: str) -> str:
    """A path for use inside "double quotes" in bash, written with $HOME when
    it is under the home folder (so the line stays readable and portable)."""
    def esc(s: str) -> str:
        """Escape \\ " $ ` for use inside a double-quoted bash string."""
        return s.replace("\\", "\\\\").replace('"', '\\"').replace("$", "\\$").replace("`", "\\`")
    if path == home or path.startswith(home.rstrip("/") + "/"):
        return "$HOME" + esc(path[len(home.rstrip("/")):])
    return esc(path)


def rc_path_line(bin_dir: str, home: str) -> str:
    """~/.bashrc line that prepends bin_dir to PATH unless it is already there."""
    d = _sh_dq_path(bin_dir, home)
    return f'case ":$PATH:" in *":{d}:"*) ;; *) export PATH="{d}:$PATH" ;; esac'


def rc_completion_line(comp_file: str, home: str) -> str:
    """~/.bashrc line that sources the completion file in interactive shells."""
    f = _sh_dq_path(comp_file, home)
    return f'[[ $- == *i* && -r "{f}" ]] && . "{f}"'


def describe_rc_change(rc: dict) -> Tuple[str, str]:
    """(action text, detail) for the changes summary."""
    if rc["action"] == "not needed":
        return "not changed", "nothing needed (PATH and Tab completion already work)"
    if rc["action"] == "unchanged":
        return "not changed", "the ravenx block is already up to date"
    detail = "added a block marked '# >>> ravenx >>>' ... '# <<< ravenx <<<'"
    if rc["backup"]:
        detail += f"; backup: {rc['backup']}"
    return {"added": "modified", "updated": "modified", "created": "created"}[rc["action"]], detail


def report_changes(changes: list, where: str, undo: list, log_path: Path,
                   remote_target: str = "") -> str:
    """Print the 'Changes made' summary and write it to the install log.
    Returns the log text (so it can also be stored on a server)."""
    table = Table(title=f"Changes made on {esc(where)}")
    table.add_column("Item")
    table.add_column("Action")
    table.add_column("Location / detail")
    for item, action, detail in changes:
        colour = "green" if action in ("installed", "created", "modified", "replaced", "updated") else "dim"
        table.add_row(esc(item), f"[{colour}]{esc(action)}[/{colour}]", esc(detail))
    console.print(table)

    lines = [
        f"ravenx {VERSION} install log",
        f"Date      : {datetime.now().strftime('%Y-%m-%d %H:%M:%S')}",
        f"Machine   : {where}" + (f" (installed from {os.uname().nodename})" if remote_target else ""),
        f"Installer : {Path(__file__).resolve()}",
        "",
        "Changes:",
    ]
    lines += [f"  - {item}: {action}. {detail}" for item, action, detail in changes]
    lines += ["", "To undo:"] + [f"  - {u}" for u in undo] + [""]
    text = "\n".join(lines)
    try:
        log_path.parent.mkdir(parents=True, exist_ok=True)
        log_path.write_text(text, encoding="utf-8", errors="replace")
        console.print(f"Install log: {esc(log_path)}")
    except OSError as exc:
        console.print(f"[yellow]Could not write the install log {esc(log_path)}: {esc(exc)}[/yellow]")
    return text


def _install_log_path(suffix: str = "") -> Path:
    """Timestamped install-log path under ~/ravenx_logs."""
    stamp = datetime.now().strftime("%Y%m%d-%H%M%S")
    return Path.home() / "ravenx_logs" / f"install_{stamp}{suffix}.log"


# ---------------------------------------------------------------------------
# Install: local (--install) and remote (--install -s HOST)
#
# Both follow plan -> confirm -> apply -> report (summary + install log).
# ---------------------------------------------------------------------------

def _installed_version(path: Path) -> str:
    """VERSION string read from an installed ravenx file, or 'unknown'."""
    try:
        match = re.search(r'^VERSION = "([^"]+)"', path.read_text(errors="replace"), re.M)
    except OSError:
        return "unknown"
    return match.group(1) if match else "unknown"


def install_self(assume_yes: bool) -> int:
    """Copy this script into a bin folder as an executable `ravenx`.

    Order: the active conda environment's bin/, then ~/.local/bin, then ~/bin.
    Of the two per-user folders, one already on PATH is preferred. Nothing
    outside your home or conda environment is touched; no sudo is used.
    """
    source = Path(__file__).resolve()
    path_dirs = {os.path.realpath(p) for p in os.environ.get("PATH", "").split(os.pathsep) if p}
    on_path = lambda d: os.path.realpath(d) in path_dirs

    target_dir = None
    conda = os.environ.get("CONDA_PREFIX")
    if conda:
        conda_bin = Path(conda) / "bin"
        if conda_bin.is_dir() and os.access(conda_bin, os.W_OK):
            target_dir, where = conda_bin, f"active conda environment ({conda})"
        else:
            console.print(f"[yellow]Conda environment found ({esc(conda)}) but its bin/ "
                          "is not writable; using a per-user folder instead.[/yellow]")
    if target_dir is None:
        local_bin, home_bin = Path.home() / ".local" / "bin", Path.home() / "bin"
        if not on_path(local_bin) and on_path(home_bin):
            target_dir, where = home_bin, "~/bin"
        else:
            target_dir, where = local_bin, "~/.local/bin"

    target = target_dir / PROG
    home = str(Path.home())
    console.rule(f"[bold cyan]Install {PROG} {VERSION}[/bold cyan]")
    console.print(f"Source : {esc(source)}")
    console.print(f"Target : {esc(target)}  [dim]({esc(where)})[/dim]")

    # ---- plan (nothing is changed yet)
    is_conda = where.startswith("active conda")
    same_file = target.exists() and target.resolve() == source
    identical = same_file or (target.exists() and target.read_bytes() == source.read_bytes())
    old_version = _installed_version(target) if target.exists() and not identical else ""
    comp_file, comp_plan = install_completion_local(dry_run=True)
    wanted = []
    if not is_conda and not on_path(target_dir):
        wanted.append(rc_path_line(str(target_dir), home))
    if not _bash_completion_package():
        wanted.append(rc_completion_line(str(comp_file), home))
    rc_plan = update_bashrc(home, wanted, dry_run=True)

    plan = []
    if not identical:
        plan.append(f"{'replace' if target.exists() else 'install'} the ravenx command: {target}"
                    + (f" (currently version {old_version})" if old_version else ""))
    if comp_plan in ("installed", "updated"):
        plan.append(f"{'update' if comp_plan == 'updated' else 'install'} Tab completion: {comp_file}")
    if rc_plan["action"] in ("added", "updated", "created"):
        plan.append(f"{'create' if rc_plan['action'] == 'created' else 'edit'} {rc_plan['path']}: "
                    "a marked ravenx block (" + ", ".join(
                        x for x, needed in (("PATH", any("export PATH" in l for l in rc_plan["lines"])),
                                            ("Tab completion", any(". \"" in l for l in rc_plan["lines"])))
                        if needed) + "), after a backup")
    if plan:
        console.print("[bold]Planned changes:[/bold]")
        for item in plan:
            console.print(f"  - {esc(item)}")
        if not assume_yes:
            if not sys.stdin.isatty():
                console.print("[red]Not interactive: rerun with --install --yes to confirm.[/red]")
                return 1
            try:
                answer = console.input(f"[bold yellow]Apply these changes? {esc('[y/N]')}: [/bold yellow]").strip().lower()
            except EOFError:
                answer = ""
            if answer not in {"y", "yes"}:
                console.print("[yellow]Cancelled; nothing was changed.[/yellow]")
                return 0

    # ---- apply
    changes, undo = [], []
    if identical:
        changes.append(("ravenx command", "not changed", f"{target} (already version {VERSION})"))
    else:
        temp = target_dir / f".{PROG}.install.{os.getpid()}"
        try:
            target_dir.mkdir(parents=True, exist_ok=True)
            shutil.copyfile(source, temp)
            os.chmod(temp, 0o755)
            os.replace(temp, target)  # atomic: never leaves a half-written ravenx
        except OSError as exc:
            try:
                temp.unlink()
            except OSError:
                pass
            console.print(f"[red]Install failed: {esc(exc)}. Nothing else was changed.[/red]")
            return 1
        check = subprocess.run([str(target), "--version"], stdout=subprocess.PIPE,
                               stderr=subprocess.STDOUT, text=True, check=False)
        if check.returncode != 0 or VERSION not in check.stdout:
            console.print(f"[red]Installed, but `{esc(target)} --version` did not run correctly:[/red]")
            console.print(esc(check.stdout.strip() or f"exit {check.returncode}"))
            return 1
        changes.append(("ravenx command", "replaced" if old_version else "installed",
                        f"{target}" + (f" (was version {old_version}); verified it runs" if old_version
                                       else "; verified it runs")))
        undo.append(f"rm '{target}'")

    comp_file, comp_status = install_completion_local()
    if comp_status.startswith("failed"):
        changes.append(("Tab completion file", "failed", f"{comp_file}: {comp_status[8:]}"))
    else:
        changes.append(("Tab completion file", "not changed" if comp_status == "unchanged" else comp_status,
                        str(comp_file)))
        if comp_status != "unchanged":
            undo.append(f"rm '{comp_file}'")

    try:
        rc = update_bashrc(home, wanted)
        action, detail = describe_rc_change(rc)
        changes.append(("~/.bashrc", action, f"{rc['real']}: {detail}" if action != "not changed" else detail))
        if action != "not changed":
            undo.append("delete the block between '# >>> ravenx >>>' and '# <<< ravenx <<<' in "
                        f"{rc['real']}" + (f" (or restore {rc['backup']})" if rc["backup"] else ""))
    except OSError as exc:
        changes.append(("~/.bashrc", "failed", str(exc)))

    console.print()
    report_changes(changes, f"this machine ({os.uname().nodename})", undo or ["nothing to undo"],
                   _install_log_path())
    found = shutil.which(PROG)
    if found and on_path(target_dir) and Path(found).resolve() != target.resolve():
        console.print(f"[yellow]Note: `{PROG}` currently resolves to {esc(found)}, which comes "
                      "earlier on your PATH than this copy.[/yellow]")
    if is_conda:
        console.print("[dim]The command is available while this conda environment is active.[/dim]")
    if undo or not shutil.which(PROG):
        console.print(f"[bold]Open a new terminal (or run: exec bash) to use {PROG} and its Tab completion.[/bold]")
    else:
        console.print("[green]Everything was already set up; nothing needed changing.[/green]")
    return 0


_LOGIN_SHELL_HANGS = False  # set once the server's interactive shell startup timed out


def _remote_login_env(ssh_target: str) -> tuple[str, str, str]:
    """PATH, CONDA_PREFIX and HOME as the user's normal login shell sets them
    on the server (conda and ~/.local/bin are often only added there)."""
    inner = 'printf "__RX_PATH=%s\\n__RX_CONDA=%s\\n__RX_HOME=%s\\n" "$PATH" "${CONDA_PREFIX:-}" "$HOME"'
    # The interactive login shell runs the user's startup files; limit its time
    # so a .bashrc that waits for something (e.g. starts tmux) cannot hang us.
    global _LOGIN_SHELL_HANGS
    if _LOGIN_SHELL_HANGS:
        result = subprocess.CompletedProcess([], 124, b"", b"")
    else:
        result = run_remote(ssh_target, f"bash -lic {shlex.quote(inner)} 2>/dev/null </dev/null",
                            timeout=60)
        if result.returncode == 124:
            _LOGIN_SHELL_HANGS = True
            console.print("[yellow]The server's login shell setup (~/.bashrc etc.) did not finish "
                          "within 60 s; using the basic SSH environment instead. A conda "
                          "environment activated there may not be detected.[/yellow]")
    fallback = run_remote(ssh_target, "printf '__RX_FALLBACK_PATH=%s\\n__RX_FALLBACK_HOME=%s\\n' "
                                      "\"$PATH\" \"$HOME\"", timeout=60)
    values = dict(re.findall(r"^__RX_(\w+)=(.*)$",
                             (result.stdout + fallback.stdout).decode("utf-8", errors="replace"), re.M))
    path = values.get("PATH") or values.get("FALLBACK_PATH", "")
    home = values.get("HOME") or values.get("FALLBACK_HOME", "")
    if not home:
        raise RuntimeError("Could not read the remote home directory.")
    return path, values.get("CONDA", ""), home


def install_completion_remote(target: str) -> Tuple[str, str]:
    """Install the bash completion file on the server. Returns (file, status)."""
    command = (
        'd="${BASH_COMPLETION_USER_DIR:-${XDG_DATA_HOME:-$HOME/.local/share}/bash-completion}/completions"; '
        f'old=missing; [ -f "$d/{PROG}" ] && old=present; '
        f'mkdir -p -- "$d" && t="$d/.{PROG}.completion.$$" && '
        f'{{ {{ cat > "$t" && mv -f -- "$t" "$d/{PROG}"; }} || {{ rm -f -- "$t"; exit 1; }}; }} && '
        f'printf "__RX_COMP=%s\\n__RX_OLD=%s\\n" "$d/{PROG}" "$old"'
    )
    result = subprocess.run(["ssh", *SSH_OPTS, target, command], input=BASH_COMPLETION.encode(),
                            stdout=subprocess.PIPE, stderr=subprocess.PIPE, check=False)
    values = dict(re.findall(r"^__RX_(\w+)=(.*)$", result.stdout.decode("utf-8", errors="replace"), re.M))
    if result.returncode != 0 or "COMP" not in values:
        return values.get("COMP", "(completion folder)"), "failed: " + (
            result.stderr.decode("utf-8", errors="replace").strip() or f"exit {result.returncode}")
    return values["COMP"], "updated" if values.get("OLD") == "present" else "installed"


def _remote_update_bashrc(target: str, login_path: str, wanted: list, dry_run: bool) -> dict:
    """Run the same ~/.bashrc updater on the server (with its python3)."""
    script = (RC_UPDATER_SRC + "\nimport json, os\nprint('__RX_RC=' + json.dumps(update_bashrc("
              f"os.path.expanduser('~'), {wanted!r}, {dry_run!r})))\n")
    result = subprocess.run(
        ["ssh", *SSH_OPTS, target, f"PATH={shlex.quote(login_path)}; export PATH; python3 -"],
        input=script.encode("utf-8"), stdout=subprocess.PIPE, stderr=subprocess.PIPE, check=False)
    match = re.search(r"^__RX_RC=(.*)$", result.stdout.decode("utf-8", errors="replace"), re.M)
    if result.returncode != 0 or not match:
        raise OSError(result.stderr.decode("utf-8", errors="replace").strip() or f"exit {result.returncode}")
    return json.loads(match.group(1))


def install_remote(spec: str, assume_yes: bool) -> int:
    """Install (or confirm) ravenx on a remote machine, as `ravenx` in its
    conda bin/, ~/.local/bin or ~/bin, after checking what it needs there."""
    target = spec.strip().rstrip(":")
    bracketed = re.fullmatch(r"((?:[^@\s\[\]]+@)?)\[([0-9A-Fa-f:.%]+)\]", target)
    if bracketed:
        target = bracketed.group(1) + bracketed.group(2)
    elif ":" in target:
        raise ValueError("With --install, give only the server: -s user@host or -s alias "
                         "(no :/path). ravenx is installed in the server's bin folder.")
    if not target or target.startswith("-") or any(c.isspace() for c in target):
        raise ValueError("Invalid server for --install -s.")

    console.rule(f"[bold cyan]Install {PROG} {VERSION} on {esc(target)}[/bold cyan]")
    setup_connection(target)
    login_path, conda, home = _remote_login_env(target)

    # Candidate folders, in order; conda bin only if it is writable.
    cands = ([f"{conda}/bin"] if conda else []) + [f"{home}/.local/bin", f"{home}/bin"]
    q = shlex.quote
    probe_script = "\n".join([
        f"PATH={q(login_path)}; export PATH",
        "for t in python3 rsync tar ssh sha256sum md5sum; do "
        "printf '__RX_T_%s=%s\\n' \"$t\" \"$(command -v $t 2>/dev/null)\"; done",
        "python3 -c 'import sys;print(\"__RX_PY=%d.%d.%d\" % sys.version_info[:3])' 2>/dev/null",
        "tar --version 2>/dev/null | head -n 1 | sed 's/^/__RX_TARV=/'",
        "find . -maxdepth 0 -printf '__RX_FINDPRINTF=yes\\n' 2>/dev/null",
        f"[ -n {q(conda)} ] && [ -d {q(conda + '/bin')} ] && [ -w {q(conda + '/bin')} ] && echo __RX_CONDA_WRITABLE=yes",
        "command -v ravenx 2>/dev/null | sed 's/^/__RX_WHICH=/'",
        'd="${BASH_COMPLETION_USER_DIR:-${XDG_DATA_HOME:-$HOME/.local/share}/bash-completion}/completions"; '
        'printf "__RX_COMPFILE=%s\\n" "$d/ravenx"; [ -f "$d/ravenx" ] && '
        'python3 -c \'import hashlib,sys;print("__RX_COMPHASH="+hashlib.sha256(open(sys.argv[1],"rb").read()).hexdigest())\' "$d/ravenx" 2>/dev/null',
        "[ -r /usr/share/bash-completion/bash_completion ] && echo __RX_BC=yes",
        "for d in " + " ".join(q(c) for c in cands) + "; do "
        "if [ -f \"$d/ravenx\" ]; then printf '__RX_EXIST=%s\\n' \"$d/ravenx\"; "
        "python3 -c 'import hashlib,sys;print(\"__RX_EXISTHASH=\"+hashlib.sha256(open(sys.argv[1],\"rb\").read()).hexdigest())' \"$d/ravenx\" 2>/dev/null; "
        "sed -n 's/^VERSION = \"\\(.*\\)\"/__RX_EXISTV=\\1/p' \"$d/ravenx\" | head -n 1; fi; done",
    ])
    probe = run_remote(target, probe_script)
    out = probe.stdout.decode("utf-8", errors="replace")
    info = dict(re.findall(r"^__RX_(\w+)=(.*)$", out, re.M))
    exists = re.findall(r"^__RX_EXIST=(.*)$", out, re.M)
    hashes = re.findall(r"^__RX_EXISTHASH=(.*)$", out, re.M)
    versions = re.findall(r"^__RX_EXISTV=(.*)$", out, re.M)

    tool = lambda t: info.get(f"T_{t}", "")
    py = info.get("PY", "")
    py_ok = bool(py) and tuple(int(x) for x in py.split(".")[:2]) >= MIN_PYTHON
    gnu_tar = "GNU tar" in info.get("TARV", "")
    find_ok = info.get("FINDPRINTF") == "yes"
    hash_tool = "sha256sum" if tool("sha256sum") else ("md5sum" if tool("md5sum") else "")

    table = Table(title=f"Requirements on {esc(target)}")
    table.add_column("Item")
    table.add_column("Status")
    yes, no = "[green]OK[/green]", "[red]missing[/red]"
    table.add_row(f"python3 (>= {MIN_PYTHON[0]}.{MIN_PYTHON[1]}, needed)",
                  f"[green]{esc(py)}[/green]" if py_ok else (f"[red]{esc(py)} (too old)[/red]" if py else no))
    table.add_row("ssh client (to run ravenx there)", yes if tool("ssh") else no)
    table.add_row("rsync (main copy method)", yes if tool("rsync") else "[yellow]missing (tar fallback)[/yellow]")
    table.add_row("GNU tar + GNU find (tar fallback)", yes if gnu_tar and find_ok else "[yellow]not available[/yellow]")
    table.add_row("checksum tool (--verify, tar mode)", esc(hash_tool) if hash_tool else "[yellow]none[/yellow]")
    console.print(table)

    if not py_ok:
        console.print(f"[red]{PROG} cannot run on {esc(target)}: it needs python3 >= "
                      f"{MIN_PYTHON[0]}.{MIN_PYTHON[1]} on the login PATH. Nothing was installed.[/red]")
        return 1
    if not tool("ssh"):
        console.print("[yellow]Note: without an ssh client there, ravenx can be installed but "
                      "cannot transfer anything when run on that server.[/yellow]")

    if conda and info.get("CONDA_WRITABLE") == "yes":
        target_dir, where = f"{conda}/bin", f"conda environment ({conda})"
    else:
        path_dirs = login_path.split(":")
        local_bin, home_bin = f"{home}/.local/bin", f"{home}/bin"
        if local_bin not in path_dirs and home_bin in path_dirs:
            target_dir, where = home_bin, "~/bin"
        else:
            target_dir, where = local_bin, "~/.local/bin"
    dest = f"{target_dir}/{PROG}"
    console.print(f"Install location on server: {esc(dest)}  [dim]({esc(where)})[/dim]")

    # ---- plan (nothing is changed yet)
    my_hash = hashlib.sha256(Path(__file__).read_bytes()).hexdigest()
    identical, old_version = False, ""
    if dest in exists:
        i = exists.index(dest)
        identical = i < len(hashes) and hashes[i] == my_hash
        if not identical:
            old_version = versions[i] if i < len(versions) else "unknown"
    others = [e for e in exists if e != dest]
    if others:
        console.print(f"[dim]Other copies found on the server (left untouched): {esc(', '.join(others))}[/dim]")
    comp_file = info.get("COMPFILE", f"{home}/.local/share/bash-completion/completions/{PROG}")
    comp_same = info.get("COMPHASH") == hashlib.sha256(BASH_COMPLETION.encode()).hexdigest()
    has_bc = info.get("BC") == "yes"
    is_conda = where.startswith("conda")

    def wanted_lines(path_needed: bool) -> list:
        """~/.bashrc lines needed on the server (PATH line only if path_needed)."""
        lines = [rc_path_line(target_dir, home)] if path_needed else []
        if not has_bc:
            lines.append(rc_completion_line(comp_file, home))
        return lines

    # PATH is re-checked after installing (some systems add ~/.local/bin by
    # themselves once it exists); for the plan, assume it may be needed.
    path_maybe = not is_conda and target_dir not in login_path.split(":")
    rc_plan = _remote_update_bashrc(target, login_path, wanted_lines(path_maybe), dry_run=True)

    plan = []
    if not identical:
        plan.append(f"{'replace' if old_version else 'install'} the ravenx command: {dest}"
                    + (f" (currently version {old_version})" if old_version else ""))
    if not comp_same:
        plan.append(f"install Tab completion: {comp_file}")
    if rc_plan["action"] in ("added", "updated", "created"):
        plan.append(f"edit {rc_plan['path']} on the server if still needed after install: a marked "
                    "ravenx block (PATH and/or Tab completion), after a backup")
    if plan:
        console.print("[bold]Planned changes on the server:[/bold]")
        for item in plan:
            console.print(f"  - {esc(item)}")
        if not assume_yes:
            if not sys.stdin.isatty():
                console.print("[red]Not interactive: rerun with --install -s ... --yes to confirm.[/red]")
                return 1
            try:
                answer = console.input(f"[bold yellow]Apply these changes on {esc(target)}? "
                                       f"{esc('[y/N]')}: [/bold yellow]").strip().lower()
            except EOFError:
                answer = ""
            if answer not in {"y", "yes"}:
                console.print("[yellow]Cancelled; nothing was changed.[/yellow]")
                return 0

    # ---- apply
    changes, undo = [], []
    if identical:
        changes.append(("ravenx command", "not changed", f"{dest} (already version {VERSION})"))
    else:
        # Upload through ssh stdin to a temporary name, then rename atomically.
        upload = subprocess.run(
            ["ssh", *SSH_OPTS, target,
             f"mkdir -p -- {q(target_dir)} && t={q(target_dir)}/.{PROG}.install.$$ && "
             f"{{ {{ cat > \"$t\" && chmod 755 \"$t\" && mv -f -- \"$t\" {q(dest)}; }} "
             f"|| {{ rm -f -- \"$t\"; exit 1; }}; }}"],
            input=Path(__file__).read_bytes(), stdout=subprocess.PIPE, stderr=subprocess.PIPE, check=False,
        )
        if upload.returncode != 0:
            console.print(f"[red]Upload failed: {esc(upload.stderr.decode(errors='replace').strip())}. "
                          "Nothing else was changed.[/red]")
            return 1

    # Re-read PATH from a fresh login: some systems (e.g. Ubuntu's ~/.profile)
    # add ~/.local/bin only when it exists, which it may not have before now.
    login_path, _conda, _home = _remote_login_env(target)
    check = run_remote(target, f"PATH={q(login_path)}; export PATH; {q(dest)} --version; "
                               "printf '__RX_WHICH=%s\\n' \"$(command -v ravenx 2>/dev/null)\"")
    text = check.stdout.decode("utf-8", errors="replace")
    if f"{PROG} {VERSION}" not in text:
        console.print(f"[red]`{esc(dest)} --version` did not run correctly on the server:[/red]")
        console.print(esc((text + check.stderr.decode(errors="replace")).strip()))
        return 1
    if not identical:
        changes.append(("ravenx command", "replaced" if old_version else "installed",
                        f"{dest}" + (f" (was version {old_version})" if old_version else "")
                        + "; verified it runs"))
        undo.append(f"on {target}: rm '{dest}'")
    which = dict(re.findall(r"^__RX_(\w+)=(.*)$", text, re.M)).get("WHICH", "")

    if comp_same:
        changes.append(("Tab completion file", "not changed", comp_file))
    else:
        comp_file, comp_status = install_completion_remote(target)
        changes.append(("Tab completion file", comp_status if not comp_status.startswith("failed")
                        else "failed", comp_file if not comp_status.startswith("failed")
                        else f"{comp_file}: {comp_status[8:]}"))
        if not comp_status.startswith("failed"):
            undo.append(f"on {target}: rm '{comp_file}'")

    try:
        rc = _remote_update_bashrc(target, login_path, wanted_lines(not is_conda and not which), dry_run=False)
        action, detail = describe_rc_change(rc)
        changes.append(("~/.bashrc", action, f"{rc['real']}: {detail}" if action != "not changed" else detail))
        if action != "not changed":
            undo.append(f"on {target}: delete the block between '# >>> ravenx >>>' and "
                        f"'# <<< ravenx <<<' in {rc['real']}"
                        + (f" (or restore {rc['backup']})" if rc["backup"] else ""))
    except OSError as exc:
        changes.append(("~/.bashrc", "failed", str(exc)))

    console.print()
    safe = re.sub(r"[^A-Za-z0-9._-]+", "_", target)
    log_text = report_changes(changes, f"{target} (server)", undo or ["nothing to undo"],
                              _install_log_path(f"_{safe}"), remote_target=target)
    stamp = datetime.now().strftime("%Y%m%d-%H%M%S")
    saved = subprocess.run(
        ["ssh", *SSH_OPTS, target,
         f'mkdir -p "$HOME/ravenx_logs" && f="$HOME/ravenx_logs/install_{stamp}.log" && '
         'cat > "$f" && printf "%s\\n" "$f"'],
        input=log_text.encode("utf-8"), stdout=subprocess.PIPE, stderr=subprocess.PIPE, check=False)
    if saved.returncode == 0:
        console.print(f"Install log on the server: {esc(saved.stdout.decode(errors='replace').strip())}")
    if which and which != dest:
        console.print(f"[yellow]Note: on the server, `{PROG}` resolves to {esc(which)}, which comes "
                      "earlier on its PATH than this copy.[/yellow]")
    console.print(f"[bold]New logins on {esc(target)} can use {PROG} and its Tab completion.[/bold]")
    return 0


# ---------------------------------------------------------------------------
# Command line
# ---------------------------------------------------------------------------

LOGO = r"""
   __            __
   \ `-._    _.-' /          ____                        _  __
    `-._ \__/ _.-'          / __ \____ __   _____  ____ | |/ /
        ( o >===[\_/]      / /_/ / __ `/ | / / _ \/ __ \|   /
        /  /              / _, _/ /_/ /| |/ /  __/ / / /   |
       /_./              /_/ |_|\__,_/ |___/\___/_/ /_/_/|_|
"""
TAGLINE = "fast, secure, verified folder transfers over SSH"


def print_banner() -> None:
    """Print the logo and tagline (start of a transfer or install)."""
    # highlight=False: Rich's auto-highlighter would recolour '/', '(' and
    # numbers inside the logo; the plain console has no highlighter.
    extra = {"highlight": False} if UI_BACKEND == "rich" else {}
    console.print(f"[cyan]{esc(LOGO.strip(chr(10)))}[/cyan]", **extra)
    console.print(f"[dim]        {TAGLINE}  (v{VERSION})[/dim]", **extra)
    if _UI_NOTE:
        console.print(_UI_NOTE)


class _HelpFormatter(argparse.RawDescriptionHelpFormatter):
    """Compact rsync/rclone-style help: '-s, --source SOURCE', long-only
    options aligned under the long names, one line per option."""

    def __init__(self, prog: str) -> None:
        width = min(100, shutil.get_terminal_size((80, 24)).columns)
        super().__init__(prog, max_help_position=28, width=width)

    def _format_action_invocation(self, action: argparse.Action) -> str:
        opts = ", ".join(action.option_strings)
        if action.option_strings and action.option_strings[0].startswith("--"):
            opts = "    " + opts  # no short option: align with "-x, --long"
        if action.nargs == 0:
            return opts
        return f"{opts} {self._format_args(action, self._get_default_metavar_for_optional(action))}"


def _worker_count_arg(text: str) -> int:
    """argparse type: integer in 1..16."""
    try:
        value = int(text)
    except ValueError:
        raise argparse.ArgumentTypeError(f"invalid integer: {text!r}")
    if not 1 <= value <= 16:
        raise argparse.ArgumentTypeError("must be between 1 and 16")
    return value


def build_parser() -> argparse.ArgumentParser:
    """The command-line interface. Details live in README.md, not in --help."""
    parser = argparse.ArgumentParser(
        prog=PROG,
        usage=(f"{PROG} --pull|--push -s SRC -d DEST [options]\n"
               f"       {PROG} --install [-s HOST]\n"
               f"       {PROG} --completion bash"),
        description=f"{LOGO}\nRavenX {VERSION}: {TAGLINE}.",
        epilog=(
            "Examples:\n"
            f"  {PROG} --pull -s user@server:/data/project -d ~/project -V\n"
            f"  {PROG} --push -s ~/results -d user@server:/data/results -V\n"
            f"  {PROG} --install                  install on this machine\n"
            f"  {PROG} --install -s user@server   install on a server\n"
            "\n"
            "HOST is user@host or an ~/.ssh/config alias; remote paths are absolute.\n"
            "Rerun the same command to resume. Nothing is ever deleted.\n"
            "Full documentation: README.md\n"
            "License: PolyForm Noncommercial 1.0.0; commercial use: sidpalmal@gmail.com"
        ),
        formatter_class=_HelpFormatter,
        add_help=False,
    )
    direction = parser.add_argument_group("Direction (choose one)").add_mutually_exclusive_group()
    direction.add_argument("--pull", dest="mode", action="store_const", const="pull",
                           help="copy from the server to this machine")
    direction.add_argument("--push", dest="mode", action="store_const", const="push",
                           help="copy from this machine to the server")

    paths = parser.add_argument_group("Locations")
    paths.add_argument("-s", "--source", metavar="SRC",
                       help="pull: HOST:/path  |  push: local folder")
    paths.add_argument("-d", "--dest", metavar="DEST",
                       help="pull: local folder  |  push: HOST:/path")

    transfer = parser.add_argument_group("Transfer")
    transfer.add_argument("-j", "--max-workers", type=_worker_count_arg, default=16, metavar="N",
                          help="parallel transfers, 1-16 (default 16)")
    transfer.add_argument("-V", "--verify", action="store_true",
                          help="checksum-verify each folder after copying")
    transfer.add_argument("-y", "--yes", action="store_true",
                          help="do not ask for confirmation")
    transfer.add_argument("--method", choices=("auto", "rsync", "tar"), default="auto",
                          metavar="M", help="auto|rsync|tar (default auto)")

    display = parser.add_argument_group("Display")
    display.add_argument("--ui", choices=("auto", "rich", "tqdm", "plain"), default="auto",
                         metavar="UI", help="auto|rich|tqdm|plain (default auto)")

    setup = parser.add_argument_group("Setup")
    setup.add_argument("--install", action="store_true",
                       help="install ravenx here, or on HOST with -s HOST")
    setup.add_argument("--completion", choices=("bash",), metavar="bash",
                       help="print the bash Tab-completion script")

    info = parser.add_argument_group("Info")
    info.add_argument("-h", "--help", action="help", help="show this help and exit")
    info.add_argument("--version", action="version", version=f"{PROG} {VERSION}",
                      help="show the version and exit")
    return parser


def main() -> int:
    """Parse arguments, then run --completion, --install or a transfer. Returns the exit code."""
    parser = build_parser()
    if "_ARGCOMPLETE" in os.environ:
        # Only during a Tab press, when the user registered argcomplete for
        # ravenx explicitly. (No PYTHON_ARGCOMPLETE_OK marker on purpose: a
        # system-wide argcomplete must not replace the built-in completion.)
        try:
            import argcomplete
            argcomplete.autocomplete(parser)  # prints the completions and exits
        except Exception:
            pass
        sys.exit(1)  # completion mode never runs a transfer, even if argcomplete failed
    args = parser.parse_args()

    if args.completion:
        if args.install or args.mode or args.source or args.dest:
            parser.error("--completion is used on its own.")
        sys.stdout.write(BASH_COMPLETION)
        return 0

    if args.install:
        if args.mode or args.dest:
            parser.error("--install takes no --pull/--push/--dest: use --install alone "
                         "(this machine) or --install -s SERVER (a remote machine).")
    else:
        if args.mode is None:
            parser.error("choose a direction: --pull or --push.")
        if not args.source or not args.dest:
            parser.error("--source (-s) and --dest (-d) are both required.")

    # --help exits during parse_args(), before any display library is needed.
    load_ui(args.ui)
    print_banner()
    if args.install and not args.source:
        return install_self(args.yes)
    if args.install:
        require_local_program("ssh")
        try:
            return install_remote(args.source, args.yes)
        except (ValueError, RuntimeError) as exc:
            console.print(f"\n[bold red]ERROR:[/bold red] {esc(exc)}")
            return 1

    require_local_program("ssh")
    local_rsync = shutil.which("rsync") is not None
    if local_rsync:
        console.print(f"[green]Local rsync found:[/green] {esc(shutil.which('rsync'))}")
    else:
        console.print("[yellow]rsync not found on this machine.[/yellow]")

    try:
        if not args.yes and not sys.stdin.isatty():
            raise RuntimeError(
                "Standard input is not interactive, so the confirmation prompt "
                "cannot be answered. Rerun with --yes to start without it."
            )

        # ---- 1. direction and remote target
        push = args.mode == "push"
        looks_remote = lambda v: ":" in v and not v.startswith(("/", ".", "~"))
        if push and looks_remote(args.source) and not looks_remote(args.dest):
            raise ValueError(
                "With --push, --source must be the LOCAL folder and --dest the "
                "remote one. To copy from the server to this machine, use --pull."
            )
        if not push and looks_remote(args.dest) and not looks_remote(args.source):
            raise ValueError(
                "With --pull, --source must be the remote folder and --dest the "
                "local one. To copy from this machine to the server, use --push."
            )
        # The remote side is the destination when pushing, the source otherwise.
        ssh_target, rsync_target, remote_path = parse_source(
            args.dest if push else args.source, "--dest" if push else "--source"
        )
        direction = "PUSH (local -> remote)" if push else "PULL (remote -> local)"

        console.rule(f"[bold cyan]{direction}[/bold cyan]")
        console.print(f"SSH destination : [cyan]{esc(ssh_target)}[/cyan]")
        console.print(f"Remote directory: [cyan]{esc(remote_path)}[/cyan]")

        source_size = None
        if push:
            # Check the local side first: no SSH connection is needed for it.
            console.print("[bold]Checking local source and counting folders...[/bold]")
            destination, folders, top_level_count, source_size = discover_local_folders(args.source)
            console.print(f"Local source: {esc(destination)} ({_fmt_bytes(source_size)})")

        # ---- 2. connection and copy method
        login_mode = setup_connection(ssh_target)
        remote_rsync = check_remote_rsync(ssh_target)

        global COPY_METHOD
        if args.method == "rsync" or (args.method == "auto" and local_rsync and remote_rsync):
            if not (local_rsync and remote_rsync):
                missing = "this machine" if not local_rsync else f"the remote machine ({ssh_target})"
                raise RuntimeError(
                    f"PRECHECK FAILED: --method rsync was requested, but rsync is not "
                    f"available on {missing}."
                )
            COPY_METHOD = "rsync"
            method_note = "rsync"
        else:
            check_tar_fallback(ssh_target, args.verify)
            COPY_METHOD = "tar"
            reason = ("requested with --method tar" if args.method == "tar" else
                      "rsync missing on " + " and ".join(
                          x for x, ok in (("this machine", local_rsync),
                                          ("the remote machine", remote_rsync)) if not ok))
            method_note = f"tar over SSH ({reason})"
            console.print(
                f"[yellow]Using the tar-over-SSH fallback: {esc(reason)}. Unchanged files "
                "are skipped; an interrupted file is re-sent whole on the next run.[/yellow]"
            )

        if push:
            console.print("[bold]Preparing remote destination...[/bold]")
            remote_free, dest_exists = prepare_remote_destination(ssh_target, remote_path)
            console.print(
                f"[green]Remote destination is writable:[/green] {esc(remote_path)} "
                f"({_fmt_bytes(remote_free)} free"
                + ("" if dest_exists else "; it will be created after you confirm") + ")"
            )
            if source_size > remote_free:
                console.print(
                    f"[yellow]WARNING: the local source ({_fmt_bytes(source_size)}) is "
                    f"larger than the free space at the destination "
                    f"({_fmt_bytes(remote_free)}). Files already present there are "
                    "not re-sent, so this may still fit; otherwise the transfer "
                    "will fail when the disk fills.[/yellow]"
                )
        else:
            console.print("[bold]Checking remote directory and counting folders...[/bold]")
            folders, top_level_count = discover_remote_folders(ssh_target, remote_path)
            console.print("[bold]Preparing local destination...[/bold]")
            destination, dest_exists = prepare_destination(args.dest)
            console.print(
                f"[green]Destination is writable:[/green] {esc(destination)}"
                + ("" if dest_exists else " (it will be created after you confirm)")
            )

        console.print(f"Immediate subdirectories found: [bold]{len(folders)}[/bold]")
        console.print(
            f"Other top-level entries (files/symlinks): [bold]{top_level_count}[/bold]"
        )

        # ---- 3. jobs, workers, log paths and the plan table
        # Jobs: (display label, folder name or None for top-level files)
        jobs: list[tuple[str, str | None]] = [(f, f) for f in folders]
        if top_level_count:
            jobs.append((TOP_LEVEL_LABEL, None))

        max_workers = args.max_workers
        if login_mode == "shared" and max_workers > SHARED_MAX_WORKERS:
            console.print(
                f"[yellow]Shared-login mode: limiting workers to {SHARED_MAX_WORKERS} "
                f"(requested {max_workers}); sshd allows 10 sessions per "
                "connection by default (MaxSessions).[/yellow]"
            )
            max_workers = SHARED_MAX_WORKERS
        worker_count = min(len(jobs), max_workers)
        # One log directory per run, so a rerun never overwrites earlier logs.
        run_stamp = datetime.now().strftime("%Y%m%d-%H%M%S")
        log_dir = Path.home() / "ravenx_logs" / f"{run_stamp}_{os.getpid()}"  # created after confirmation
        # Index prefix keeps names unique when two folder names sanitise alike.
        log_paths = {
            label: log_dir / f"{index:04d}_{safe_log_name(label)}.log"
            for index, (label, _) in enumerate(jobs, start=1)
        }

        summary = Table(title="Transfer plan")
        summary.add_column("Setting", style="bold")
        summary.add_column("Value")
        summary.add_row("Direction", f"[bold]{direction}[/bold]")
        summary.add_row("Copy method", esc(method_note)
                        + (f"; verify with {REMOTE_HASH_TOOL}" if COPY_METHOD == "tar" and args.verify else ""))
        if push:
            summary.add_row("Local source", esc(f"{destination}  ({_fmt_bytes(source_size)})"))
            summary.add_row("Remote destination", esc(f"{rsync_target}:{remote_path}  "
                                                      f"({_fmt_bytes(remote_free)} free)")
                            + ("" if dest_exists else " [yellow](will be created)[/yellow]"))
            summary.add_row("Existing files", "overwritten if different; nothing is deleted")
        else:
            summary.add_row("Remote source", esc(f"{rsync_target}:{remote_path}"))
            summary.add_row("Local destination", esc(destination)
                            + ("" if dest_exists else " [yellow](will be created)[/yellow]"))
        summary.add_row("Folders discovered", str(len(folders)))
        summary.add_row(
            "Top-level files", f"{top_level_count} (one extra job)" if top_level_count else "none"
        )
        summary.add_row(
            "SSH login",
            "key-based" if login_mode == "key" else "one shared login (ControlMaster)",
        )
        summary.add_row("Parallel workers", f"{worker_count} (maximum {max_workers})")
        summary.add_row("Logs", esc(log_dir))
        summary.add_row(
            "Verification",
            "each job checksum-verified right after its copy" if args.verify else "Not requested",
        )
        console.print(summary)

        if not args.yes:
            try:
                answer = console.input(
                    f"\n[bold yellow]Start {direction.split()[0]} with this source and destination? {esc('[y/N]')}: [/bold yellow]"
                ).strip().lower()
            except EOFError:
                answer = ""
            if answer not in {"y", "yes"}:
                console.print("[yellow]Cancelled; nothing was created or transferred.[/yellow]")
                return 0

        # Confirmed: only now create the destination and the log folder.
        if not dest_exists:
            if push:
                create_remote_destination(ssh_target, remote_path)
            else:
                create_destination(destination)
        try:
            log_dir.mkdir(parents=True, exist_ok=True)
        except OSError as exc:
            raise RuntimeError(f"Could not create the log folder {log_dir}: {exc}") from exc

        # ---- 4. run all jobs
        results: list[JobResult] = []
        with make_progress(worker_count) as progress:
            task_ids = {
                label: progress.add_task(
                    esc(label), total=100, completed=0, speed="—", status="queued"
                )
                for label, _ in jobs
            }

            with ThreadPoolExecutor(max_workers=worker_count) as executor:
                futures = {
                    executor.submit(
                        tar_transfer_job,
                        label,
                        folder,
                        ssh_target,
                        remote_path,
                        destination,
                        log_paths[label],
                        progress,
                        task_ids[label],
                        args.verify,
                        push,
                    ) if COPY_METHOD == "tar" else executor.submit(
                        transfer_folder,
                        label,
                        folder,
                        rsync_target,
                        remote_path,
                        destination,
                        log_paths[label],
                        progress,
                        task_ids[label],
                        args.verify,
                        push,
                    ): label
                    for label, folder in jobs
                }
                # Results arrive in completion order; sorted for the table later.
                try:
                    for future in as_completed(futures):
                        results.append(future.result())
                except KeyboardInterrupt:
                    # Without this, leaving the with-block would wait for every
                    # queued folder to be transferred before stopping.
                    terminate_all_transfers()
                    # Cancel jobs that have not started (shutdown(cancel_futures=
                    # True) does the same but needs Python 3.9+).
                    for pending in futures:
                        pending.cancel()
                    executor.shutdown(wait=False)
                    raise

        # ---- 5. results table, verification report, exit code
        results.sort(key=lambda r: r.label)
        failures = [r for r in results if r.code != 0]

        table = Table(title="Transfer results")
        table.add_column("Folder")
        table.add_column("Copy")
        if args.verify:
            table.add_column("Checksum")
        table.add_column("Log")
        for r in results:
            cells = [esc(r.label), describe_code(r.code)]
            if args.verify:
                cells.append(describe_verify(r))
            table.add_row(*cells, esc(r.log_path.name))
        console.print(table)
        console.print(f"Logs folder: {esc(log_dir)}")

        exit_code = 0
        if failures:
            console.print(
                f"[red]{len(failures)} folder transfer(s) failed. Correct the issue "
                "and rerun the same command: unchanged files are skipped"
                + ("; partially copied files are kept and completed.[/red]" if COPY_METHOD == "rsync"
                   else "; a partially copied file is sent again in full.[/red]")
            )
            exit_code = 1
        else:
            console.print("[green]All folder transfer processes completed successfully.[/green]")

        if args.verify:
            report = write_verification_report(results, log_dir, push)
            verified = [r for r in results if r.verify == "verified"]
            differ = [r for r in results if r.verify == "differences"]
            unconfirmed = [r for r in results if r.verify not in ("verified", "differences")]
            if len(verified) == len(results):
                console.print(
                    f"[green]Checksum verification passed for all {len(results)} job(s) "
                    f"({sum(r.checked for r in results):,} items compared).[/green]"
                )
                console.print(
                    "[dim]Note: items that exist only at the destination are not "
                    "reported. Nothing is ever deleted.[/dim]"
                )
            else:
                exit_code = 1
                if differ:
                    console.print(
                        f"[red]{sum(len(r.differences) for r in differ):,} item(s) missing or "
                        f"different in {len(differ)} job(s); they are listed in the "
                        "verification report.[/red]"
                    )
                    bad_copies = ("the listed files on the REMOTE destination (not your "
                                  "local originals)" if push else "the listed local files")
                    console.print(
                        "[yellow]A normal rerun skips files whose size and modification "
                        "time already match, so it will NOT repair content differences "
                        f"(report lines with 'fc' or 'differs'). Delete {bad_copies}, then rerun the "
                        "same command to copy them again.[/yellow]"
                    )
                if unconfirmed:
                    console.print(
                        f"[yellow]Verification not confirmed for {len(unconfirmed)} "
                        "job(s); see the Checksum column and their logs.[/yellow]"
                    )
            console.print(f"Verification report: {esc(report)}")
        elif not failures:
            console.print(
                "\nRun the same command with [bold]--verify[/bold] to checksum-compare "
                "each folder right after it is copied."
            )
        return exit_code

    except (ValueError, RuntimeError) as exc:
        console.print(f"\n[bold red]ERROR:[/bold red] {esc(exc)}")
        return 1
    except KeyboardInterrupt:
        terminate_all_transfers()
        console.print(
            "\n[yellow]Interrupted. Running transfers were stopped and queued ones "
            "were not started. "
            + ("Partial files are retained (--partial). " if COPY_METHOD == "rsync"
               else "Partially copied files are sent again in full. ") +
            "Rerun the same command to resume.[/yellow]"
        )
        return 130


def _handle_termination(signum, frame) -> None:
    """SIGTERM/SIGHUP (kill, closed terminal): stop transfers and exit through
    the normal cleanup path, so the shared SSH login is closed."""
    terminate_all_transfers()
    raise SystemExit(128 + signum)


if __name__ == "__main__":
    signal.signal(signal.SIGTERM, _handle_termination)
    if hasattr(signal, "SIGHUP"):
        signal.signal(signal.SIGHUP, _handle_termination)
    try:
        exit_code = main()
    finally:
        close_shared_connection()
    raise SystemExit(exit_code)

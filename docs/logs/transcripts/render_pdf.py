"""Print one PDF per transcript log.

A log is one numbered folder under this directory. The PDF contains the
parent transcript in full — prompts, replies, and tool arguments — and then
every worker thread stored under subagents/. Forks stay in their own folders
and get their own PDFs.

The readable Markdown files stay as the short rendering. This script reads
the JSONL.
"""

from __future__ import annotations

import argparse
import json
import re
import shutil
import subprocess
import tempfile
from datetime import datetime
from pathlib import Path

import markdown
from pypdf import PdfReader, PdfWriter

from render_readable import (
    fence,
    heading_blurb,
    parts_of,
    short_time,
    split_user,
)

ROOT = Path(__file__).resolve().parent
PDF_DIR = ROOT / "pdf"
EDGE = Path(r"C:\Program Files (x86)\Microsoft\Edge\Application\msedge.exe")

# A chunk this size printed completely in the previous one-file run.
CHUNK_CHARS = 280_000

FENCE_RE = re.compile(r"(^```.*?^```\s*$)", re.M | re.S)
IMG_RE = re.compile(r'(<img\b[^>]*\bsrc=")([^"]+)(")')
TS_RE = re.compile(r"<timestamp>(.*?)</timestamp>", re.S)
SPLIT_PDF_RE = re.compile(r"^\d\d-\d\d-.*\.pdf$")
IMAGE_PATH_RE = re.compile(
    r"(?i)([A-Za-z]:\\(?:[^\\\r\n]|\\)+?\.(?:png|jpe?g|gif|webp))"
)
IMG_TOKEN_RE = re.compile(r"\{\{IMG:(.*?)\}\}")

CSS = """
@page { margin: 0.7in 0.7in 0.75in 0.7in; }
html { font-size: 11pt; }
body {
  font-family: "Segoe UI", "Segoe UI Symbol", "Cambria Math", sans-serif;
  line-height: 1.45;
  color: #1c1c1c;
  margin: 0;
}
h1 { font-size: 20pt; line-height: 1.2; margin: 0 0 0.4em; }
h2 {
  font-size: 13pt;
  line-height: 1.3;
  margin: 1.4em 0 0.4em;
  padding-top: 0.35em;
  border-top: 1px solid #ccc;
  page-break-after: avoid;
}
h3, h4 { font-size: 12pt; margin: 1em 0 0.3em; page-break-after: avoid; }
p, li { orphans: 3; widows: 3; }
code, pre {
  font-family: Consolas, "Cascadia Mono", monospace;
  font-size: 0.86em;
}
pre {
  white-space: pre-wrap;
  word-break: break-word;
  background: #f4f4f4;
  border: 1px solid #e2e2e2;
  padding: 0.6em 0.75em;
  page-break-inside: auto;
}
code { background: #f3f3f3; padding: 0 0.2em; }
pre code { background: transparent; padding: 0; }
ul { margin-top: 0.3em; }
a { color: #163e73; text-decoration: none; }
img { max-width: 100%; height: auto; display: block; margin: 0.8em 0 1.2em; }
"""

BLURBS = {
    "01-human-progress-summary": (
        "Human progress summary, with the three workers it launched",
        "Dec 4, 8:27 AM – 10:21 PM",
    ),
    "02-clay-specifications-closure": (
        "Clay specifications closure, with its two workers",
        "Dec 4, 2:25 PM – Dec 5, 12:08 AM",
    ),
    "03-clay-closure-publish": (
        "Parallel branch of the Clay chat. Same opening, stops at the public-repo push",
        "Dec 4, 2:25 PM – 3:25 PM",
    ),
    "04-the-sentence-a": (
        "The closure sentence. Ends on the Wick-square question",
        "Dec 5, 12:12 AM – 8:27 AM",
    ),
    "05-the-sentence-b": (
        "Same opening as the sentence chat. Ends on the system follow-up",
        "Dec 5, 12:12 AM – 8:58 AM",
    ),
    "06-log-analysis-calming": (
        "Read the logs and draft a calmer prompt",
        "Dec 5, 9:03 AM – 10:23 AM",
    ),
    "07-inhabit-schwinger": (
        "Inhabit ScaleFreeContinuumSchwingerConvergence",
        "Dec 5, 9:10 AM – 9:39 AM",
    ),
    "08-llm-prompt-calming": (
        "Calming-prompt session, with the workers it launched",
        "Dec 5, 10:30 AM – 5:18 PM",
    ),
    "09-llm-prompt-calming-fork-1": (
        "Fork of the calming-prompt session",
        "Dec 5, 10:30 AM – 1:29 PM",
    ),
    "10-llm-prompt-calming-fork-2": (
        "Second fork of the calming-prompt session",
        "Dec 5, 10:30 AM – 5:00 PM",
    ),
    "11-closure-prompt": (
        "Prompt for docs/CLOSURE.md, with its workers",
        "Dec 5, 5:23 PM – Dec 6, 7:29 AM",
    ),
    "12-continuum-physics": (
        "Continuum physics explanation. Ends on “it is done”",
        "Dec 6, 3:42 PM – 6:54 PM",
    ),
    "13-continuum-physics-fork": (
        "Fork of the continuum-physics chat, through Dec 7",
        "Dec 6, 3:42 PM – Dec 7, 11:40 PM",
    ),
    "14-zero-mode-worker-smear": (
        "Other saved copy of the smear worker. The bytes differ from the copy inside 08",
        "Dec 5, 1:41 PM – 2:13 PM",
    ),
    "15-zero-mode-worker-build": (
        "Other saved copy of the build worker. The bytes differ from the copy inside 08",
        "Dec 5, 4:20 PM – 4:56 PM",
    ),
    "16-zero-mode-worker-estimates": (
        "Other saved copy of the estimates worker. This copy is shorter than the one inside 11",
        "Dec 5, 7:10 PM – 8:47 PM",
    ),
}


def log_dirs(selected: list[str]) -> list[Path]:
    dirs = sorted(p for p in ROOT.iterdir() if p.is_dir() and p.name[:2].isdigit())
    if not selected:
        return dirs
    by_name = {p.name: p for p in dirs}
    missing = [name for name in selected if name not in by_name]
    if missing:
        raise SystemExit(f"unknown log: {', '.join(missing)}")
    return [by_name[name] for name in selected]


def load_records(path: Path) -> list[dict]:
    records = []
    with path.open(encoding="utf-8") as handle:
        for line in handle:
            line = line.strip()
            if line:
                records.append(json.loads(line))
    return records


def first_time(path: Path) -> datetime:
    for record in load_records(path):
        if record.get("role") != "user":
            continue
        text = "".join(
            part.get("text", "")
            for part in parts_of(record)
            if part.get("type") == "text"
        )
        match = TS_RE.search(text)
        if not match:
            continue
        stamp = re.sub(r"\s*\([^)]*\)\s*$", "", match.group(1)).strip()
        try:
            return datetime.strptime(stamp, "%A, %b %d, %Y, %I:%M %p")
        except ValueError:
            continue
    return datetime.fromtimestamp(path.stat().st_mtime)


def attached_images(text: str) -> list[Path]:
    found: list[Path] = []
    seen: set[str] = set()
    for match in IMAGE_PATH_RE.finditer(text):
        path = Path(match.group(1))
        key = str(path)
        if key in seen or not path.exists():
            continue
        seen.add(key)
        found.append(path)
    return found


def tool_section(tools: list[tuple[str, object]]) -> str:
    blocks = ["### Tool calls", ""]
    for name, payload in tools:
        blocks.append(f"#### {name}")
        blocks.append("")
        if isinstance(payload, (dict, list)):
            body = json.dumps(payload, indent=2, ensure_ascii=False)
        else:
            body = "" if payload is None else str(payload)
        blocks.append(fence(body, "json"))
        blocks.append("")
    return "\n".join(blocks)


def take_run(records: list[dict], start: int) -> tuple[str, int]:
    texts: list[str] = []
    tools: list[tuple[str, object]] = []
    notes: list[str] = []
    redacted = 0
    index = start
    while index < len(records) and records[index].get("role") != "user":
        record = records[index]
        if record.get("type") == "turn_ended":
            status = record.get("status") or ""
            error = record.get("error") or ""
            if status != "success" or error:
                notes.append(f"Turn ended: {status}" + (f" — {error}" if error else ""))
            index += 1
            continue
        for part in parts_of(record):
            if part.get("type") == "text":
                text = part.get("text") or ""
                if text.strip() == "[REDACTED]":
                    redacted += 1
                elif text.strip():
                    texts.append(text.strip())
            elif part.get("type") == "tool_use":
                tools.append((part.get("name") or "tool", part.get("input")))
        index += 1

    blocks: list[str] = []
    if texts:
        blocks.append("\n\n".join(texts))
        blocks.append("")
    if redacted:
        word = "stretch" if redacted == 1 else "stretches"
        blocks.append(
            f"*The export replaced {redacted} assistant {word} with `[REDACTED]` before this file was saved.*"
        )
        blocks.append("")
    if tools:
        blocks.append(tool_section(tools))
    for note in notes:
        blocks.append(f"**{note}**")
        blocks.append("")
    return ("\n".join(blocks).rstrip() + "\n") if blocks else "", index


def render_transcript(path: Path, title: str) -> str:
    records = load_records(path)
    out = [
        f"# {title}",
        "",
        f"Source file: `{path.name}`.",
        "Prompts, replies, and tool arguments are included in full.",
        "",
    ]
    turn = 0
    index = 0
    while index < len(records):
        record = records[index]
        if record.get("role") != "user":
            chunk, index = take_run(records, index)
            if chunk:
                out.append(chunk)
            continue
        turn += 1
        text = "".join(
            part.get("text", "")
            for part in parts_of(record)
            if part.get("type") == "text"
        )
        timestamp, query, raw = split_user(text)
        when = short_time(timestamp)
        label = heading_blurb(query or raw)
        prefix = f"{turn}. {when} — " if when else f"{turn}. "
        out.append(f"## {prefix}{label}")
        out.append("")
        for image in attached_images(raw):
            out.append(f"{{{{IMG:{image.as_posix()}}}}}")
            out.append("")
        if query:
            out.append(query)
            out.append("")
            leftover = raw
            if timestamp:
                leftover = TS_RE.sub("", leftover)
            leftover = re.sub(
                r"<user_query>\s*.*?\s*</user_query>",
                "",
                leftover,
                count=1,
                flags=re.S,
            ).strip()
            if leftover:
                out.append("### Attached context stored with this prompt")
                out.append("")
                out.append(fence(leftover))
                out.append("")
        else:
            out.append("### Stored user turn")
            out.append("")
            out.append(fence(raw.strip() or "(empty)"))
            out.append("")
        index += 1
        chunk, index = take_run(records, index)
        if chunk:
            out.append(chunk)
    return "\n".join(out).rstrip() + "\n"


def render_log(directory: Path) -> str:
    parent = next(directory.glob("*.jsonl"))
    parts = [render_transcript(parent, directory.name)]
    sub_dir = directory / "subagents"
    workers = sorted(sub_dir.glob("*.jsonl"), key=first_time) if sub_dir.is_dir() else []
    if workers:
        parts.append(
            "\n# Workers launched from this log\n\n"
            "These threads ran inside the conversation above. "
            "Each one is included here in full.\n"
        )
        for worker in workers:
            parts.append(render_transcript(worker, f"Worker {worker.stem}"))
    return "\n\n".join(parts)


def end_marker(name: str) -> str:
    return f"LOG-END-{name}"


def split_markdown(text: str, limit: int = CHUNK_CHARS) -> list[str]:
    lines = text.splitlines(keepends=True)
    chunks: list[list[str]] = [[]]
    size = 0
    for line in lines:
        is_heading = line.startswith("# ") or line.startswith("## ") or line.startswith("#### ")
        if size >= limit and is_heading and chunks[-1]:
            chunks.append([])
            size = 0
        chunks[-1].append(line)
        size += len(line)
    return ["".join(chunk) for chunk in chunks if "".join(chunk).strip()]


def escape_html_outside_fences(text: str) -> str:
    parts = FENCE_RE.split(text)
    out = []
    for part in parts:
        if part.startswith("```"):
            out.append(part)
        else:
            out.append(part.replace("&", "&amp;").replace("<", "&lt;").replace(">", "&gt;"))
    return "".join(out)


def absolutize_images(html: str, base_dir: Path) -> str:
    def repl(match: re.Match) -> str:
        src = match.group(2)
        if src.startswith(("http://", "https://", "file:", "data:")):
            return match.group(0)
        target = (base_dir / src).resolve()
        if not target.exists():
            return match.group(0)
        return match.group(1) + target.as_uri() + match.group(3)

    return IMG_RE.sub(repl, html)


def to_html(md_text: str, title: str, base_dir: Path) -> str:
    body = markdown.markdown(
        escape_html_outside_fences(md_text),
        extensions=["fenced_code", "tables", "sane_lists"],
    )
    body = absolutize_images(body, base_dir)

    def repl(match: re.Match) -> str:
        path = Path(match.group(1))
        if not path.exists():
            return ""
        return f'<img src="{path.as_uri()}" alt="">'

    body = IMG_TOKEN_RE.sub(repl, body)
    return f"""<!DOCTYPE html>
<html lang="en">
<head>
<meta charset="utf-8">
<title>{title}</title>
<style>{CSS}</style>
</head>
<body>
{body}
</body>
</html>
"""


def print_pdf(html_path: Path, pdf_path: Path) -> None:
    pdf_path.parent.mkdir(parents=True, exist_ok=True)
    if pdf_path.exists():
        pdf_path.unlink()
    with tempfile.TemporaryDirectory(prefix="edge-pdf-") as profile:
        cmd = [
            str(EDGE),
            "--headless=new",
            "--disable-gpu",
            "--no-first-run",
            "--no-default-browser-check",
            "--no-pdf-header-footer",
            f"--user-data-dir={profile}",
            f"--print-to-pdf={pdf_path}",
            html_path.resolve().as_uri(),
        ]
        subprocess.run(cmd, check=False, timeout=300, capture_output=True)
    if not pdf_path.exists() or pdf_path.stat().st_size < 1000:
        raise RuntimeError(f"Edge did not write {pdf_path}")


def has_marker(pdf_path: Path, marker: str) -> bool:
    reader = PdfReader(pdf_path)
    start = max(0, len(reader.pages) - 3)
    text = "\n".join((reader.pages[i].extract_text() or "") for i in range(start, len(reader.pages)))
    return marker in text


def write_log_pdf(directory: Path) -> tuple[Path, int]:
    marker = end_marker(directory.name)
    document = render_log(directory).rstrip() + f"\n\n{marker}\n"
    pieces = split_markdown(document)
    PDF_DIR.mkdir(parents=True, exist_ok=True)
    pdf_path = PDF_DIR / f"{directory.name}.pdf"
    with tempfile.TemporaryDirectory(prefix="log-pdf-") as tmp:
        tmp_dir = Path(tmp)
        part_paths = []
        for index, piece in enumerate(pieces, start=1):
            if len(pieces) > 1:
                piece = f"Part {index} of {len(pieces)}.\n\n{piece}"
            html_path = tmp_dir / f"part-{index:02d}.html"
            part_path = tmp_dir / f"part-{index:02d}.pdf"
            html_path.write_text(
                to_html(piece, directory.name, directory),
                encoding="utf-8",
                newline="\n",
            )
            print(f"  print {index}/{len(pieces)}  {len(piece)} chars", flush=True)
            print_pdf(html_path, part_path)
            part_paths.append(part_path)
        if pdf_path.exists():
            pdf_path.unlink()
        if len(part_paths) == 1:
            shutil.copyfile(part_paths[0], pdf_path)
        else:
            writer = PdfWriter()
            for part_path in part_paths:
                writer.append(part_path)
            with pdf_path.open("wb") as handle:
                writer.write(handle)
    if not has_marker(pdf_path, marker):
        raise RuntimeError(f"{pdf_path.name} is missing its end marker")
    pages = len(PdfReader(pdf_path).pages)
    print(f"{pdf_path.name}  {pages} pages  {pdf_path.stat().st_size} bytes", flush=True)
    return pdf_path, pages


def write_readme(rows: list[tuple[str, int, int]]) -> None:
    lines = [
        "# Transcript PDFs",
        "",
        "One PDF per log. A log is one transcript folder. The file contains that",
        "conversation in full: every prompt, every reply, and every tool call with",
        "its arguments. Worker threads stored under that folder are in the same",
        "PDF, after the parent conversation.",
        "",
        "A fork is a separate folder, so it is a separate PDF. Folders 14–16 are",
        "the other saved copies of three workers. Those copies are not the same",
        "bytes as the copies inside folders 08 and 11.",
        "",
        "Cursor still lists a fork titled “(1) Human progress summary”",
        "(`68ff5eb7-6681-4108-ab06-c92fdc50ac61`). There is no transcript file for",
        "that id, so it is not in a PDF.",
        "",
        "| File | What it is | When (UTC-6) | Pages |",
        "|---|---|---|---|",
    ]
    for name, pages, _size in rows:
        blurb, when = BLURBS[name]
        lines.append(f"| [{name}.pdf](./{name}.pdf) | {blurb} | {when} | {pages} |")
    lines.append("")
    (PDF_DIR / "README.md").write_text("\n".join(lines), encoding="utf-8", newline="\n")


def delete_split_pdfs() -> None:
    for path in PDF_DIR.glob("*.pdf"):
        if SPLIT_PDF_RE.match(path.name):
            path.unlink()


def main() -> None:
    parser = argparse.ArgumentParser()
    parser.add_argument("logs", nargs="*", help="folder names to print; default is every log")
    parser.add_argument(
        "--keep-split",
        action="store_true",
        help="leave the old per-piece PDFs in place",
    )
    args = parser.parse_args()
    if not EDGE.exists():
        raise SystemExit(f"Edge not found at {EDGE}")
    rows = []
    for directory in log_dirs(args.logs):
        _path, pages = write_log_pdf(directory)
        rows.append((directory.name, pages, 0))
    if not args.logs and not args.keep_split:
        delete_split_pdfs()
        write_readme(rows)


if __name__ == "__main__":
    main()

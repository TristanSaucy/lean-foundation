"""Print each readable transcript to a PDF.

Source is the readable Markdown next to each JSONL, with folded tool lists
opened so they appear on the page. The JSONL stays the original record.
"""

from __future__ import annotations

import re
import shutil
import subprocess
import tempfile
from pathlib import Path

import markdown

ROOT = Path(__file__).resolve().parent
PDF_DIR = ROOT / "pdf"
EDGE = Path(r"C:\Program Files (x86)\Microsoft\Edge\Application\msedge.exe")

DETAILS_RE = re.compile(
    r"<details>\s*<summary>(.*?)</summary>(.*?)</details>",
    re.S,
)
FENCE_RE = re.compile(r"(^```.*?^```\s*$)", re.M | re.S)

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
h3 { font-size: 12pt; page-break-after: avoid; }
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
}
code { background: #f3f3f3; padding: 0 0.2em; }
pre code { background: transparent; padding: 0; }
.tools {
  background: #f7f7f7;
  border-left: 3px solid #c8c8c8;
  padding: 0.4em 0.8em;
  margin: 0.7em 0 1em;
  page-break-inside: avoid;
}
.tools p { margin: 0.2em 0 0.4em; font-size: 0.92em; color: #333; }
ul { margin-top: 0.3em; }
a { color: #163e73; text-decoration: none; }
img { max-width: 100%; height: auto; display: block; margin: 0.8em 0 1.2em; }
"""


def unfold_details(text: str) -> str:
    def repl(match: re.Match) -> str:
        summary = re.sub(r"\s+", " ", match.group(1)).strip()
        body = match.group(2).strip()
        return f"\n### {summary}\n\n{body}\n"

    return DETAILS_RE.sub(repl, text)


def escape_html_outside_fences(text: str) -> str:
    parts = FENCE_RE.split(text)
    out = []
    for part in parts:
        if part.startswith("```"):
            out.append(part)
        else:
            out.append(part.replace("&", "&amp;").replace("<", "&lt;").replace(">", "&gt;"))
    return "".join(out)


IMG_RE = re.compile(r'(<img\b[^>]*\bsrc=")([^"]+)(")')


def absolutize_images(html: str, md_path: Path) -> str:
    def repl(match: re.Match) -> str:
        src = match.group(2)
        if src.startswith(("http://", "https://", "file:", "data:")):
            return match.group(0)
        target = (md_path.parent / src).resolve()
        if not target.exists():
            return match.group(0)
        return match.group(1) + target.as_uri() + match.group(3)

    return IMG_RE.sub(repl, html)


def to_html(md_text: str, title: str, md_path: Path | None = None) -> str:
    md_text = md_text.replace(
        "Tool calls are folded to one line each. Full arguments stay in the JSONL.",
        "Tool calls are listed under each reply. Full arguments stay in the JSONL.",
    )
    prepared = escape_html_outside_fences(unfold_details(md_text))
    body = markdown.markdown(
        prepared,
        extensions=["fenced_code", "tables", "sane_lists"],
    )
    if md_path is not None:
        body = absolutize_images(body, md_path)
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


# Reading order. The first number is the conversation, the second is the
# piece inside it, earliest first. Filenames sort in that order.
PDF_NAMES = {
    "01-human-progress-summary/readable.md": "01-01-human-progress",
    "01-human-progress-summary/subagents/readable-31776e1a.md": "01-02-hierarchy-search",
    "01-human-progress-summary/subagents/readable-75978ead.md": "01-03-lean-toolchain",
    "01-human-progress-summary/subagents/readable-6734d232.md": "01-04-prologue-notes",
    "02-clay-specifications-closure/readable.md": "02-01-clay-closure",
    "03-clay-closure-publish/readable.md": "02-02-clay-publish-branch",
    "02-clay-specifications-closure/subagents/readable-43e34cb1.md": "02-03-pure4d-path",
    "02-clay-specifications-closure/subagents/readable-0d14cca1.md": "02-04-ym21-residual",
    "04-the-sentence-a/readable.md": "03-01-the-sentence",
    "05-the-sentence-b/readable.md": "03-02-the-sentence-fork",
    "06-log-analysis-calming/readable.md": "04-01-log-analysis",
    "07-inhabit-schwinger/readable.md": "05-01-inhabit-schwinger",
    "08-llm-prompt-calming/readable.md": "06-01-calming-prompt",
    "09-llm-prompt-calming-fork-1/readable.md": "06-02-calming-fork-to-129pm",
    "10-llm-prompt-calming-fork-2/readable.md": "06-03-calming-fork-to-500pm",
    "08-llm-prompt-calming/subagents/readable-9fc0ba19.md": "06-04-preflight-schwinger",
    "08-llm-prompt-calming/subagents/readable-1b78b33c.md": "06-05-smear-worker",
    "14-zero-mode-worker-smear/readable.md": "06-06-smear-worker-standalone",
    "08-llm-prompt-calming/subagents/readable-abac30dd.md": "06-07-zero-mode-214pm",
    "08-llm-prompt-calming/subagents/readable-443e5e71.md": "06-08-zero-mode-315pm",
    "08-llm-prompt-calming/subagents/readable-52d451eb.md": "06-09-build-worker",
    "15-zero-mode-worker-build/readable.md": "06-10-build-worker-standalone",
    "08-llm-prompt-calming/subagents/readable-094c0786.md": "06-11-zero-mode-457pm",
    "11-closure-prompt/readable.md": "07-01-closure-prompt",
    "11-closure-prompt/subagents/readable-b240c896.md": "07-02-one-theorem",
    "11-closure-prompt/subagents/readable-33a2eb93.md": "07-03-seven-sorries",
    "11-closure-prompt/subagents/readable-9731b66d.md": "07-04-estimates-worker",
    "16-zero-mode-worker-estimates/readable.md": "07-05-estimates-standalone",
    "12-continuum-physics/readable.md": "08-01-continuum-physics",
    "13-continuum-physics-fork/readable.md": "08-02-continuum-physics-fork",
}


def pdf_name(md_path: Path) -> str:
    key = md_path.relative_to(ROOT).as_posix()
    stem = PDF_NAMES.get(key)
    if stem is None:
        raise KeyError(f"no reading-order name for {key}")
    return stem + ".pdf"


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
        subprocess.run(cmd, check=False, timeout=180, capture_output=True)
    if not pdf_path.exists() or pdf_path.stat().st_size < 1000:
        raise RuntimeError(f"Edge did not write {pdf_path}")


def main() -> None:
    if not EDGE.exists():
        raise SystemExit(f"Edge not found at {EDGE}")
    sources = sorted(ROOT.rglob("readable*.md"))
    sources = [p for p in sources if p.parent != PDF_DIR and "pdf" not in p.parts]
    PDF_DIR.mkdir(parents=True, exist_ok=True)
    for md_path in sources:
        title = pdf_name(md_path).removesuffix(".pdf")
        html = to_html(md_path.read_text(encoding="utf-8"), title, md_path)
        html_path = PDF_DIR / (title + ".html")
        pdf_path = PDF_DIR / (title + ".pdf")
        html_path.write_text(html, encoding="utf-8", newline="\n")
        print_pdf(html_path, pdf_path)
        print(f"{pdf_path.name}  {pdf_path.stat().st_size}")
        html_path.unlink()
    shutil.rmtree(PDF_DIR / "__pycache__", ignore_errors=True)


if __name__ == "__main__":
    main()

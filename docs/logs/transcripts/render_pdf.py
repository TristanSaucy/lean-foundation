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


def pdf_name(md_path: Path) -> str:
    if md_path.parent.name == "subagents":
        session = md_path.parent.parent.name
        suffix = md_path.stem.removeprefix("readable-")
        return f"{session}-{suffix}.pdf"
    return f"{md_path.parent.name}.pdf"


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

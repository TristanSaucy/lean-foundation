"""Render stored agent JSONL transcripts as readable Markdown.

User prompts and assistant replies stay in the open. Each tool call is
one line, folded under the reply. The JSONL beside the Markdown file is
the original, including full tool arguments. Where the export stored the
literal token [REDACTED], that is marked in place.
"""

from __future__ import annotations

import html
import json
import os
import re
from pathlib import Path

ROOT = Path(__file__).resolve().parent

TS_RE = re.compile(r"<timestamp>(.*?)</timestamp>", re.S)
UQ_RE = re.compile(r"<user_query>\s*(.*?)\s*</user_query>", re.S)
FENCE_RE = re.compile(r"`{3,}")


def fence(text: str, lang: str = "") -> str:
    longest = 2
    for match in FENCE_RE.finditer(text):
        longest = max(longest, len(match.group(0)))
    ticks = "`" * (longest + 1)
    return f"{ticks}{lang}\n{text}\n{ticks}\n"


def details(summary: str, body: str) -> str:
    return f"<details>\n<summary>{html.escape(summary)}</summary>\n\n{body.rstrip()}\n\n</details>\n"


def tool_line(name: str, inp: object) -> str:
    if not isinstance(inp, dict):
        return name
    if name == "Read":
        path = str(inp.get("path") or "")
        bits = [f"Read `{Path(path).name or path}`"]
        extra = []
        if "offset" in inp:
            extra.append(f"offset {inp['offset']}")
        if "limit" in inp:
            extra.append(f"limit {inp['limit']}")
        if extra:
            bits.append("(" + ", ".join(extra) + ")")
        return " ".join(bits)
    if name == "Grep":
        pattern = str(inp.get("pattern") or "").replace("\n", " ")
        if len(pattern) > 80:
            pattern = pattern[:77] + "..."
        return f"Grep `{pattern}`"
    if name == "Glob":
        return f"Glob `{inp.get('glob_pattern') or ''}`"
    if name in ("Shell", "Bash"):
        cmd = str(inp.get("command") or "").replace("\n", " ")
        if len(cmd) > 140:
            cmd = cmd[:137] + "..."
        return f"Shell `{cmd}`"
    if name in ("Write", "StrReplace", "Delete"):
        path = str(inp.get("path") or inp.get("file_path") or "")
        return f"{name} `{Path(path).name or path}`"
    if name in ("CallDynamicTool", "GetDynamicTools"):
        tool = inp.get("toolName") or inp.get("name") or ""
        ns = inp.get("namespace") or ""
        label = f"{ns}.{tool}".strip(".")
        return f"{name} `{label}`" if label else name
    for key in ("path", "query", "pattern", "command", "glob_pattern", "target_directory"):
        if inp.get(key):
            val = str(inp[key]).replace("\n", " ")
            if len(val) > 80:
                val = val[:77] + "..."
            return f"{name} `{val}`"
    return name


def parts_of(record: dict) -> list:
    msg = record.get("message")
    if isinstance(msg, dict) and isinstance(msg.get("content"), list):
        return [p for p in msg["content"] if isinstance(p, dict)]
    return []


def split_user(text: str) -> tuple[str, str, str]:
    ts_m = TS_RE.search(text)
    uq_m = UQ_RE.search(text)
    timestamp = ts_m.group(1).strip() if ts_m else ""
    query = uq_m.group(1).strip() if uq_m else ""
    return timestamp, query, text


def short_time(timestamp: str) -> str:
    # "Friday, Dec 4, 2026, 2:25 PM (UTC-6)" -> "Dec 4, 2:25 PM"
    m = re.search(
        r"([A-Z][a-z]+ \d{1,2}, \d{4}, \d{1,2}:\d{2} [AP]M)",
        timestamp,
    )
    if not m:
        return timestamp
    rest = m.group(1)
    # drop the year
    return re.sub(r", \d{4}", "", rest)


def heading_blurb(query: str) -> str:
    line = query.strip().splitlines()[0] if query.strip() else "system turn"
    line = re.sub(r"\s+", " ", line)
    if len(line) > 88:
        line = line[:85] + "..."
    return line.replace("|", "/")


def render(path: Path) -> str:
    records = []
    with path.open(encoding="utf-8") as handle:
        for line in handle:
            line = line.strip()
            if line:
                records.append(json.loads(line))

    title = path.parent.name
    if path.parent.name == "subagents":
        title = f"{path.parent.parent.name} / {path.stem}"
    else:
        title = path.parent.name

    out: list[str] = [
        f"# {title}",
        "",
        f"Readable rendering of `{path.name}`.",
        "User prompts and assistant replies are in the open.",
        "Tool calls are folded to one line each. Full arguments stay in the JSONL.",
        "",
    ]

    turn = 0
    i = 0
    while i < len(records):
        rec = records[i]
        role = rec.get("role")
        if role != "user":
            # Leading assistant/status lines before the first user turn.
            chunk, i = take_assistant_run(records, i)
            if chunk:
                out.append(chunk)
            continue

        turn += 1
        text = "".join(
            p.get("text", "") for p in parts_of(rec) if p.get("type") == "text"
        )
        timestamp, query, raw = split_user(text)
        when = short_time(timestamp)
        label = heading_blurb(query or raw)
        prefix = f"{turn}. {when} — " if when else f"{turn}. "
        out.append(f"## {prefix}{label}")
        out.append("")
        if query:
            out.append(query)
            out.append("")
            leftover = raw
            if timestamp:
                leftover = TS_RE.sub("", leftover)
            leftover = UQ_RE.sub("", leftover).strip()
            if leftover:
                out.append(details("Attached context stored with this prompt", fence(leftover)))
        else:
            out.append(details("Stored user turn (no user_query block)", fence(raw.strip() or "(empty)")))
        i += 1
        chunk, i = take_assistant_run(records, i)
        if chunk:
            out.append(chunk)

    return "\n".join(out).rstrip() + "\n"


def take_assistant_run(records: list, start: int) -> tuple[str, int]:
    texts: list[str] = []
    tools: list[tuple[str, object]] = []
    notes: list[str] = []
    redacted = 0
    i = start
    while i < len(records) and records[i].get("role") != "user":
        rec = records[i]
        if rec.get("type") == "turn_ended":
            status = rec.get("status") or ""
            err = rec.get("error") or ""
            if status != "success" or err:
                notes.append(f"Turn ended: {status}" + (f" — {err}" if err else ""))
            i += 1
            continue
        for part in parts_of(rec):
            if part.get("type") == "text":
                t = part.get("text") or ""
                if t.strip() == "[REDACTED]":
                    redacted += 1
                elif t.strip():
                    texts.append(t.strip())
            elif part.get("type") == "tool_use":
                tools.append((part.get("name") or "tool", part.get("input")))
        i += 1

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
        lines = [f"- {tool_line(name, inp)}" for name, inp in tools]
        noun = "tool call" if len(tools) == 1 else "tool calls"
        blocks.append(details(f"{len(tools)} {noun}", "\n".join(lines)))
    if notes:
        for note in notes:
            blocks.append(f"**{note}**")
            blocks.append("")
    return ("\n".join(blocks).rstrip() + "\n") if blocks else "", i


def readable_path(path: Path) -> Path:
    if path.parent.name == "subagents":
        return path.with_name(f"readable-{path.stem[:8]}.md")
    return path.with_name("readable.md")


def main() -> None:
    written = 0
    for path in sorted(ROOT.rglob("*.jsonl")):
        dest = readable_path(path)
        dest.write_text(render(path), encoding="utf-8", newline="\n")
        written += 1
        print(f"{dest.relative_to(ROOT)}  {dest.stat().st_size}")
    print("wrote", written)


if __name__ == "__main__":
    main()

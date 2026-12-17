#!/usr/bin/env bash
# Replay one leanexport through the five checkers `lake check --paranoid` adds
# ahead of Lean's own kernel. Lean's kernel and the axiom line stay with
# `lake check` so this script does not parse the export a second time.
#
# con-leche and con-ron default to one worker per hardware thread, and each
# worker reserves about 1 GiB of stack. On the GitHub runner that pushes the
# continuum export into swap, and the step sits there until the job is
# cancelled. `--jobs=1` is the plain loop: same verdict, folded in record
# order, and it stays in RAM.
set -euo pipefail

FILE="${1:?usage: replay-export.sh FILE.ndjson}"
BIN="$(lean --print-prefix)/bin"
JOBS="${REPLAY_JOBS:-1}"
PROGRESS="${REPLAY_PROGRESS:-2000}"

if [[ ! -f "$FILE" ]]; then
  echo "replay-export: missing $FILE" >&2
  exit 2
fi

echo "replay $FILE ($(wc -c < "$FILE") bytes) jobs=$JOBS"
ls -lh "$FILE"
date -u
free -h

(
  while sleep 30; do
    echo "heartbeat $(date -u +%H:%M:%S)"
    free -h
  done
) &
HEARTBEAT=$!
trap 'kill "$HEARTBEAT" 2>/dev/null || true' EXIT

run() {
  echo "=== $(date -u +%H:%M:%S) $* ==="
  if command -v stdbuf >/dev/null 2>&1; then
    stdbuf -oL -eL "$@"
  else
    "$@"
  fi
  echo "=== $(date -u +%H:%M:%S) done: $1 ==="
}

run "$BIN/con-leche" --verified --jobs="$JOBS" --progress="$PROGRESS" "$FILE"
run "$BIN/con-ron" --verified --jobs="$JOBS" --progress="$PROGRESS" "$FILE"
run "$BIN/leanchecker-paranoid" --silent --from-export "$FILE"
run "$BIN/lean4lean" --import "$FILE"

CFG="$(mktemp)"
python3 - "$CFG" "$FILE" <<'PY'
import json, sys
cfg, path = sys.argv[1], sys.argv[2]
with open(cfg, "w") as handle:
    json.dump({
        "use_stdin": False,
        "export_file_path": path,
        "permitted_axioms": ["propext", "Classical.choice", "Quot.sound"],
        "unpermitted_axiom_hard_error": False,
        "num_threads": 1,
        "nat_extension": True,
        "string_extension": True,
    }, handle)
PY
run "$BIN/nanoda_bin" "$CFG"
rm -f "$CFG"

echo "external kernels accepted $FILE"

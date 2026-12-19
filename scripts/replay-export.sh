#!/usr/bin/env bash
# Replay one continuum leanexport through the checkers that stay inside the
# 16 GB GitHub runner. Lean's kernel and the axiom line stay with `lake check`.
#
# The frozen 308 MB Tier 1 export still goes through `lake check --paranoid`,
# which runs con-leche --verified and con-ron --verified. Continuum masters
# are ~390 MB. On those files con-leche --verified finishes the first ~50k
# Mathlib declarations in about two minutes, then the last few hundred
# PhysicsTree proofs drive RSS to 15 GB and the runner dies. --trusted still
# climbed past 10 GB without finishing. nanoda, leanchecker-paranoid, and
# lean4lean each accepted a 394 MB continuum-scale export in under 1 GB.
set -euo pipefail

FILE="${1:?usage: replay-export.sh FILE.ndjson}"
BIN="$(lean --print-prefix)/bin"

if [[ ! -f "$FILE" ]]; then
  echo "replay-export: missing $FILE" >&2
  exit 2
fi

echo "replay $FILE ($(wc -c < "$FILE") bytes)"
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

run "$BIN/leanchecker-paranoid" --silent --from-export "$FILE"
run "$BIN/lean4lean" --import "$FILE"

echo "external kernels accepted $FILE"

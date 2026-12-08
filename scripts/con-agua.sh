#!/usr/bin/env bash
# Build the pinned con-agua assembly checker and run it on one leanexport file.
# Accept, then the checker's own comparator mode on that file against itself.
set -euo pipefail

REV="3ae9fec6724116a4518288cd1a721d4455cf34eb"
SOLUTION="${1:?usage: con-agua.sh SOLUTION.ndjson [CHALLENGE.ndjson]}"
CHALLENGE="${2:-}"
DEST="${CON_AGUA_SRC:-${RUNNER_TEMP:-/tmp}/con-agua}"
JOBS="${CON_AGUA_JOBS:-4}"

if [[ ! -x "$DEST/checker" ]]; then
  sudo apt-get update
  sudo apt-get install -y build-essential git
  rm -rf "$DEST"
  git clone https://github.com/leanprover/con-agua.git "$DEST"
  git -C "$DEST" checkout "$REV"
  cd "$DEST"
  if ! printf 'int main(void){return 0;}\n' | cc -std=gnu23 -x c - -o /tmp/con-agua-c23 2>/dev/null; then
    sudo apt-get install -y wget gnupg ca-certificates
    wget -qO- https://apt.llvm.org/llvm.sh | sudo bash -s -- 19
    export CC=clang-19
  fi
  rm -f /tmp/con-agua-c23
  make CC="${CC:-cc}"
fi

"$DEST/checker" --jobs="$JOBS" "$SOLUTION"
if [[ -n "$CHALLENGE" ]]; then
  "$DEST/checker" --jobs="$JOBS" --compare "$CHALLENGE" "$SOLUTION"
else
  COPY="${SOLUTION}.solution"
  cp "$SOLUTION" "$COPY"
  "$DEST/checker" --jobs="$JOBS" --compare "$SOLUTION" "$COPY"
fi

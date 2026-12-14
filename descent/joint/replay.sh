#!/bin/bash
set -euo pipefail
# Replay the supplied Lean source without accepting any cached .olean files.
export LEAN_PATH=.
sha256sum -c frozen
check() {
  lean -o "$1.olean" "$1.lean" >"$1.recheck" 2>&1
  if grep -E 'sorryAx|ofReduce|error:' "$1.recheck"; then exit 1; fi
  leanchecker "$1"
  echo "$1 verified"
}
check Kernel
check Train
export -f check
printf '%s\n' F[0-9]*.lean N[0-9]*.lean | sed 's/\.lean$//' | xargs -n1 -P4 bash -ec 'check "$1"' --
printf '%s\n' B[0-9]*.lean | sed 's/\.lean$//' | xargs -n1 -P4 bash -ec 'check "$1"' --
check Necessity

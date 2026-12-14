#!/bin/bash
set -euo pipefail
for kind in weakened admitted; do
  d=$(mktemp -d)
  cp *.lean comparator.json lake-manifest.json lakefile.toml lean-toolchain isolated.sh "$d"
  (
    cd "$d"
    if [[ $kind == weakened ]]; then
      sed -i '0,/^theorem claim0 :/s/^theorem claim0 :.*/theorem claim0 : True := True.intro/' Answers.lean
      reason="statement do not match"
    else
      sed -i '0,/^theorem claim0 :/s/^\(theorem claim0 : .*\) := .*/\1 := by sorry/' Answers.lean
      reason="Illegal axiom detected"
    fi
    lake build Answers
    if ./isolated.sh comparator >log 2>&1; then exit 1; fi
    grep -F "$reason" log
  )
done

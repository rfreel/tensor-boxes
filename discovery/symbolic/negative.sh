#!/bin/bash
set -euo pipefail
for mode in weak admitted; do
 d=$(mktemp -d)
 cp *.lean comparator.json lake-manifest.json lakefile.toml lean-toolchain isolated.sh "$d"
 (
  cd "$d"
  if [ "$mode" = weak ]; then
    sed -i '/^namespace T0$/a theorem forever : True := True.intro' Answers.lean
    sed -i '/^namespace T0$/,/^end T0$/s/^theorem forever (k/theorem replaced (k/' Answers.lean
    msg='statement do not match'
  else
    sed -i '/^namespace T0$/,/^end T0$/s/^  consequence _ _ (arbitraryTime .*$/  by sorry/' Answers.lean
    msg='Illegal axiom detected'
  fi
  lake build Answers
  if ./isolated.sh comparator >log 2>&1; then exit 1; fi
  grep -F "$msg" log
 )
done

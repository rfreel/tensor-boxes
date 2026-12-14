#!/bin/bash
set -eu
for mode in weak admitted corrupt; do
 d=$(mktemp -d)
 cp *.lean comparator.json lake-manifest.json lakefile.toml lean-toolchain isolated.sh "$d"
 (
  cd "$d"
  case "$mode" in
  weak) sed -i 's/^theorem B144K59.upper .*/theorem B144K59.upper : True := True.intro/' Answers.lean
        msg='statement do not match' ;;
  admitted) sed -i 's/^theorem B144K59.upper .*/theorem B144K59.upper : bad 144 59 := by sorry/' Answers.lean
        msg='Illegal axiom detected' ;;
  corrupt) sed -i 's/⟨29,2⟩/⟨29,4⟩/' Learned.lean
        if lake build Answers >log 2>&1; then exit 1; fi
        grep -m1 'error: Answers.lean' log; exit 0;;
  esac
  lake build Answers
  if ./isolated.sh comparator >log 2>&1; then exit 1; fi
  grep -F "$msg" log
 )
done

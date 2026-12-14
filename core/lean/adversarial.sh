#!/bin/bash
set -eu
cd "$(dirname "$0")"
for kind in weaker forbidden; do
  temp=$(mktemp -d)
  cp *.lean *.toml *.json lean-toolchain isolated.sh "$temp/"
  (
    cd "$temp"
    if [ "$kind" = weaker ]; then
      sed -i '/^theorem fourClasses /,/^$/c\theorem fourClasses (_n : Nat) : True := True.intro' Solution.lean
    else
      sed -i '/^theorem fourClasses /,/^$/ { /  obtain /c\  sorry
      /  exact ⟨e,hi,hs⟩/d
      }' Solution.lean
    fi
    lake build Solution
    if ./isolated.sh comparator >output 2>&1; then echo "mutation accepted"; exit 1; fi
    if [ "$kind" = weaker ]; then grep -F "statement do not match: 'Z.fourClasses'" output; else grep -F "Illegal axiom detected: 'sorryAx'" output; fi
    echo "$kind rejected"
    tail -10 output
  )
done

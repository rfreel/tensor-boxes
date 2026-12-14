#!/bin/bash
set -euo pipefail
cd "$(dirname "$0")"
for kind in weak admitted; do
  d=$(mktemp -d)
  cp *.lean *.json *.toml lean-toolchain isolated.sh "$d"
  (
    cd "$d"
    if [ "$kind" = weak ]; then
      sed -i '/^theorem hendel12 /,$d' SquareProof.lean
      printf 'theorem hendel12 (_m _k : Nat) (_hm : 3 ≤ _m) : True := True.intro\nend Runs\n' >> SquareProof.lean
      reason="statement do not match"
    else
      sed -i '/^  simp only \[digitEq\]/,$d' SquareProof.lean
      printf '  sorry\nend Runs\n' >>SquareProof.lean
      reason="Illegal axiom detected"
    fi
    lake build SquareProof
    if ./isolated.sh comparator >log 2>&1; then exit 1; fi
    grep -F "$reason" log
  )
done

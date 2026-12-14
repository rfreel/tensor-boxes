#!/bin/bash
set -euo pipefail
h=$(cd "$(dirname "$0")" && pwd)
mode=$1
e=$2
for kind in weak forged; do
  d=$(mktemp -d)
  cp *.lean lean-toolchain lake-manifest.json lakefile.toml comparator.json "$d/"
  (
    cd "$d"
    case "$kind" in
      weak)
        printf 'import Lift\nnamespace Runs\ntheorem target : True := True.intro\nend Runs\n' >Solution.lean
        reason="statement do not match" ;;
      forged)
        python3 -I - <<'PY'
from pathlib import Path
claim=Path('Challenge.lean').read_text().split('theorem target :')[1].split(':= by sorry')[0].strip()
Path('Solution.lean').write_text(f'import Lift\nnamespace Runs\naxiom forged : {claim}\ntheorem target : {claim} := forged\nend Runs\n')
PY
        reason='Illegal axiom detected' ;;
    esac
    if "$h/compare.sh" "$mode" >"$e/$kind.log" 2>&1; then echo 'mutant survived'; exit 1; fi
    grep -Fx 'challenge write probe EACCES' "$e/$kind.log"
    grep -F "$reason" "$e/$kind.log"
  )
  rm -rf -- "$d"
done

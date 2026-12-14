#!/bin/bash
set -euo pipefail
h=$(cd "$(dirname "$0")" && pwd)
mode=$1
e=$2
"$h/isolated.sh" lake build Solution Challenge >"$e/build.log" 2>&1
printf 'import Solution\n#print axioms Runs.target\n' > Audit.lean
"$h/isolated.sh" lake env lean Audit.lean >"$e/axioms.log" 2>&1
python3 -I - "$e/axioms.log" <<'PY'
import sys,re
s=open(sys.argv[1]).read().splitlines()
if len(s)!=2 or s[0]!='challenge write probe EACCES':raise SystemExit('unexpected audit output')
if s[1]!="'Runs.target' does not depend on any axioms":
 m=re.fullmatch(r"'Runs.target' depends on axioms: \[([^\]]+)\]",s[1])
 if not m or not set(m[1].split(', '))<={'propext','Classical.choice','Quot.sound'}:raise SystemExit('unapproved axioms')
PY
for mod in Solution Challenge; do
  f=theorem
  if test "$mod" = Challenge; then f=challenge; fi
  "$h/isolated.sh" lake env leanexport "$mod" -- Quot Quot.mk Quot.lift Quot.ind Runs.target propext Quot.sound Classical.choice Nat.add Nat.sub Nat.mul Nat.pow Nat.gcd Nat.div Nat.mod Nat.beq Nat.ble Nat.land Nat.lor Nat.xor Nat.shiftLeft Nat.shiftRight String.ofList Char.ofNat List eagerReduce Nat String String.mk Char optParam autoParam semiOutParam outParam >"$f.raw"
  head -1 "$f.raw"|grep -Fx 'challenge write probe EACCES'
  tail -n +2 "$f.raw" > "$f.ndjson"
  head -1 "$f.ndjson"|grep -F 'lean4export'
done
if grep -Fq sorryAx theorem.ndjson; then exit 1; fi
"$h/isolated.sh" leanchecker --silent --from-export theorem.ndjson
"$h/compare.sh" "$mode" --challenge-from-export challenge.ndjson --solution-from-export theorem.ndjson >"$e/replay.log" 2>&1
cp theorem.ndjson "$e/"
sha256sum theorem.ndjson

#!/bin/bash
set -euo pipefail
cd "$(dirname "$0")"
: "${BENDTT:?Set BENDTT to the built kernel}"
bend version
bend proof.bend --verdict
bend proof.bend -o proof.bendtt
"$BENDTT" proof.bendtt
sed '1s/ == .* : Nat/ == (.Zero, ()) : Nat/' proof.bendtt > forged.bendtt
if "$BENDTT" forged.bendtt > negative.log 2>&1; then exit 1; fi
grep 'In main:' negative.log
echo 'forged proof rejected'
python generate.py | cmp - path.bend
bend path.bend --verdict
bend path.bend -o path
test "$(./path)" = 121
bend path.bend -o path.mjs
sed 's/term(p, 121,/term(p, 120,/' path.bend > mutant.bend
bend mutant.bend --verdict
bend mutant.bend -o mutant.mjs
sed 's/path.mjs/mutant.mjs/' measure.mjs > wrong.mjs
node wrong.mjs
if python check.py > mutant.log 2>&1; then exit 1; fi
grep 'got == list(w)\|got==list(w)' mutant.log
echo 'incorrect tensor rejected'
node measure.mjs
python check.py

#!/bin/bash
set -euo pipefail
out=$(mktemp -d)
echo "Rebuilding in $out"
cp *.py run.sh seed frozen train plan Kernel.lean Necessity.lean "$out/"
(
 cd "$out"
 export LEAN_PATH=.
 bash run.sh >batch.log 2>&1
 python3 secondary.py >extra.log
 python3 stress.py >stress.log
 python3 cross.py >cross.log
 python3 refute.py >negatives
 python3 more.py >more.log
 python3 mutate.py >mutations
 lean -o Necessity.olean Necessity.lean >necessity.log
 leanchecker Necessity
 echo replayed >>necessity.log
 python3 summarize.py >summary.log
)
cmp scores.csv "$out/scores.csv"
for file in cases records *.input F*.json F*.lean B[0-9]*.lean N[0-9]*.lean; do cmp "$file" "$out/$file"; done
echo 'identical scores, inputs, proposals and generated Lean proofs'

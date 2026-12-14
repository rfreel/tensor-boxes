#!/bin/bash
set -euo pipefail
lake build Answers
mapfile -t names < <(sed -n 's/^#print axioms //p' Audit.lean)
lake env leanexport Answers -- Quot Quot.mk Quot.lift Quot.ind "${names[@]}" propext Quot.sound Classical.choice Nat.add Nat.sub Nat.mul Nat.pow Nat.gcd Nat.div Nat.mod Nat.beq Nat.ble Nat.land Nat.lor Nat.xor Nat.shiftLeft Nat.shiftRight String.ofList Char.ofNat List eagerReduce Nat String String.mk Char optParam autoParam semiOutParam outParam >solution.ndjson
if grep -q sorryAx solution.ndjson; then exit 1; fi
leanchecker --silent --from-export solution.ndjson
echo 'Export accepted'
sha256sum solution.ndjson
for m in Syntax Kernel Spec Sound Learned Base Algebra Answers; do
 lake env leanchecker "$m"
 echo "$m passed"
done

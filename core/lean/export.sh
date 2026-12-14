#!/bin/bash
set -euo pipefail
cd "$(dirname "$0")"
lake build Solution
mapfile -t names < <(sed -n 's/^theorem \([A-Za-z0-9_]*\).*/Z.\1/p' Solution.lean)
lake env leanexport Solution -- Quot Quot.mk Quot.lift Quot.ind "${names[@]}" propext Quot.sound Classical.choice Nat.add Nat.sub Nat.mul Nat.pow Nat.gcd Nat.div Nat.mod Nat.beq Nat.ble Nat.land Nat.lor Nat.xor Nat.shiftLeft Nat.shiftRight String.ofList Char.ofNat List eagerReduce Nat String String.mk Char optParam autoParam semiOutParam outParam >solution.ndjson
leanchecker --silent --from-export solution.ndjson
echo "Lean kernel accepted full theorem list"
sha256sum solution.ndjson

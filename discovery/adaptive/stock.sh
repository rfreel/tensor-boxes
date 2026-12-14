#!/bin/bash
set -euo pipefail
lake build Challenge
mapfile -t names < <(sed -n 's/^#print axioms //p' Audit.lean)
lake env leanexport Challenge -- Quot Quot.mk Quot.lift Quot.ind "${names[@]}" propext Quot.sound Classical.choice Nat.add Nat.sub Nat.mul Nat.pow Nat.gcd Nat.div Nat.mod Nat.beq Nat.ble Nat.land Nat.lor Nat.xor Nat.shiftLeft Nat.shiftRight String.ofList Char.ofNat List eagerReduce Nat String String.mk Char optParam autoParam semiOutParam outParam >challenge.ndjson
lake comparator --paranoid --challenge-from-export challenge.ndjson --solution-from-export solution.ndjson

#!/bin/bash
set -eu
cd "$(dirname "$0")"
lake build Proof13
lake env leanexport Proof13 -- Quot Quot.mk Quot.lift Quot.ind Runs.hendel13 propext Quot.sound Classical.choice Nat.add Nat.sub Nat.mul Nat.pow Nat.gcd Nat.div Nat.mod Nat.beq Nat.ble Nat.land Nat.lor Nat.xor Nat.shiftLeft Nat.shiftRight String.ofList Char.ofNat List eagerReduce Nat String String.mk Char optParam autoParam semiOutParam outParam >theorem.ndjson
leanchecker --silent --from-export theorem.ndjson
if grep -q sorryAx theorem.ndjson; then exit 1; fi
sha256sum theorem.ndjson

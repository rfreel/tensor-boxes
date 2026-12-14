#!/bin/bash
set -euo pipefail
cd "$(dirname "$0")"
sha256sum -c contents.sha256
sha256sum -c target.sha256
sha256sum -c boxes.sha256
lake comparator --paranoid
lake build SquareProof
lake env lean Audit.lean
for m in Spec Solution ExactProof WindowSpec WindowProof Markers Witness Exclude SquareProof; do
    lake env leanchecker "$m"
done
leanchecker --silent --from-export theorem.ndjson
python3 boxes.py
for i in 1 2; do
    python3 raw.py "$(cut -d' ' -f2 "evidence/raw$i.log")" | cmp - "evidence/raw$i.log"
done

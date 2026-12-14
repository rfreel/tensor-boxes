#!/bin/bash
set -euo pipefail
cd "$(dirname "$0")"
sha256sum -c contents.sha256
sha256sum -c target.sha256
sha256sum -c synthesis.sha256
case "${1:-stock}" in
  stock) lake comparator --paranoid ;;
  outer) ./isolated.sh comparator --paranoid ;;
  *) exit 2 ;;
esac
lake build Proof13
lake env lean Audit.lean | cmp - evidence/axioms.log
for m in Spec Solution ExactProof WindowSpec WindowProof Markers Witness Generated Algebra Seed Lift Proof13; do
  lake env leanchecker "$m"
done
leanchecker --silent --from-export theorem.ndjson
d=$(mktemp -d)
cp *.py synthesis.sha256 "$d"
(cd "$d"; python3 discover.py; sha256sum -c synthesis.sha256)
for i in 1 2; do
    python3 audit.py "$(head -1 "evidence/raw$i.log" |cut -d' ' -f2)" | cmp - "evidence/raw$i.log"
done
echo "Replay passed"

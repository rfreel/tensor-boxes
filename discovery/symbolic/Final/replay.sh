#!/bin/bash
# Regenerate all inputs and certificates in a blank directory using the fixed draw.
set -euo pipefail
cd "$(dirname "$0")"
sha256sum -c freeze.sha256
sha256sum -c targets.sha256
sha256sum -c discovery.sha256
d=$(mktemp -d)
cp $(cut -d' ' -f3 freeze.sha256) freeze.sha256 seed.txt "$d"
(cd "$d"; ./frozen.sh)
for f in laws.json outside.json goals.json families.json Goals.lean Inputs.lean Challenge.lean comparator.json direct.txt certs.json Guesses.lean Invariants.lean Answers.lean Audit.lean evidence/axioms.log; do
  cmp "$f" "$d/$f"
done
python independent.py |cmp - evidence/independent.log
python rank_audit.py |cmp - evidence/rank.log
leanchecker --silent --from-export solution.ndjson
case "${1:-replay}" in
  replay) ;;
  full) (cd "$d"; ./verify.sh); ./extra.sh; bash negative.sh ;;
  stock) (cd "$d"; lake comparator --paranoid) ;;
  *) exit 2 ;;
esac
echo "Replay passed"

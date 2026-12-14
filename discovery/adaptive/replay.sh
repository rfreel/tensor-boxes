#!/bin/bash
set -euo pipefail
cd "$(dirname "$0")"
root=$PWD
sha256sum -c freeze.sha256
sha256sum -c targets.sha256
python beacon.py
python render.py
sha256sum -c discovery.sha256
(cd OE; python ../recurrence.py; python certify.py)
(cd Degree; python generate.py)
for dir in . OE Degree; do
 (cd "$dir"
  lake build Answers
  lake env lean Audit.lean
  bash verify.sh
  bash export.sh
  bash "$root/reuse.sh")
done
bash negative.sh
python audit.py

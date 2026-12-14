#!/bin/bash
set -euo pipefail
mkdir -p evidence
sha256sum -c freeze.sha256 >evidence/before.log
python draw.py
python render.py inputs
python render.py goals
python challenge.py
sha256sum seed.txt laws.json families.json goals.json outside.json Inputs.lean Goals.lean Challenge.lean Audit.lean comparator.json >targets.sha256
./closed.sh >evidence/search.log 2>&1
sha256sum direct.txt certs.json Guesses.lean Invariants.lean >discovery.sha256
lake build Invariants >evidence/induction.log 2>&1
python render.py finish
lake build Answers >evidence/build.log 2>&1
lake env lean Audit.lean >evidence/axioms.log
sha256sum -c freeze.sha256 >evidence/after.log
sha256sum -c targets.sha256 >>evidence/after.log
sha256sum -c discovery.sha256 >>evidence/after.log

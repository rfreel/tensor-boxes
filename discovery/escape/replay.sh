#!/bin/bash
set -euo pipefail
cd "$(dirname "$0")"
sha256sum -c freeze.sha256
sha256sum -c targets.sha256
python beacon.py
python selectrows.py
sha256sum -c targets.sha256
python solve.py training.json previous.json new.json
sha256sum -c discovery.sha256
lake build Answers
lake env lean Tests.lean
lake env lean Audit.lean >evidence/axioms
bash verify.sh
bash export.sh
bash challenge.sh
bash reuse.sh > evidence/replay.log 2>&1
bash negative.sh
python secondary.py
python audit.py

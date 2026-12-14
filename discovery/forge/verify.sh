#!/bin/bash
set -euo pipefail
export LEAN_PATH=.:${LEAN_PATH:-}
sha256sum -c freeze.sha256
# The original batch contains failed proofs. Regenerate and check the split.
if bash run.sh >run.log 2>&1; then echo "Unexpected original batch success"; exit 1; fi
grep -q 'Blind.lean:.*error' Blind.log
bash partial.sh >partial.log 2>&1
python3 attack.py >attack.log
bash after.sh >after.log 2>&1
python3 score.py | tee score.log
sha256sum -c freeze.sha256

#!/bin/bash
set -euo pipefail
export PYTHONPATH="$PWD/src"
sha256sum -c second.sha256
python draw.py
sha256sum -c freeze.sha256 > evidence/before.log
python mathcases.py input
python mathcases.py challenge
sha256sum Inputs.lean Execute.lean Challenge.lean comparator.json reference.json map.json >targets.sha256
lake build Inputs Probe >evidence/input.log 2>&1
lake env lean Execute.lean >run.log
python emit.py
python replay_adapter.py
python check.py >evidence/compare.log
lake build Answers >evidence/build.log 2>&1
python mathcases.py audit
lake env lean Audit.lean >evidence/axioms.log
sha256sum -c freeze.sha256 >evidence/after.log
sha256sum -c targets.sha256 >>evidence/after.log

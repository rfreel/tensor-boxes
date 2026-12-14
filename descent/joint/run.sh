#!/bin/bash
set -euo pipefail
export LEAN_PATH=.
sha256sum -c frozen
lean --version
lean -o Kernel.olean Kernel.lean
leanchecker Kernel
python3 joint.py train Train
lean -o Train.olean Train.lean
leanchecker Train
python3 sample.py > cases
python3 batch.py | tee records
sha256sum -c frozen

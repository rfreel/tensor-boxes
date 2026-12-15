#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
root=$(cd ../.. && pwd)
export PYTHONPATH="$root/core/quotient:$root/core/recursive"
timeout 120s python3 -B -s experiment.py

#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
sha256sum -c SHA256SUMS
python audit.py
python advance.py
cd Full
lake exe cache get Mathlib/Analysis/SpecialFunctions/Log/Basic.lean Mathlib/Analysis/Matrix/PosDef.lean Mathlib/Tactic.lean
cp ../Whole.lean ../Replay.lean .
lake env lean -o Whole.olean Whole.lean
lake env lean --run Replay.lean

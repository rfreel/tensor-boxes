#!/bin/bash
set -euo pipefail
export LEAN_PATH=.:${LEAN_PATH:-}
sha256sum -c freeze.sha256
python3 draw.py >inputs
python3 engine.py controls Controls
python3 engine.py inputs Blind
python3 auditor.py controls Controls >Checked.lean
python3 auditor.py inputs Blind >Bound.lean
lean --version
for m in Core Bridge Controls Link Checked Blind Bound; do
  timeout 180 lean -o "$m.olean" "$m.lean" >"$m.log" 2>&1 || { grep 'error' "$m.log" | head; exit 1; }
  if grep -E 'sorryAx|native_decide|ofReduceBool' "$m.log"; then exit 1; fi
  timeout 180 leanchecker "$m"
  echo "$m replay passed"
done
sha256sum -c freeze.sha256

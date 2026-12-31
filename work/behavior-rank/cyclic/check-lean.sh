#!/usr/bin/env bash
# Run inside an environment with Mathlib already on LEAN_PATH.
set -euo pipefail
cd "$(dirname "$0")"
d=$(mktemp -d)
trap 'rm -rf "$d"' EXIT
lean --version
timeout 120 lean -j 2 Cyclic.lean | tee "$d/log"
test "$(grep -Fc 'depends on axioms: [propext, Classical.choice, Quot.sound]' "$d/log")" = 7
if grep -Eq 'sorry|error:' "$d/log"; then exit 1; fi
# Give the divisibility theorem a false right side without changing the proof.
sed 's/↔ common m ss ∣ a := by$/↔ False := by/' Cyclic.lean > "$d/Bad.lean"
if timeout 120 lean -j 2 "$d/Bad.lean" > "$d/reject" 2>&1; then exit 1; fi
grep -q 'Bad.lean:.*error' "$d/reject"
echo "Rejected false recovery criterion"

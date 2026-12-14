#!/bin/bash
# Normal strict checks by default. An explicit local diagnostic cannot publish.
set -euo pipefail
cd "$(dirname "$0")/.."
id=${1:?target required}
mode=${2:-strict}
[[ "$id" =~ ^[a-z][a-z0-9_]{0,62}$ ]]
[[ "$mode" = strict || "$mode" = diagnostic ]]
out=$(mktemp -d)/receipts
echo "Diagnostic evidence in $out"
harness/gates.sh "$id" "$mode" "$out"

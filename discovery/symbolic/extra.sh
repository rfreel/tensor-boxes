#!/bin/bash
set -euo pipefail
d=$(mktemp -d)
cp *.lean lakefile.toml lake-manifest.json lean-toolchain isolated.sh "$d"
cp Extensions.txt "$d/Challenge.lean"
cp extensions.json "$d/comparator.json"
cd "$d"
printf '[[lean_lib]]\nname="Strength"\n' >>lakefile.toml
./isolated.sh comparator --paranoid

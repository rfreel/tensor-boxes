#!/bin/bash
set -euo pipefail
cd "$(dirname "$0")"
sha256sum -c freeze.sha256
sha256sum -c targets.sha256
sha256sum -c discovery.sha256
for i in 1 2; do
 d=$(mktemp -d)
 cp *.lean comparator.json lake-manifest.json lakefile.toml lean-toolchain isolated.sh "$d"
 (cd "$d"; ./isolated.sh comparator --paranoid) >evidence/pass$i.log 2>&1
 grep -F 'Your solution is okay!' evidence/pass$i.log
 test "$(grep -c 'kernel accepts the solution' evidence/pass$i.log)" = 6
done

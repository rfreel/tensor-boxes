#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
here=$PWD
out=${1:?supply a fresh absolute evidence directory}
[[ "$out" == /* ]]
mkdir "$out"
sha256sum -c freeze.sha256 > "$out/freeze.log"
python3 test.py | tee "$out/test.log"
sh run.sh replay example.jsonl "$out/replay" > "$out/replay.log"
d=$(mktemp -d)
trap 'rm -rf -- "$d"' EXIT
cp -r src build.py "$d/"
(cd "$d"; python3 -I build.py)
for pass in 1 2; do
  work="$d/$pass"
  mkdir "$work"
  cp Challenge.lean lean-toolchain lakefile.toml lake-manifest.json comparator.json "$d/Bundle.lean" "$work/"
  chmod 444 "$work"/{Bundle,Challenge}.lean
  log="$out/pass$pass.log"
  (cd "$work"; bash "$here/isolate.sh" lake comparator --paranoid) 2>&1 | tee "$log"
  grep -Fx 'challenge write probe EACCES' "$log"
  grep -Fx 'Your solution is okay!' "$log"
  for k in 'Lean paranoid' lean4lean nanoda con-leche con-ron 'Lean default'; do
    grep -Fx "$k kernel accepts the solution" "$log"
  done
done
python3 -I - "$out" <<'PY'
import json,sys,pathlib
p=pathlib.Path(sys.argv[1])
r=json.loads((p/'replay/receipt.json').read_text())
if r['diagnostic']!='PASS' or r['coverage']['checked']!=7 or r['coverage']['assigned']!=7:sys.exit('incomplete replay')
bad=[k for k,v in r['replays'].items() if v!=[True,True]]
if len(r['replays'])!=6 or bad:sys.exit('missing clean rejection '+str(bad))
print('Mechanical checks only. No publication authority.')
PY

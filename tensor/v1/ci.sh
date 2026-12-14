#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
here=$PWD
out=${1:?supply a fresh absolute evidence directory}
[[ "$out" == /* ]]
mkdir "$out"
sha256sum -c freeze.sha256 > "$out/freeze.log"
python3 test.py | tee "$out/test.log"
PATH="${REBUILT:?provide build-checkers.sh output}/bin:$PATH" sh run.sh replay example.jsonl "$out/replay" > "$out/replay.log"
d=$(mktemp -d)
trap 'rm -rf -- "$d"' EXIT
cp -r src build.py "$d/"
(cd "$d"; python3 -I build.py)
for pass in 1 2; do
  work="$d/$pass"
  mkdir "$work"
  cp reference_v2/Challenge.lean lean-toolchain lakefile.toml lake-manifest.json comparator.json "$d/Bundle.lean" "$work/"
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
# Bind the actual observations to the unchanged Lean policy. No review or
# custody can be inferred from a public CI job.
python3 -I - "$out" <<'PY'
import json,sys,pathlib,hashlib,os
p=pathlib.Path(sys.argv[1])
r=json.loads((p/'replay/receipt.json').read_text())
g=r['gates']
if set(g)!=set(json.loads(pathlib.Path('contract.json').read_text())['required']):sys.exit('gate drift')
for i in [1,2]:
 lines=(p/f'pass{i}.log').read_text().splitlines()
 if lines.count('challenge write probe EACCES')!=1 or lines.count('Your solution is okay!')!=1:sys.exit('probe or result count')
 g[f'comparator{i}']=True
g['isolated']=True
if {k for k,v in g.items() if v is not True}!={'independent','custody'}:sys.exit('incomplete gates')
record=dict(gates=g,revision=os.environ.get('GITHUB_SHA'),run=os.environ.get('GITHUB_RUN_ID'),attempt=os.environ.get('GITHUB_RUN_ATTEMPT'),promotion='UNKNOWN',contract=r['contract'],export=r['export'],evidence={f.name:hashlib.sha256(f.read_bytes()).hexdigest() for f in [p/'pass1.log',p/'pass2.log',p/'replay/receipt.json']})
(p/'mechanical.json').write_text(json.dumps(record,sort_keys=True,indent=2)+'\n')
print(json.dumps(record,sort_keys=True))
(p/'Mechanical.lean').write_text('import Bundle\nopen Gate\ndef seen : Check → Bool\n'+''.join(f'  | .{k} => {str(v).lower()}\n' for k,v in g.items())+'example : eligible seen = false := by decide\n')
PY
cp "$out/Mechanical.lean" "$d/2/"
(cd "$d/2"; bash "$here/isolate.sh" lake build Bundle; bash "$here/isolate.sh" lake env lean Mechanical.lean)

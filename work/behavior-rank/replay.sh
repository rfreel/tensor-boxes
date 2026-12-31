#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
root=$(cd ../.. && pwd)
d=$(mktemp -d)
trap 'rm -rf "$d"' EXIT
cp -r "$root"/tensor/v1/{src,build.py,Goals.lean,nano.json,extras,replay.py} "$d/"
cp "$root"/core/lean/{Spec,Solution}.lean Behavior.lean "$d/"
cd "$d"
python3 -I build.py
export LEAN_PATH=.
for mod in Bundle Goals Spec Solution Behavior; do
    lean -o "$mod.olean" "$mod.lean"
done
export PATH="${REBUILT:?provide the pinned checker directory}/bin:$PATH"
read -ra extras <extras
names=(BehaviorRank.{fromProbes,rotationB,lowerBound,orbitB,singleB,pairB,pairLower})
leanexport Behavior -- "${names[@]}" "${extras[@]}" > theorem.ndjson
sha256sum theorem.ndjson
python3 - "${names[@]}" <<'PY'
import json
from pathlib import Path
import sys
from replay import replay, cmds

data = Path("theorem.ndjson").read_bytes()
names, found = {0: ""}, set()
for line in data.splitlines():
    obj = json.loads(line)
    if "in" in obj and "str" in obj:
        item = obj["str"]
        names[obj["in"]] = (names.get(item["pre"], "?") + "." + item["str"]).strip(".")
    if "thm" in obj:
        found.add(names.get(obj["thm"]["name"]))
if not set(sys.argv[1:]) <= found or b"sorryAx" in data:
    raise SystemExit("missing theorem or admission")
results = replay(Path.cwd())
print(results)
if len(results)!=6 or set(results)!=set(cmds) or any(r!=(True,True) for r in results.values()):
    for f in sorted(Path.cwd().glob('*.log')):
        print(f.name, f.read_text()[-360:])
    raise SystemExit("incomplete checker evidence")
PY

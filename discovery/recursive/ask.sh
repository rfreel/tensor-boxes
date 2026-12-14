#!/bin/bash
# Run a supported, trusted YAML or JSON model in a fresh workspace.
set -euo pipefail
model=$(realpath "${1:?provide a trusted single-start YAML or JSON file}")
cd "$(dirname "$0")"
d=$(mktemp -d)
echo "Output directory $d"
cp -R *.lean *.sh *.py *.toml lake-manifest.json Core.txt protocol.md freeze.sha256 lean-toolchain src "$d/"
cd "$d"
mkdir evidence
rm -f Inputs.lean Answers.lean Challenge.lean Execute.lean Audit.lean
export PYTHONPATH="$PWD/src"
sha256sum -c freeze.sha256 >/dev/null
cp "$model" "query.${model##*.}"
python - "query.${model##*.}" <<'PY'
import sys
from bridge import generate
from Oracle import make
generate(sys.argv[1:])
make(sys.argv[1:])
PY
sha256sum Inputs.lean Execute.lean Challenge.lean comparator.json reference.json map.json > targets.sha256
lake build Probe Inputs
lake env lean Execute.lean >run.log
python emit.py
python check.py >evidence/compare.log
python replay_adapter.py
lake build Answers
python - <<'PY'
import json
from pathlib import Path
names=json.loads(Path('comparator.json').read_text())['theorem_names']+['M0.auxiliary','M0.exactRows']
Path('Audit.lean').write_text('import Answers\n'+''.join(f'#print axioms {x}\n' for x in names))
PY
lake env lean Audit.lean >evidence/axioms.log
bash export.sh >evidence/export.log
case "${2:-stock}" in
  outer) ./isolated.sh comparator --paranoid ;;
  stock) lake comparator --paranoid ;;
  *) exit 2 ;;
esac >evidence/comparator.log 2>&1
sha256sum -c targets.sha256
python - <<'PY'
import json
from emit import readout
m=json.load(open('map.json'))[0]
for (name,kind),(yes,w) in zip(m['claims'],readout()[0]['answers'],strict=True):
 print(name,'proved' if yes!=(kind=='reachability') else 'refuted','' if yes else w)
print('Excluded',json.load(open('reference.json'))[0]['excluded'])
PY

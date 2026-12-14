#!/bin/bash
# Use only trusted polynomial inputs. The full pipeline expects goals and
# ambient counterpoints. With just laws.json it produces invariants alone.
set -euo pipefail
source_dir=$(realpath "${1:?pass a directory containing laws.json}")
cd "$(dirname "$0")"
d=$(mktemp -d)
echo "Generated project: $d"
sha256sum -c freeze.sha256 >/dev/null
cp $(cut -d' ' -f3 freeze.sha256) freeze.sha256 "$d"
cd "$d"
mkdir evidence
cp "$source_dir"/laws.json .
python render.py inputs
if [[ -f "$source_dir/goals.json" ]]; then
 cp "$source_dir"/{goals.json,outside.json} .
 python render.py goals
 python challenge.py
 sha256sum laws.json goals.json outside.json Inputs.lean Goals.lean comparator.json Challenge.lean >targets.sha256
fi
./closed.sh | tee evidence/search.log
sha256sum certs.json Invariants.lean Guesses.lean >discovery.sha256
lake build Invariants
if [[ -f goals.json ]]; then
 python render.py finish
 lake build Answers
 lake env lean Audit.lean >evidence/axioms.log
 ./export.sh
 ./verify.sh
fi
sha256sum -c freeze.sha256 >/dev/null

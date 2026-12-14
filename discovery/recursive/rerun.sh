#!/bin/bash
# Replay in fresh directories. The recorded evidence stays untouched.
set -euo pipefail
cd "$(dirname "$0")"
if test -f contents.sha256; then sha256sum -c contents.sha256 >/dev/null; fi
for dir in . Supplement Math; do
 (
 cd "$dir"
 sha256sum -c freeze.sha256 >/dev/null
 sha256sum -c targets.sha256 >/dev/null
 d=$(mktemp -d)
 cp -R *.lean *.sh *.py *.toml *.json *.txt *.md *.sha256 lean-toolchain src "$d/"
 if test -d examples; then cp -R examples "$d/"; fi
 mkdir "$d/evidence"
 (
   cd "$d"
   case "$dir" in
     .) bash batch.sh; python replay_adapter.py ;;
     Supplement) bash split.sh; python replay_adapter.py ;;
     Math) bash math.sh ;;
   esac
   lake build Answers
   lake env lean Audit.lean >evidence/final.log
   case "${1:-core}" in
     full) bash verify.sh ;;
     stock) lake comparator --paranoid ;;
     core) ;;
     *) exit 1 ;;
   esac
 )
 for f in Challenge.lean Inputs.lean Answers.lean Execute.lean comparator.json map.json reference.json run.log original.txt; do cmp "$f" "$d/$f"; done
 cmp evidence/axioms.log "$d/evidence/final.log"
 leanchecker --silent --from-export solution.ndjson
 echo "$dir reproduced"
 )
done
lake build Engine
lake env lean Attacks.lean
python summary.py

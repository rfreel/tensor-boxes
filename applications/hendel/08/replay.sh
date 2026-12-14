#!/bin/bash
set -euo pipefail
cd "$(dirname "$0")"
sha256sum -c contents.sha256
for dir in . exact windows; do
  (cd "$dir"; sha256sum -c target.sha256; lake comparator --paranoid)
done
(cd windows; lake build WindowProof; lake env lean FinalAudit.lean; leanchecker --silent --from-export theorem.ndjson)
for i in 1 2; do
  python3 experiment.py "$(head -1 evidence/test$i.log | cut -d' ' -f2)"
done

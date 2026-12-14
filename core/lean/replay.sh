#!/bin/bash
set -euo pipefail
cd "$(dirname "$0")"
sha256sum -c contents.sha256
sha256sum -c target.sha256
(cd tensor && sha256sum -c target.sha256)
cmp Spec.lean tensor/Spec.lean
cmp Solution.lean tensor/Solution.lean
lake comparator --paranoid
(cd tensor && lake comparator --paranoid)
./test.sh
lake env lean Example.lean
(cd tensor && lake build TensorSolution && lake env lean AuditTensor.lean && lake env leanchecker TensorSpec && lake env leanchecker TensorSolution)
leanchecker --silent --from-export tensor/solution.ndjson

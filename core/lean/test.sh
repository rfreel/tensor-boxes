#!/bin/bash
set -euo pipefail
cd "$(dirname "$0")"
sha256sum -c target.sha256
if grep -En '\b(sorry|admit|axiom|native_decide|unsafe)\b' Spec.lean Solution.lean; then exit 1; fi
lake build Solution
lake env lean Audit.lean
lake env leanchecker Spec
lake env leanchecker Solution
echo 'kernel replay passed'

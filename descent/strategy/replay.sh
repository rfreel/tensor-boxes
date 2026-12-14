#!/bin/bash
set -euo pipefail
export LEAN_PATH=.
sha256sum -c freeze
lean -o Five.olean Five.lean
leanchecker Five
echo 'Five replayed'

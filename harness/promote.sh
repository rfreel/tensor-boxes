#!/bin/bash
set -euo pipefail
test "$#" = 1 || { echo 'usage: harness/promote.sh ID' >&2; exit 2; }
cd "$(dirname "$0")/.."
exec env -i HOME="$HOME" PATH="$PATH" LANG=C.UTF-8 python3 -I -c 'import sys;sys.path.insert(0,"harness");import promote;promote.run(sys.argv[1])' "$1"

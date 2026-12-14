#!/bin/bash
# From a disposable project. Only the strict path may be used by promote.sh.
set -euo pipefail
h=$(cd "$(dirname "$0")" && pwd)
mode=$1
shift
case "$mode" in
 strict) exec "$h/isolated.sh" lake comparator --paranoid "$@" ;;
 diagnostic) exec "$h/isolated.sh" lake comparator --paranoid "$@" --inadvisably-no-sandbox ;;
 *) exit 2 ;;
esac

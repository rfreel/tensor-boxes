#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
d=$(mktemp -d)
trap 'rm -rf "$d"' EXIT
cc=(gcc -std=c11 -Wall -Wextra -Werror -O3 -march=native)
"${cc[@]}" -shared -fPIC cyclic.c -o "$d/libcyclic.so"
PYTHONPATH=.. timeout 120 python3 -B test_rotation.py "$d/libcyclic.so" >&2
"${cc[@]}" cyclic.c bench.c -o "$d/bench"
timeout 120 "$d/bench"

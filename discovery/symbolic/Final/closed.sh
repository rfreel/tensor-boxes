#!/bin/bash
set -euo pipefail
here="$PWD"
out=$(mktemp -d)
bin="$(python -c 'import sys;print(sys.executable)')"
lib="$(python -c 'import sys;print(sys.prefix)')"
unshare -Urn bwrap --unshare-pid --unshare-ipc --unshare-uts --die-with-parent --new-session \
  --ro-bind /usr /usr --ro-bind "$lib" "$lib" --symlink usr/bin /bin --symlink usr/lib /lib --symlink usr/lib64 /lib64 \
  --tmpfs /tmp --dev /dev --proc /proc --ro-bind "$here/frame.py" /frame.py --ro-bind "$here/synth.py" /synth.py --ro-bind "$here/render.py" /render.py \
  --bind "$out" /work --ro-bind "$here/laws.json" /work/laws.json --chdir /work --clearenv --setenv HOME /tmp \
  --setenv PATH /usr/bin:/bin -- /bin/sh -ec '
    ls / /work
    test ! -f /work/goals.json
    "$1" -IB /synth.py
    "$1" -IB /render.py emit
    "$1" -B /frame.py' sh "$bin"
cp "$out"/{certs.json,Guesses.lean,Invariants.lean,direct.txt} .

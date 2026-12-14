#!/bin/bash
# For the local audited project only. Run from a clean extracted project on Linux.
set -euo pipefail
tool="$(lean --print-prefix)"
mkdir -p .lake
exec unshare -Urn bwrap --unshare-pid --unshare-ipc --unshare-uts --die-with-parent --new-session \
  --ro-bind /usr /usr --ro-bind /etc /etc --ro-bind "$(command -v git)" /opt/bin/git --symlink usr/bin /bin --symlink usr/lib /lib --symlink usr/lib64 /lib64 \
  --dir /home --dir /root --dir /run/user --tmpfs /tmp --dev /dev --proc /proc \
  --ro-bind "$tool" /opt/lean --ro-bind "$PWD" /proof --bind "$PWD/.lake" /proof/.lake \
  --chdir /proof --clearenv --setenv HOME /tmp --setenv PATH /opt/lean/bin:/opt/bin:/usr/bin:/bin \
  -- sh -ec 'cat /proc/net/dev; git --version; lean --version; exec lake "$@" --inadvisably-no-sandbox' sh "$@"

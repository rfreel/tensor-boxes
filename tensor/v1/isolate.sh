#!/bin/bash
# Run in a disposable, prepared Lean-only directory, never a repository root.
set -euo pipefail
test -f lakefile.toml
test -f Challenge.lean
mkdir -p .lake
prefix=$(lean --print-prefix)
exec unshare -Urn bwrap --unshare-user --uid 1000 --gid 1000 --unshare-pid --unshare-ipc --unshare-uts --new-session --die-with-parent \
 --ro-bind /usr /usr --ro-bind /etc /etc --ro-bind "$(command -v git)" /opt/bin/git \
 --symlink usr/bin /bin --symlink usr/lib /lib --symlink usr/lib64 /lib64 \
 --dir /var --dir /home --dir /root --dir /run/user --tmpfs /tmp --dev /dev --proc /proc \
 --ro-bind "$prefix" /opt/lean --ro-bind "$PWD" /proof --bind "$PWD/.lake" /proof/.lake \
 --cap-drop ALL --chdir /proof --clearenv --setenv HOME /tmp \
 --setenv PATH /opt/lean/bin:/opt/bin:/usr/bin:/bin \
 -- sh -ec '
 /usr/bin/python3 -I - <<"PY"
import errno,os
p="/proof/Challenge.lean"
with open(p,"rb") as f:
 if not f.read(1):raise SystemExit("empty challenge")
if not os.statvfs(p).f_flag & os.ST_RDONLY:raise SystemExit("not read-only")
try:
 fd=os.open(p,os.O_WRONLY)
except OSError as e:
 print("challenge write probe",errno.errorcode[e.errno],flush=True)
 if e.errno!=errno.EACCES:raise
else:
 os.close(fd)
 raise SystemExit("unexpected write access")
PY
 exec "$@"
' sh "$@"

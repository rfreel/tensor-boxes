#!/bin/sh
set -eu
cd "$(dirname "$0")"
# This bootstrap belongs in a reviewer-controlled image, outside the submission.
digest=b95fc46072db4fd2527dc0f7c39c3363d6c888a8e7dbd5764285ad355fd13aa0
python3 -I - "$digest" <<'PY'
import hashlib,sys,json,pathlib
raw=pathlib.Path('contract.json').read_bytes()
if hashlib.sha256(raw).hexdigest()!=sys.argv[1]:sys.exit("changed contract")
for name,digest in json.loads(raw)['files'].items():
 p=pathlib.Path(name)
 if p.is_symlink() or hashlib.sha256(p.read_bytes()).hexdigest()!=digest:sys.exit('changed '+name)
PY
# Isolated interpreter. The only project import comes from the verified directory.
exec python3 -I - "$@" <<'PY'
import sys,runpy
sys.path.insert(0,'.')
if len(sys.argv)!=4:sys.exit("usage: sh run.sh replay|promote INPUT NEW_OUTPUT_DIRECTORY")
sys.argv.insert(2,'b95fc46072db4fd2527dc0f7c39c3363d6c888a8e7dbd5764285ad355fd13aa0')
runpy.run_path('verify.py',run_name='__main__')
PY

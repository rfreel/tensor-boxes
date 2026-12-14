"""Generate an integrity ledger after execution. No timestamp authority."""
from pathlib import Path
from hashlib import sha256
import json

def digest(x):return sha256(x).hexdigest()
prev='0'*64
with open('ledger.jsonl','w') as out:
 for root in [Path('.'),Path('Fresh'),Path('Final')]:
    for path in ['freeze.sha256','seed.txt','targets.sha256','evidence/search.log','discovery.sha256','evidence/induction.log','evidence/build.log','evidence/axioms.log','evidence/pass1.log','evidence/pass2.log','evidence/export.log','evidence/independent.log','evidence/rank.log','evidence/negative.log','evidence/extra.log','evidence/replay.log']:
        f=root/path
        if f.exists():
            rec=json.dumps(dict(previous=prev,path=str(f),sha256=digest(f.read_bytes())),sort_keys=True,separators=(',',':'))
            print(rec,file=out)
            prev=digest(rec.encode())
print(prev)

import json,hashlib
from pathlib import Path
from filter import classes,D
def key(x):
 return hashlib.sha256((Path('seed.txt').read_text()+x).encode()).hexdigest()
data=json.loads(Path('oeis.json').read_text())
pools={c:[] for c in data}
for i,s in D.items():
 for c in set(classes(s)) & data.keys():pools[c].append(i)
for c in pools:
 pools[c].sort(key=key)
 assert pools[c][:4]==data[c]
 print(c,len(pools[c]),data[c])
Path('evidence/eligible.json').write_text(json.dumps(pools))
Path('evidence/sources.json').write_text(json.dumps({i:hashlib.sha256(D[i].encode()).hexdigest() for group in data.values() for i in group},indent=2))

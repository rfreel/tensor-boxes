import json,sys
from pathlib import Path
from tables import tables
import functools
import sympy
from tempfile import TemporaryDirectory
import os
sympy.factorint=functools.lru_cache(None)(sympy.factorint)
rows=json.loads(Path('new.json').read_text())
base=Path.cwd()
with TemporaryDirectory() as work:
 os.chdir(work)
 sys.argv=['solve.py']
 from solve import grow
 os.chdir(base)
data=[]
for r in next(tables('evidence/source.html'))[1:]:
 b=int(r[0])
 if b not in [v[0] for v in rows]:continue
 rem=list(map(int,r[4].split(' (')[0].split(', ')))
 print(b,len(rem))
 for k in rem:
  c=grow(b,k)
  data.append(c)
  if not c['gaps'] or 'root' in c:print('candidate',b,k)
Path('evidence/extra.json').write_text(json.dumps(data))
print(len(data),sum('stride' in r for r in data))

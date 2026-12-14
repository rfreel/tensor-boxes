import json,copy,subprocess
from pathlib import Path
from joint import emit
z=json.load(open('F300.input'))
original=json.load(open('F300.json'))
for key in ['pi','colors','edges','labels','moves']:
    c=copy.deepcopy(original)
    if key=='pi':c[key][0]=1
    if key=='colors':c[key][0][0]=1
    if key=='edges':c[key]=[0]*len(c[key])
    if key=='labels':c[key]=[0]*len(c[key])
    if key=='moves':c[key]=[0]*len(c[key])
    assert c!=original
    p=Path('Mutation.lean')
    p.write_text(emit(z,c))
    r=subprocess.run(['lean',str(p)],capture_output=True,text=True,timeout=100)
    assert r.returncode!=0 and 'is false' in r.stdout and 'unknown module' not in r.stdout,r.stdout[:300]
    print(key,'rejected')
    p.unlink()

import subprocess,json,copy,hashlib
from pathlib import Path
from synth import positive
def reject(src,desc):
    Path('Bad.lean').write_text(src)
    p=subprocess.run(['lean','Bad.lean'],capture_output=True,text=True,timeout=90)
    assert p.returncode and 'error:' in p.stdout and ('is false' in p.stdout or 'omega could not prove' in p.stdout or 'Type mismatch' in p.stdout),p.stdout[:380]
    print(desc,hashlib.sha256(src.encode()).hexdigest(),next(x for x in p.stdout.splitlines() if 'error:' in x))
    Path('Bad.lean').unlink()
z=json.load(open('T111.input'));c=json.load(open('T111.json'))
for name,value in [('rank',[0,0]),('y',[0,1,0,3]),('x',[1,0,1,4]),('sample',[3,0]),('wait',[0]*16),('next',[0]*5),('pull',[[0]*5]*4)]:
    bad=copy.deepcopy(c);bad[name]=value
    assert bad!=c
    reject(positive(z,bad),name)
reject(Path('A111.lean').read_text().replace('% 5','% 4'),'changed theorem modulus')

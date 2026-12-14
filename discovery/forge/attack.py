from pathlib import Path
import subprocess,json,re
def check(name,source,needle):
    path=Path(name+'.lean')
    path.write_text(source)
    p=subprocess.run(['lean',str(path)],timeout=120,stdout=subprocess.PIPE,stderr=subprocess.STDOUT,text=True)
    Path(name+'.txt').write_text(p.stdout)
    assert p.returncode>0 and 'error' in p.stdout and needle in p.stdout and 'unknown module' not in p.stdout
    print(name,'rejected',next(t for t in p.stdout.splitlines() if 'error' in t))
    path.unlink()
a=Path('Controls.lean').read_text()
b=a.replace('1*a i+1*a j+1=', '1*a i+1*a j+3=')
c=a.replace('5*a n+0=3*2^n+7','5*a n+0=3*2^n+8')
assert a!=b and a!=c
check('Offset',b,'omega')
check('Phase',c,'false')
z=Path('Checked.lean').read_text()
check('SwapTarget',z.replace('% 3 = 1','% 3 = 2'),'mismatch')
data=json.loads(Path('Controls.json').read_text())
data[0][1][1]+=1
Path('Fake.json').write_text(json.dumps(data))
p=subprocess.run(['python3','auditor.py','controls','Fake'],capture_output=True,text=True)
assert p.returncode and 'AssertionError' in p.stderr
print('mismatched input rejected')
Path('Fake.json').unlink()

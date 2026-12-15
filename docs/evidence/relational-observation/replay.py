from pathlib import Path
from hashlib import sha256
import re
p=Path('AcidRain.lean')
s=p.read_text()
assert s.split('/-! ## XIX.')[0].replace('AcidRain.lean','SelfDiscovery.lean')==Path('history/SelfDiscovery.lean').read_text().split('/- Boundary.')[0]
assert not re.search(r'\b(sorry|admit|axiom|unsafe|opaque|native_decide)\b',s)
ts=[]
for l in s.splitlines():
 if l.startswith('namespace '): ns=l.split()[1]
 if l.startswith('theorem '): ts.append(ns+'.'+l.split()[1])
import tempfile,subprocess
d=Path(tempfile.mkdtemp())
(d/'audit.lean').write_text(s+'\n'+'\n'.join('#print axioms '+t for t in ts)+'''
open StreamRain Discovery ExampleRun
#eval histories states 2 _ StreamRain.cons
#eval histories states 2 _ (StreamRain.first StreamRain.separates)
#eval histories states 2 _ (StreamRain.number StreamRain.separates)
#eval (List.range 6).map (hit table states 1 2)
#eval (List.range 6).map (fun n => histories states n Nat (StreamRain.number StreamRain.separates))
''')
print(len(ts),len(ts)-294,sha256(s.encode()).hexdigest())
output=subprocess.check_output(['lean','-j1','-DwarningAsError=true',str(d/'audit.lean')],text=True)
assert output==Path('checks/lean.log').read_text()
print('Lean transcript reproduced')

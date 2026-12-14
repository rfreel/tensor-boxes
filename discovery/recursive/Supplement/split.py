"""Independent input partition for all unsupported multi-start specifications."""
import sys
import json
from pathlib import Path
import yaml
from cases import suite
from bridge import generate
from Oracle import make
from prooftrail.model.parser import load_specification
from prooftrail.verification.engine import verify

def branches():
    todo=[]
    for path in suite():
        if not isinstance(path,str):
            continue
        source=load_specification(path)
        init=source.system.initial_states()
        if len(init)==1:
            continue
        parts=[]
        for j,s in enumerate(init):
            d=yaml.safe_load(Path(path).read_text())
            for k,v in d['model']['variables'].items():
                v['initial']=s[k]
            dest=path+f'.{j}.json'
            Path(dest).write_text(json.dumps(d,indent=2))
            assert load_specification(dest).system.initial_states()==[s]
            parts.append(dest)
        todo.append((path,parts))
    return todo

if __name__=='__main__':
    groups=branches()
    cases=[p for _,l in groups for p in l]
    if sys.argv[1]=='input': generate(cases)
    elif sys.argv[1]=='challenge':
        make(cases)
        ref={r['path']:r for r in json.loads(Path('reference.json').read_text())}
        for path,parts in groups:
            s=load_specification(path)
            ps=[p for p in s.properties if p.kind in ('invariant','reachability','deadlock_free')]
            for j,(p,v) in enumerate(zip(ps,verify(s.system,ps).results,strict=True)):
                b=all(ref[part]['truth'][j] for part in parts)
                assert v.status.value in ('HOLDS','VIOLATED')
                assert (v.status.value=='HOLDS')==(b!=(p.kind=='reachability'))
                print(path,p.id,v.status.value,parts)
    elif sys.argv[1]=='audit':
        names=json.loads(Path('comparator.json').read_text())['theorem_names']
        for i in range(len(cases)):
            names.extend(f'M{i}.{n}' for n in ('auxiliary','exactRows'))
        Path('Audit.lean').write_text('import Answers\n'+''.join(f'#print axioms {n}\n' for n in names))

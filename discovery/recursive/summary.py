"""Independently recalculate mathematical transitions, truth values and aggregate results."""
import json
import csv
import os
import hashlib
from collections import Counter
from pathlib import Path
from check import decode, validate
from emit import readout

def mathematics(i,rows):
    d=json.loads(Path(f'input{i}.json').read_text())
    variables=d['model']['variables']
    start=tuple(v['initial'] for v in variables.values())
    if i in (0,1):
        m=variables['x']['max']+1
        k=variables['t']['max']+1
        def step(x,y,t):
            return [(y,(x+y)%m,(t+1)%k)],[bool(x or y),bool(x or not t),bool(x or y!=1 or not t)]
    elif i in (2,3):
        m=variables['x']['max']+1
        shift=int(d['model']['transitions'][0]['updates']['x'].split('+')[1].split(')')[0])
        avoid=int(d['properties'][2]['expression'].split()[-1])
        def step(x,y):
            return [((x+shift)%m,(y+shift)%m),(m-1-x,m-1-y)],[x!=y,x<y,x!=avoid,(y-x)%m==start[1]]
    else:
        def step(x,y,z):
            a=(x,y,z)
            return [tuple(v if v<2 else v for v in a) if a[j]<2 else tuple(c+1-3*(j==t) for t,c in enumerate(a)) for j in range(3)],[sum(a)==sum(start),x>0,len(set(a))!=1,max(a)>=2]
    seen={}
    todo=[start]
    while todo:
        a=todo.pop()
        if a in seen: continue
        b,v=step(*a)
        seen[a]=(b,v)
        todo.extend(b)
    assert seen=={tuple(a):([tuple(q) for q in b],v) for a,b,v in rows}

root=Path.cwd()
tally=Counter()
records=[]
for directory in ['.','Supplement','Math']:
    os.chdir(root/directory)
    ref=json.loads(Path('reference.json').read_text())
    data=json.loads(Path('map.json').read_text())
    logs=readout()
    validate(ref,logs)
    for i,(m,r,l) in enumerate(zip(data,ref,logs,strict=True)):
        if directory=='Math': mathematics(i,r['graph'])
        group='tensor' if isinstance(m['input'],int) else directory
        tally[group,'states']+=len(r['graph'])
        tally[group,'instances']+=1
        tally[group,'edges']+=sum(len(v[1]) for v in r['graph'])
        tally[group,'synthesized']+=len(decode(l['facts']))
        tally[group,'empty']+=int(not decode(l['facts']))
        tally[group,'excluded']+=len(r['excluded'])
        for j,((label,kind),(yes,w)) in enumerate(zip(m['claims'],l['answers'],strict=True)):
            b=yes!=(kind=='reachability')
            tally[group,'proved' if b else 'refuted']+=1
            tally[group,'claims']+=1
            records.append([group,f'M{i}.claim{j}',m['input'],label,kind,'proved' if b else 'refuted', '' if yes else w,len(r['graph']),len(decode(l['facts']))])
    for f in ['evidence/pass1.log','evidence/pass2.log']:
        txt=Path(f).read_text()
        for x in ['Lean default','Lean paranoid','nanoda','lean4lean','con-leche','con-ron']:
            assert x+' kernel accepts the solution' in txt
        assert 'Your solution is okay!' in txt
    assert hashlib.sha256(Path('solution.ndjson').read_bytes()).hexdigest() in Path('evidence/export.log').read_text()
    print(directory,'challenge declarations',len(json.loads(Path('comparator.json').read_text())['theorem_names']))
    for group in sorted({g for g,k in tally}):
        if group in (directory,'tensor') and (group!='tensor' or directory=='.'):
            print(group,{k:v for (g,k),v in tally.items() if g==group})
os.chdir(root)
with open('results.csv','w') as f:
    w=csv.writer(f)
    w.writerow(['suite','theorem','input','property','kind','outcome','action witness','reachable states','auxiliary clauses'])
    w.writerows(records)
print('total obligations',len(records),Counter(r[5] for r in records))
print('single start + tensor + math',Counter(r[5] for r in records if r[0]!='Supplement'))
print('independent math graph replay passed')

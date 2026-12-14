from pathlib import Path
from itertools import permutations,product
import collections,json,re,csv,hashlib
def J(f):return json.loads(Path(f).read_text())
assert __debug__
squares=J('latin.json')
# Enumerate column tuples independently. Last column follows from the missing row symbols.
def key(d):return tuple(tuple(col) for col in d)
items=set()
U=set(range(5))
P=list(permutations(range(5)))
for a,b,c in product(*[[t for t in P if t[0]==i] for i in (1,2,3)]):
    partial=(tuple(range(5)),a,b,c)
    if any(len(set(row))<4 for row in zip(*partial)):continue
    d=tuple(next(iter(U-set(row))) for row in zip(*partial))
    if set(d)==U:items.add(partial+(d,))
assert items==set(key(z['rules'][0]) for z in squares)==set(key(x) for x in J('Switch.input')['rules'])
assert len(items)==len(squares)==56
print('All reduced order-five Latin squares present exactly once:',len(items))
for mod in ('Switch','SwitchBind'):assert mod+' replayed' in Path(mod+'.log').read_text()
with open('scores.csv','w') as f:
    w=csv.writer(f)
    w.writerow(['suite','module','source','method','detail','scale','witness'])
    for file,base in [('walnut',10),('latin',100),('other',50)]:
        tasks=J(file+'.json')
        scores=list(map(json.loads,open(file+'.log')))
        assert len(tasks)==len(scores)
        for idx,(task,r) in enumerate(zip(tasks,scores),base):
            name,src,mode=r[:3]
            assert name=='E'+str(idx) and src==task['group'] and J(name+'.input')==task
            if mode!='unknown':
                for mod in [name,'V'+str(idx)]:
                    assert Path(mod+'.replaylog').exists()
                    text=Path(mod+'.leanlog').read_text()
                    assert 'axioms' in text and not any(t in text for t in ('sorryAx','error:','ofReduceBool'))
            w.writerow([file]+r[:6]+['']*(6-len(r)))
        print(file,len(scores),collections.Counter(r[2] for r in scores))
for path in Path('.').glob('*.lean'):
    assert not re.search(r'\b(sorry|native_decide|axiom|admit)\b',path.read_text()),path
assert len(Path('attacks.log').read_text().splitlines())==8
for i in [101,103,106,107,111]:
    assert f'A{i} replayed' in Path('training.log').read_text()
    c=J(f'T{i}.json')
    print(i,c['width'],c['bound'],c['rank'],c['sample'],c['tested'])

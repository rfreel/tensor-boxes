from pathlib import Path
from collections import Counter
import json,ast,re,csv,hashlib
from stress import stats
from audit import inspect,attach
from joint import emit
assert __debug__
def read(n):return Path(n).read_text()
assert hashlib.sha256(Path('frozen').read_bytes()).hexdigest()=='d214740ce924463dbd6acdb22b21b168688f6046fa103d4e3d9654343f99b790'
assert 'replayed' in read('necessity.log')
assert len(read('mutations').splitlines())==5
refutes={i:(rc,n,p) for name in ['negatives','more.log'] for i,rc,n,p in map(ast.literal_eval,read(name).splitlines())}
def check(name,th):
    t=read(name+'.log')
    assert 'error' not in t and 'sorryAx' not in t and 'ofReduce' not in t and 'native_decide' not in t
    assert f"'{th}' depends on axioms: [propext, Quot.sound]" in t
    assert Path(name+'.replay').exists()
def key(z):
    # Canonicalize by traversal of reachable outputs, with both possible rule orders.
    # Compare actions on the roots after observation-equivalence minimization.
    from joint import refine
    pi,d=refine(z['obs'],z['rules'])
    def one(rules):
        todo=[0];output=[]
        for x in todo:
            row=[z['obs'][pi.index(x)]]
            for rr in rules:
                for ds in rr:
                    y=ds[x]
                    if y not in todo:todo.append(y)
                    row.append(todo.index(y))
            output.append(tuple(row))
        return tuple(output)
    return min(one(d),one(d[::-1]))
with open('scores.csv','w') as f:
 w=csv.writer(f)
 w.writerow(['suite','id','group','frozen','with_checked_witness','distinct_depth5','raw','quotient','reachable_raw','reachable_quotient','colorings','distinct_reachable_partitions','start','period'])
 for file,num in [('records',24),('extra.log',13),('extra.log',4),('stress.log',16),('cross.log',16)]:
    rows=list(map(json.loads,read(file).splitlines()))
    if file in ['cross.log','stress.log']:rows=[x[0] for x in rows]
    if file=='extra.log':rows=[x for x in rows if (x[0]<113)==(num==13)]
    assert len(rows)==num
    counts=Counter();keys=set();pkeys=set()
    for i,g,status,numw,*_ in rows:
        z=json.loads(read(f'F{i}.input'))
        c=json.loads(read(f'F{i}.json'))
        k=key(z)
        keys.add(k)
        obs,h=inspect(z,c)
        assert obs==numw
        dims=['']*5;n=p=''
        if status=='pass':
            check('F'+str(i),'globalSafety')
            check('B'+str(i),'attached')
            assert emit(z,c)==read(f'F{i}.lean') and attach(z,f'F{i}')==read(f'B{i}.lean')
            rr,rq,nc,nd=stats(i,z)
            dims=[max(c['pi'])+1,rr,rq,len(c['colors']),nc]
            if i>=300:assert dims==[5,10,5,2,2] and nd==2
            outcome='safe'
            pkeys.add(k)
        elif h:
            check('N'+str(i),'failure')
            assert refutes[i]==(0,h[1],h[2])
            assert attach(z,'Kernel').split('theorem attached')[0].split('def ruleB')[1] in read(f'N{i}.lean')
            outcome='refuted';n,p=h[1:]
        else:outcome='unknown'
        counts[outcome]+=1
        w.writerow([file,i,g,status,outcome,numw,len(z['obs']),*dims,n,p])
    print(file,num,counts,'canonical tables',len(keys),'safe canonical',len(pkeys))

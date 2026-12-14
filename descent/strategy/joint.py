from itertools import product
from pathlib import Path
import json,sys
from recurrence import compile_all

def canon(xs):
    d={}
    return tuple(d.setdefault(x,len(d)) for x in xs)

def parts(n):
    if not n:
        yield ()
    else:
        for x in parts(n-1):
            for j in range(max(x,default=-1)+2):
                yield x+(j,)

def refine(obs,raw):
    p=canon(obs)
    while True:
        q=canon((p[x],tuple(p[d[x]] for r in raw for d in r)) for x in range(len(p)))
        if q==p:break
        p=q
    reps=[p.index(i) for i in range(max(p)+1)]
    return p,[[[p[d[x]] for x in reps] for d in r] for r in raw]

def edges(c,r):
    n=len(c)
    a=[[c[x] for x in d] for d in r]
    return [set(zip(x,y)) for x,y in zip(a,a[1:])] + [set(product(a[-1],a[0]))]

def obstruction(e,m):
    # Find a separating potential on the product of phase and observed color.
    b=len(e)
    labels=[[0]*(m*b)]
    for t in range(1,b):
        p=list(range(b*m))
        def find(x):
            while p[x]!=x:x=p[x]
            return x
        for i in range(b):
            for x,y in sorted(e[i]&e[(i+t)%b]):
                p[find(i*m+x)]=find(((i+1)%b)*m+y)
        if any(find(i*m+x)==find(((i+t)%b)*m+x) for i in range(b) for x in range(m)):return None
        labels.append(canon(find(u) for u in range(b*m)))
    return labels

def search(inp):
    obs,raw=inp['obs'],inp['rules']
    b=len(raw[0]);a=len(obs)
    assert 2<=b<=10 and 1<=a<=24 and all(len(r)==b and r[0][0]==0 and
      all(len(d)==a and all(type(v)==int and 0<=v<a for v in d) for d in r) for r in raw)
    assert all(type(x)==int and 0<=x<a for x in obs)
    pi,rules=refine(obs,raw)
    q=max(pi)+1
    if q>7:return None
    viable={}
    for c in sorted(parts(q),key=lambda x:(max(x),x)):
        if max(c)==0:continue
        if all(obstruction(edges(c,r),max(c)+1) for r in rules):
            viable[c]=[]
    def choices(c,d):
        pull=canon(c[x] for x in d)
        for k in viable:
            if all(k[i]==k[pull.index(pull[i])] for i in range(q)):return k
    while True:
        drop=[]
        for c in viable:
            ds=[[choices(c,d) for d in r] for r in rules]
            if any(None in row for row in ds):drop.append(c)
            else:viable[c]=ds
        if not drop:break
        for c in drop:del viable[c]
    start=next((c for c in viable if all(c[pi[x]]==c[pi[obs.index(obs[x])]] for x in range(a))),None)
    if start is None:return None
    colors=[start]
    moves=[]
    for c in colors:
        for row in viable[c]:
            for k in row:
                if k not in colors:colors.append(k)
                moves.append(colors.index(k))
    m=max(map(max,colors))+1
    flags=[];w=[]
    for c in colors:
        for r in rules:
            e=edges(c,r)
            flags.extend(int((x,y) in z) for z in e for x in range(m) for y in range(m))
            w.extend(u for level in obstruction(e,m) for u in level)
    return dict(pi=pi,rules=rules,colors=colors,moves=moves,m=m,edges=flags,labels=w)

def flat(x):
    if isinstance(x,int):yield x
    else:
        for v in x:yield from flat(v)

def table(name,dims,n,vals):
    import math
    data=list(flat(vals))
    assert math.prod(dims)==len(data)
    it=iter(data)
    def tree(ds):
        if not ds:
            v=next(it)
            return ('true' if v else 'false') if n=='Bool' else str(v)
        return '['+','.join(tree(ds[1:]) for i in range(ds[0]))+']'
    args=' '.join(f'(i{j} : Fin {s})' for j,s in enumerate(dims))
    lookup=''.join(f'[i{j}.val]!' for j in range(len(dims)))
    return f'def {name} {args} : {n} := {tree(dims)}{lookup}\n'

def emit(z,c):
    a=len(z['obs']);r=len(z['rules']);b=len(z['rules'][0])
    q=max(c['pi'])+1;k=len(c['colors']);m=c['m']
    fin=lambda j:f'Fin {j}'
    s='import Kernel\nopen Joint\nset_option maxHeartbeats 12000000\nset_option maxRecDepth 32000\n'
    s+=f'theorem h : 1 < {b} := by decide\n'
    s+=table('raw',[r,b,a],fin(a),z['rules'])+table('obs',[a],fin(a),z['obs'])
    s+=table('proj',[a],fin(q),c['pi'])+table('trans',[r,b,q],fin(q),c['rules'])
    s+=table('color',[k,q],fin(m),c['colors'])+table('down',[k,r,b],fin(k),c['moves'])
    s+=table('edge',[k,r,b,m,m],'Bool',c['edges'])+table('lab',[k,r,b,b,m],'Nat',c['labels'])
    return s+f"""theorem globalSafety (σ : Nat → Fin {r}) (l n p : Nat) (hp : 0<p) :
    ¬ Overlap (fun j => obs (build h 0 raw σ l j)) n p :=
  certify h trans color down edge lab
    (by unfold Desc; decide +kernel)
    (by unfold Edges; decide +kernel)
    (by unfold Block; decide +kernel)
    raw 0 (by decide +kernel) proj (by decide +kernel) obs 0 (by decide +kernel) σ l n p hp
#print axioms globalSafety
"""
def run(z,name):
    if type(z)==list:return compile_all(z,name)
    assert z['target']=='overlap'
    c=search(z)
    Path(name+'.json').write_text(json.dumps(c))
    if c:Path(name+'.lean').write_text(emit(z,c))
if __name__=='__main__':run(json.load(open(sys.argv[1])),sys.argv[2])

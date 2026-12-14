from itertools import product,permutations
from pathlib import Path
def closure(l,r):
    symbols={0}
    while True:
        nxt=symbols|{d[x] for x in symbols for d in (l,r)}
        if nxt==symbols:break
        symbols=nxt
    pairs={(l[x],r[x]) for x in symbols}
    while True:
        nxt=pairs|{(r[x],l[y]) for x,y in pairs}
        if pairs==nxt:break
        pairs=nxt
    return symbols,pairs
def expand(l,r,x,k):
    a=(x,)
    for _ in range(k):
        a=tuple(v for y in a for v in (l[y],r[y]))
    return a
def factors(a,n):
    return {a[i:i+n] for i in range(len(a)-n+1)}
def color(l,r):
    if len(set(l))!=len(l) or len(set(r))!=len(r):return
    return next((c for c in product([False,True],repeat=len(l)) if all(c[a]!=c[b] for a,b in zip(l,r))),None)
def emit(l,r,c):
    n=len(l)
    def tab(a):
        return 'fun i => (['+','.join(str(x).lower() for x in a)+'])[i.val]!'
    return f"""import Dyad
abbrev S := Fin {n}
def d : Rule S := ⟨{tab(l)}, {tab(r)}⟩
def col : S → Bool := {tab(c)}
theorem certified (n p : Nat) (hp : p>0) : ¬ Overlap (word d 0) n p :=
  allPeriods (generated d 0 (by decide +kernel)) (by unfold Cancels; decide +kernel)
    (by unfold Cancels; decide +kernel) col (by decide +kernel) n p hp
#print axioms certified
"""
def audit():
    count=widths=0
    for data in product(range(3),repeat=5):
        l=(0,)+data[:2]
        r=data[2:]
        s,p=closure(l,r)
        a=expand(l,r,0,12)
        assert set(a)==s and set(zip(a,a[1:]))==p
        b={x:expand(l,r,x,2) for x in s}
        for w in range(1,5):
            assert factors(a,w)==set().union(*(factors(b[x]+b[y],w) for x,y in p))
            widths+=1
        count+=1
    print('systems',count,'factor comparisons',widths)
    # Binary search on current safety vs prefix safety
    def locate(q):
        a,b=0,len(q)-1
        while b-a>1:
            mid=(a+b)//2
            if q[mid]:a=mid
            else:b=mid
        return b
    q=[True,False,True,True,False]
    assert locate(q)==4 and locate([all(q[:i+1]) for i in range(len(q))])==q.index(False)==1
    assert all('01' not in t for t in ['0','1']) and '01' in '0'+'1'
    print('first failure',q.index(False),'naive',locate(q))
    # F(L) is pure, but a shared input changes both branches
    F=lambda L:(sum(L),max(L))
    assert all(x!=y for x,y in zip(F([1]),F([1,2])))
    print('cache',F([1]),F([1,2]))
    # Every pair of permutations on four symbols with left root fixed.
    wins=[]
    for a in permutations(range(1,4)):
        l=(0,)+a
        for r in permutations(range(4)):
            c=color(l,r)
            if c is not None and len(closure(l,r)[0])==4:wins.append((l,r,c))
    print('full alphabet certificates',len(wins))
    l,r,c=wins[len(wins)//2]
    print(l,r,c)
    Path('Example.lean').write_text(emit(l,r,c))
    Path('Bad.lean').write_text(emit(l,r,(not c[0],)+c[1:]))
if __name__=='__main__':audit()

# An independent observation oracle. No imports from the solver.
import itertools,json
def render(xs):
    if isinstance(xs,int):return str(xs)
    # deliberately use equality branches instead of list indexing
    return ''.join(f'if u = {i} then {x} else ' for i,x in enumerate(xs[:-1]))+str(xs[-1])
def attach(z,name):
    r=z['rules'];a=len(z['obs']);b=len(r[0])
    def ifs(items,arg):
        return ''.join(f'if {arg} = {j} then ({v}) else ' for j,v in enumerate(items[:-1]))+'('+items[-1]+')'
    raw=ifs([ifs([render(d) for d in t],'s') for t in r],'r')
    return f"""import {name}
open Joint
def ruleB (r : Fin {len(r)}) (s : Fin {b}) (u : Fin {a}) : Fin {a} := {raw}
def viewB (u : Fin {a}) : Fin {a} := {render(z['obs'])}
theorem attached (σ : Nat → Fin {len(r)}) (l n p : Nat) (hp : 0<p) :
    ¬ Overlap (fun j => viewB (build h 0 ruleB σ l j)) n p := by
  have rt : ruleB=raw := by funext r s u; exact (show ∀ r s u, ruleB r s u=raw r s u by decide +kernel) r s u
  have vt : viewB=obs := by funext u; exact (show ∀ u, viewB u=obs u by decide +kernel) u
  rw [rt,vt]
  exact globalSafety σ l n p hp
theorem factors : ∀ x y, proj x=proj y → obs x=obs y := by decide +kernel
#print axioms attached
"""
def inspect(z,cert):
    rules=z['rules'];obs=z['obs'];a=len(obs);b=len(rules[0])
    # Minimize independently by distinguishing state pairs under suffixes.
    pairs={(i,j) for i in range(a) for j in range(a) if obs[i]==obs[j]}
    while True:
        nxt={(i,j) for i,j in pairs if all((d[i],d[j]) in pairs for r in rules for d in r)}
        if nxt==pairs:break
        pairs=nxt
    if cert:
        q=cert['pi']
        assert pairs=={(i,j) for i in range(a) for j in range(a) if q[i]==q[j]}
    hit=None;words=set()
    for directive in itertools.product(range(len(rules)),repeat=5):
        row=[0]
        for r in directive[::-1]:
            row=[d[x] for x in row for d in rules[r]]
        w=bytes(obs[x] for x in row)
        words.add(w)
        for p in range(1,min(33,(len(w)+1)//2)):
            streak=0
            for i in range(len(w)-p):
                streak=streak+1 if w[i]==w[i+p] else 0
                if streak>p:
                    if not hit:hit=(directive,i-p,p)
                    break
            if hit:break
    if cert:assert hit is None
    return len(words),hit

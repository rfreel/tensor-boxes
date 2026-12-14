from itertools import product,permutations
import json,sys,pathlib
from joint import run as previous,table
P=pathlib.Path
def rows(z,size):
    d=z['rules'][0]; w=[0]
    for n in range(1,size):w.append(d[n%len(d)][w[n//len(d)]])
    return w

def hit(z):
    s=bytes(z['obs'][x] for x in rows(z,2048))
    for p in range(1,129):
        k=0
        for i in range(len(s)-p):
            k=k+1 if s[i]==s[i+p] else 0
            if k>p:return [i-p,p]

def pullbacks(d,w,m):
    # The input radix is used to validate commuting squares, never to choose a candidate scale.
    for s in range(2,11):
        if len(set(w[:len(w)//s]))!=m:continue
        g=[[w[s*w.index(x)+i] for x in range(m)] for i in range(s)]
        b=len(d)
        if all(d[(s*r+i)%b][g[(s*r+i)//b][x]]==g[i][d[r][x]]
               for r,i,x in product(range(b),range(s),range(m))):
            yield s,g

def obstructions(s,g,m):
    # Mine a partial next-letter map from phase sets. Try larger sets first.
    for mask in sorted(range(1,1<<(s-1)),key=int.bit_count,reverse=True):
        good=[bool(mask>>i&1) for i in range(s)]
        forced={g[i][x]:g[i+1][x] for i in range(s-1) if good[i] for x in range(m)}
        if len(forced)!=m:continue
        f=[forced[x] for x in range(m)]
        if any(f[g[i][x]]!=g[i+1][x] for i in range(s-1) if good[i] for x in range(m)):continue
        cuts=[t for t in range(s) if all(good[i] or good[(i+t)%s] for i in range(s))]
        if not cuts:continue
        tile=[[g[i%s][g[i//s][x]] for x in range(m)] for i in range(s*s)]
        bad={i for i in range(s*s-1) if all(f[y]!=z for y,z in zip(tile[i],tile[i+1]))}
        if not bad:continue
        wait=[min((j-i)%(s*s) for j in bad) for i in range(s*s)]
        k=max(wait)//2+1
        x=list(range(m))
        for _ in range(1,k):
            x=[f[y] for y in x]
            if any(j==y for j,y in enumerate(x)):break
        else:yield dict(width=s,pull=g,next=f,good=good,wait=wait,bound=k,cuts=cuts)

def separated(s,g,m):
    if m**4*s**2>18000:return False
    words=[tuple(d[x] for d in g)+tuple(d[y] for d in g) for x,y in product(range(m),repeat=2)]
    for t in range(1,s):
        sets=[{w[i:i+s+1] for w in words} for i in range(s)]
        if any(sets[i]&sets[(i+t)%s] for i in range(s)):return False
    for x,y,z in product(range(m),repeat=3):
        w=tuple(d[i] for i in (x,y,z) for d in g)
        if any(w[i:i+t+1]==w[i+t:i+2*t+1] for i in range(s) for t in range(1,s)):return False
    return True

def arithmetic(s,g,cuts):
    # Grammar of floor-affine expressions and re-indexings.
    # Each input comparison must entail the desired parent comparison.
    domains=[(n,p) for n in range(2*s+1) for p in range(1,4*s+1) if p%s not in cuts]
    funcs=[(a,b,c,d) for d in range(1,11) for a,b in [(1,0),(0,1),(1,1),(0,2),(2,0)] for c in [0,1,2]]
    def ev(f,n,p):
        a,b,c,d=f
        return (a*n+b*p+c)//d
    cancel={(i,j) for i,x in enumerate(g) for j,y in enumerate(g)
            if all(a==b or x[a]!=y[b] for a in range(len(x)) for b in range(len(y)))}
    tried=0
    for step,shift in product(range(1,11),range(3)):
        coords=[]
        for n,p in domains:
            u=n+shift; v=u+p
            if (u%s,v%s) not in cancel:break
            x=u//s; y=v//s-x
            if y<1 or shift+step*y>p:break
            if any(((u+step*j)%s,(v+step*j)%s) not in cancel or
                   (u+step*j)//s!=x+j or (v+step*j)//s!=x+j+y for j in range(y+1)):break
            coords.append((n,p,x,y))
        else:
            expr=[]
            for col in [2,3]:
                for f in funcs:
                    tried+=1
                    if all(ev(f,n,p)==row[col] for row in coords for n,p in [row[:2]]):
                        expr.append(f);break
            if len(expr)!=2:continue
            for a,b in [(1,0),(0,1),(1,1),(2,1)]:
                tried+=1
                if all(a*x+b*y<a*n+b*p for n,p,x,y in coords):
                    return dict(x=expr[0],y=expr[1],rank=[a,b],sample=[step,shift],tested=tried)

def search(z):
    d=z['rules'][0];m=len(z['obs'])
    if len(set(z['obs']))!=m or m>16:return None
    w=rows(z,4096)
    for s,g in pullbacks(d,w,m):
        if any(len(set(col))!=m for col in g):continue
        if separated(s,g,m) and not any(obstructions(s,g,m)):
            cuts=list(range(1,s))
            move=arithmetic(s,g,cuts)
            if move:return dict(width=s,pull=g,cuts=cuts,strategy="phase",**move)
        for c in obstructions(s,g,m):
            move=arithmetic(s,g,c['cuts'])
            if move:return dict(strategy="run",**c,**move)

def fmt(f):
    a,b,c,d=f
    return f'({a}*n+{b}*p+{c})/{d}'
def lst(xs):return str(xs).lower()
def setup(z):
    d=z['rules'][0];b=len(d);m=len(z['obs'])
    return f"""import Lift
open Joint Lift
set_option maxHeartbeats 6000000
set_option maxRecDepth 16000
abbrev A := Fin {m}
theorem base : 1 < {b} := by decide
def D (i : Nat) (x : A) : A := {d}[i]![x.val]!
def view (x : A) : Nat := {z['obs']}[x.val]!
def w := build base (0 : A) (fun (_ : Unit) i => D i.val) (fun _ => ())
"""
def negative(z,n,p):
    return setup(z)+f"""theorem refutation : Overlap (fun j => view (w 0 j)) {n} {p} := by
  have H : ∀ i : Fin {p+1}, view (w 0 ({n}+i.val)) = view (w 0 ({n}+i.val+{p})) := by decide +kernel
  intro i hi
  exact H ⟨i,by omega⟩
#print axioms refutation
"""
def positive(z,c):
    m=len(z['obs']);b=len(z['rules'][0])
    s=c['width'];x=fmt(c['x']);y=fmt(c['y'])
    a,r=c['rank'];step,shift=c['sample']
    pre="";support=""
    if c['strategy']=='phase':
        support=f"""  have res := phase G (w 0) (by decide) f (by decide +kernel) (by decide +kernel) n p ov
"""
    else:
        pre=f"""def good (i : Nat) : Bool := {lst(c['good'])}[i]!
def nextA (x : A) : A := {c['next']}[x.val]!
def delay (i : Nat) : Nat := {c['wait']}[i]!
"""
        support=f"""  have res : p%{s}=0 := by
    by_cases z : p%{s}=0
    · exact z
    have mask : ∀ t : Fin {s}, t.val≠0 → ∀ i : Fin {s}, good i.val=true ∨ good ((i.val+t.val)%{s})=true := by decide +kernel
    exact False.elim (exclude G (w 0) (by decide) f nextA good {c['bound']} delay
      (by decide +kernel) (by decide +kernel) (by decide +kernel) n p pos ov
      (mask ⟨p%{s},by omega⟩ z))
"""
    return setup(z)+f"""def G (i : Nat) (x : A) : A := {c['pull']}[i]![x.val]!
{pre}theorem rule : law {b} D (w 0) := stationary base D 0 (by decide +kernel)
theorem clean (n p : Nat) (hp : 0<p) : ¬ Overlap (w 0) n p := by
  have f : pull {s} G (w 0) :=
    liftRadix D G _ base (by decide) rule (by decide +kernel) (by decide +kernel)
  have cancel : ∀ i : Fin {s}, ∀ x y : A, G i.val x=G i.val y → x=y := by decide +kernel
  refine minimal _ (fun n p => {a}*n+{r}*p) ?_ n p hp
  intro n p pos ov
{support}  let x := {x}
  let y := {y}
  refine ⟨x,y,by dsimp [y]; omega,?_,by dsimp [x,y]; omega⟩
  intro j hj
  dsimp [y] at hj
  let u := {step}*j+{shift}
  have t := ov u (by dsimp [u]; omega)
  let i := (n+u)%{s}
  have hi : i<{s} := by dsimp [i]; omega
  have left : {s}*(x+j)+i=n+u := by dsimp [x,i,u]; omega
  have right : {s}*(x+j+y)+i=n+u+p := by dsimp [x,y,i,u]; omega
  apply cancel ⟨i,hi⟩
  change G i _ = G i _
  rw [← f _ _ hi,← f _ _ hi,left,right]
  exact t

theorem observed (n p : Nat) (hp : 0<p) : ¬ Overlap (fun j => view (w 0 j)) n p := by
  have c : ∀ x y, view x=view y → x=y := by decide +kernel
  intro e
  exact clean n p hp (fun j hj => c _ _ (e j hj))
#print axioms observed
"""

def run(z,name):
    if type(z)==list or len(z['rules'])!=1:return previous(z,name)
    assert z['target']=='overlap'
    d=z['rules'][0];a=len(z['obs'])
    assert 2<=len(d)<=24 and d[0][0]==0 and all(len(v)==a and all(0<=x<a for x in v) for v in d)
    bad=hit(z)
    if bad:log=dict(mode='hit',witness=bad);src=negative(z,*bad)
    else:
        c=search(z)
        if not c:return previous(z,name)
        log=dict(mode='synth',**c);src=positive(z,c)
    P(name+'.lean').write_text(src)
    P(name+'.json').write_text(json.dumps(log))
if __name__=='__main__':run(json.load(open(sys.argv[1])),sys.argv[2])

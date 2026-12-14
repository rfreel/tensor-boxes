"""After-the-fact audit of degree-one discoveries. Does not import synth.py."""
from pathlib import Path
import json
import sympy as s
def get(f):
    return json.loads(Path(f+'.json').read_text())
src='import Answers\nopen Box\n'
for i,(m,g,cs) in enumerate(zip(get('laws'),get('goals'),get('certs'),strict=True)):
    if cs['degree']!=1: continue
    n=len(m['leaf'])
    xs=s.symbols('x0:'+str(n))
    f=s.sympify(g)
    after=f.xreplace(dict(zip(xs,map(s.sympify,m['first']),strict=True))).subs({'k':0,'u':0,'v':0})
    eq=f.subs({'k':0})
    pivot=next(x for x in xs if abs(eq.coeff(x))==1)
    side=s.solve(eq,pivot)[0]
    a=s.expand(after.subs(pivot,side))
    choose={x:0 for x in xs if x!=pivot}
    if a.subs(choose)==0:
        choose[next(x for x in choose if a.coeff(x)!=0)]=1
    choose[pivot]=side.subs(choose)
    assert eq.subs(choose)==0 and after.subs(choose)!=0
    z=tuple(int(choose[x]) for x in xs)
    print(i,z)
    src+=f"""
namespace T{i}
theorem oneStep (k : Int) (x : St) :
    inv k x ↔ goal k x ∧ goal k (box.step k x true 0 0) := by
  simp only [inv,goal,box,↓reduceIte]
  constructor <;> intro h <;> grind

theorem necessary (p : Int → St → Prop) (h : Closed box p)
    (enough : ∀ k x, p k x → goal k x) (k : Int) (x : St) (hx : p k x) : inv k x :=
  (oneStep k x).mpr ⟨enough k x hx,enough k _ (h.step k x true 0 0 hx)⟩

theorem insufficient : ¬ Closed box goal := by
  intro h
  have a : goal 0 {z} := by decide +kernel
  have b := h.step 0 {z} true 0 0 a
  have c : ¬ goal 0 (box.step 0 {z} true 0 0) := by decide +kernel
  exact c b
end T{i}
#print axioms T{i}.oneStep
#print axioms T{i}.necessary
#print axioms T{i}.insufficient
"""
Path('Strength.lean').write_text(src.replace('by decide +kernel','by simp only [goal] <;> grind',1).replace('by decide +kernel','by simp only [goal,box,↓reduceIte] <;> grind'))

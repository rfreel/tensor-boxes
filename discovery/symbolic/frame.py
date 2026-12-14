"""Proof transport by an integer affine frame chosen from coefficient columns."""
from pathlib import Path
import itertools as it, math
import sympy as s
from render import read,term

def frame(m,cs):
    n=len(m['leaf'])
    x=s.symbols('x0:'+str(n))
    y=s.symbols('y0:'+str(n))
    k,a,b,c,u,v=s.symbols('k a b c u v')
    names={str(z):z for z in (*x,*y,k,a,b,c,u,v)}
    def parse(expr): return s.sympify(expr,locals=names)
    def vec(es): return s.Matrix(list(map(parse,es)))
    def expand(w): return w.applyfunc(s.expand)
    rows={t:vec(vs) for t,vs in m.items()}
    center=rows['leaf'].xreplace({a:0,b:0,c:0})
    columns=[]
    for tag,row in rows.items():
        args=(*x,*y,a,b,c,u,v,k)
        terms=[s.Poly(e,*args).as_dict() for e in row]
        for exp in sorted(set().union(*terms),key=lambda p:(sum(p),tuple(-j for j in p))):
            if not any(exp[:-1]): continue
            col=s.Matrix([d.get(exp,0) for d in terms])
            col=col/math.gcd(*map(int,col))
            if col not in columns and -col not in columns: columns.append(col)
    columns+=list(s.eye(n).columnspace())
    L=next(M for z in it.combinations(columns,n) if abs((M:=s.Matrix.hstack(*z)).det())==1)
    inv=L.inv()
    enc=lambda z:L*s.Matrix(z)+center
    subs=dict(zip(x+y,list(enc(x))+list(enc(y)),strict=True))
    transformed={t:expand(inv*(row.xreplace(subs)-center)) for t,row in rows.items()}
    polys=expand(vec(cs['polys']).xreplace(subs))
    def tpl(vs,ext=''):return '('+', '.join(term(str(t),n,ext) for t in vs)+')'
    expr=' ∧\n    '.join(term(str(p),n)+' = 0' for p in polys)
    return f"""
def push (k : Int) (x : St) : St := {tpl(enc(x))}
def pull (k : Int) (x : St) : St := {tpl(inv*(s.Matrix(x)-center))}
def localInv (k : Int) (x : St) : Prop := {expr}
def localBox : Law St where
  base k a b c := {tpl(transformed['leaf'],'abc')}
  step k x tag u v := if tag then {tpl(transformed['first'],'uv')} else {tpl(transformed['second'],'uv')}
  fuse k x y := {tpl(transformed['fork'])}
theorem undo (k : Int) (x : St) : push k (pull k x) = x := by
  simp only [push,pull]
  apply Prod.ext <;> grind
theorem form (k : Int) (x : St) : inv k (push k x) ↔ localInv k x := by
  simp only [inv,localInv,push]
  constructor <;> intro h <;> grind
theorem leafMap (k a b c : Int) :
    box.base k a b c = push k (localBox.base k a b c) := by
  simp only [box,push,localBox,Prod.mk.injEq]
  grind (splits := 0)
theorem stepMap (k : Int) (x : St) (t : Bool) (u v : Int) :
    box.step k (push k x) t u v = push k (localBox.step k x t u v) := by
  cases t <;> simp only [box,push,localBox,Prod.mk.injEq,Bool.false_eq_true,↓reduceIte] <;> grind (splits := 0)
theorem forkMap (k : Int) (x y : St) :
    box.fuse k (push k x) (push k y) = push k (localBox.fuse k x y) := by
  simp only [box,push,localBox,Prod.mk.injEq]
  grind (splits := 0)
theorem localClosed : Closed localBox localInv := by
  constructor
  · intro k a b c
    simp only [localBox,localInv] <;> grind (splits := 0)
  · intro k x tag u v h
    cases tag <;> simp only [localBox,localInv,Bool.false_eq_true,↓reduceIte] at * <;> grind (splits := 0)
  · intro k x y h j
    simp only [localBox,localInv] at *
    grind (splits := 0)
theorem stable : Closed box inv := by
  constructor
  · intro k a b c
    rw [leafMap,form]
    exact localClosed.base _ _ _ _
  · intro k x tag u v h
    rw [← undo k x] at h ⊢
    rw [stepMap,form]
    exact localClosed.step _ _ _ _ _ ((form _ _).mp h)
  · intro k x y h j
    rw [← undo k x] at h ⊢
    rw [← undo k y] at j ⊢
    rw [forkMap,form]
    exact localClosed.fuse _ _ _ ((form _ _).mp h) ((form _ _).mp j)
"""
if __name__=='__main__':
    src=Path('Invariants.lean').read_text()
    Path('direct.txt').write_text(src)
    out=src.split('namespace T0')[0]+'set_option linter.unusedVariables false\n'
    for i,(m,c) in enumerate(zip(read('laws'),read('certs'),strict=True)):
        segment=src.split(f'namespace T{i}\n')[1].split(f'end T{i}')[0]
        out+=f'namespace T{i}\n'+frame(m,c)+'theorem discovered'+segment.split('theorem discovered')[1]+f'end T{i}\n'
    Path('Invariants.lean').write_text(out)

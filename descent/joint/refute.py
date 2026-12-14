from pathlib import Path
from batch import execute
import json,concurrent.futures
from audit import attach
def check(row):
    idx,g,_,_,hit=row
    z=json.load(open(f'F{idx}.input'))
    prefix,n,p=hit
    b=len(z['rules'][0]);r=len(z['rules'])
    a=attach(z,'Kernel').split('theorem attached')[0]
    src=a.replace('open Joint',f'open Joint\ntheorem h : 1 < {b} := by decide')+f"""
def σ (i : Nat) : Fin {r} := {prefix}[i]?.getD 0
def w (j : Nat) := viewB (build h 0 ruleB σ 0 j)
theorem hit : Overlap w {n} {p} := by
  have eq : ∀ j : Fin {p+1}, w ({n}+j.val) = w ({n}+j.val+{p}) := by decide +kernel
  intro j hj
  exact eq ⟨j,by omega⟩
theorem failure : ¬ (∀ τ : Nat → Fin {r}, ∀ l x y, 0 < y →
    ¬ Overlap (fun j => viewB (build h 0 ruleB τ l j)) x y) := by
  intro all
  exact all σ 0 {n} {p} (by decide) hit
#print axioms failure
"""
    name=f'N{idx}'
    Path(name+'.lean').write_text(src)
    ret=execute(['lean','-o',name+'.olean',name+'.lean'],name+'.log')
    if not ret:ret=execute(['leanchecker',name],name+'.replay')
    return (idx,ret,n,p)
if __name__=='__main__':
    rows=[json.loads(l) for file in ['records','extra.log'] for l in open(file)]
    with concurrent.futures.ThreadPoolExecutor(3) as pool:
        for row in pool.map(check,[r for r in rows if r[2]=='unknown' and r[-1]]):print(row,flush=True)

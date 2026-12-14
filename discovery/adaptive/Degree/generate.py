from pathlib import Path
import json
ans='import Base\nimport Algebra\nopen Learn\nset_option maxRecDepth 8000\nset_option maxHeartbeats 8000000\n'
ch='import Learned\nimport Algebra\nopen Learn\n'
names=[]
for row in json.loads(Path('../certs.json').read_text()):
 b,k=row['b'],row['k']
 name=f'B{b}K{k}'
 names.append(name+'.sharp')
 stmt=f'theorem {name}.sharp (c : Ch) (h : c ∈ {name}.cs) : exactDegree {b} c := '
 ch+=stmt+'by sorry\n'
 ans+=stmt+f'''by
 have sepAll : ∀ u ∈ {name}.cs, sep {b} u.p u.d := by decide +kernel
 have pos := ({name}.ok.2.2.2 c h).1
 constructor
 · intro t
   have e := {name}.tree c h t
   have z := Nat.mod_add_div (tensor {b} t ^ c.d) c.p
   exact ⟨tensor {b} t ^ c.d / c.p + 1, by rw [Nat.mul_add,Nat.mul_one]; omega⟩
 · exact lower (by omega) (sepAll c h) c.d (Nat.le_refl _)
'''
for m,s in [('Answers',ans),('Challenge',ch),('Audit','import Answers\n'+''.join('#print axioms '+n+'\n' for n in names))]:Path(m+'.lean').write_text(s)
cfg=json.loads(Path('../comparator.json').read_text())
cfg['theorem_names']=names
Path('comparator.json').write_text(json.dumps(cfg))

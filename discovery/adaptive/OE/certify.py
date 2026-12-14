from pathlib import Path
import json
read=lambda s:Path(s).read_text()
inputs='import Std\n'+read('source')
answers='import Inputs\nset_option maxHeartbeats 4000000\n'
challenge='import Inputs\n'
names=[]
for name in json.loads(read('rec.json')):
 block=read('Rec.lean').split('namespace '+name+'\n')[1].split('end '+name)[0]
 inputs+='namespace '+name+'\n'+block.split('theorem')[0]+'end '+name+'\n'
 answers+='namespace '+name+'\ntheorem '+block.split('theorem ',1)[1]+'end '+name+'\n'
 challenge+=f'theorem {name}.result (n : Nat) : {name}.target ({name}.seq n) := by sorry\n'
 names.append(name+'.result')
answers+=read('interface')+read('statement')+''' := by
 have h := A047618.result n
 rw [interpret a h_placeholder n] at h
 simp only [A047618.target] at h
 omega
'''.replace('have h :=','have ht :=').replace('h_placeholder','h').replace('at h\n','at ht\n')
challenge+='theorem inhabitedSource : ListsResidues direct := by sorry\n'+read('statement')+' := by sorry\n'
names+=['inhabitedSource','original']
for m,t in [('Inputs',inputs),('Challenge',challenge),('Answers',answers),('Audit','import Answers\n'+''.join('#print axioms '+s+'\n' for s in names))]:Path(m+'.lean').write_text(t)
conf=json.loads(read('../comparator.json'))
conf['theorem_names']=names
Path('comparator.json').write_text(json.dumps(conf,indent=2))

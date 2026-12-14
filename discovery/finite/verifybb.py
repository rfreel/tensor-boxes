import json
from itertools import product
from pathlib import Path
src=json.load(open('tree.json'))
def parse(code):
 return [['H' if t=='HHH' else (int(t[0]),t[1]=='R',ord(t[2])-65) for t in (r[:3],r[3:])] for r in code.split('_')]
def bfs(m,k):
 root=(0,(0,)*(2*k+1))
 seen={root}
 todo=[root]
 for q,w in todo:
  t=m[q][w[k]]
  if t=='H':return None
  bit,r,u=t
  a=list(w);a[k]=bit
  for b in [0,1]:
   v=(u,tuple(a[1:]+[b] if r else [b]+a[:-1]))
   if v not in seen:todo.append(v);seen.add(v)
 return sorted(seen)
def show(t):
 if t=='H':return 'none'
 a,b,c=t
 return 'some ('+str(a)+','+str(b).lower()+','+str(c)+')'
def lst(w):return str(list(w)).replace(' ','')
out=[]
codes=open('machines').read().splitlines()
rows=open('bb.log').read().splitlines()
assert [r.split()[0] for r in rows]==codes
for row in rows:
 name,k,size=row.split();m=parse(name)
 for j in range(1,10):
  res=bfs(m,j)
  if res is not None:
   assert j==int(k) and len(res)==int(size)
   path=next(x['path'] for x in src['tree'] if name in x['path'])
   print(name,j,len(res),path)
   assert '/NonHalt/' in path
   data='['+','.join('('+str(s)+','+lst(w)+')' for s,w in res)+']'
   mach='['+','.join('('+show(a)+','+show(b)+')' for a,b in m)+']'
   out.append(f'def M{j} : Machine := {mach}\ndef R{j} : List Window := {data}\ntheorem safe{j} : ∀ n, (run M{j} n).isSome = true := by\n  apply sound{j} M{j} R{j}\n  decide +kernel\n#print axioms safe{j}\n')
   break
 else: assert k=='0'
assert len(out)==2
Path('wins').write_text('\n'.join(out))
print('independent tuple BFS agrees',len(codes))

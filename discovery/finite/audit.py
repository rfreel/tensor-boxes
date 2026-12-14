import json,re,hashlib,random
from pathlib import Path
read=lambda name:Path(name).read_text()
assert __debug__
tree=json.loads(read('tree.json'))
assert not tree['truncated']
codes=set(read('machines').splitlines())
files=[x['path'] for x in tree['tree'] if x['path'].startswith('BusyBeaver/BB6/')]
pattern=r'(?:(?:[01][LR][A-F]|HHH){2}_){5}(?:[01][LR][A-F]|HHH){2}'
found=set(m for p in files for m in re.findall(pattern,p))
assert found==codes,(found-codes,codes-found)
seed=tree['sha']
rng=random.Random(seed)
for select in [True,False]:
 pool=[p for p in files if bool(re.search(pattern,p))==select]
 print('source sample',select,len(pool),rng.sample(pool,min(len(pool),3)))
def chunk(x,k):
 b=m=0
 for _ in range(k):
  b+=[2,-1][x&1]
  m=min(m,b)
  x=x*3>>1
 return x,b,m
table=[chunk(j,12) for j in range(4096)]
a,b=8,0
for _ in range(100000//12):
 q,r=divmod(a,4096)
 c,d,m=table[r]
 assert b+m>=0
 a,b=q*3**12+c,b+d
a,d,m=chunk(a,100000%12)
assert b+m>=0
b+=d
def steps(n):
 k=0
 while n>1:
  if n%2:n=3*n+1;k+=1
  t=(n&-n).bit_length()-1
  n>>=t;k+=t
 return k
peak=max((steps(i),i) for i in range(1,100001))
assert read('prefix.log').splitlines()==[f'antihydra prefix 100000 {a.bit_length()} {b}',f'collatz 1..100000 max steps and start {peak}']
print('prefix checks agree',a.bit_length(),b,peak)
out=[]
for key,rows in json.loads(read('trace.json')).items():
 for j,col in enumerate(zip(*rows)):
  col=list(map(int,col))
  candidates=[]
  for p in range(2,32):
   missing=set(range(p))-{x%p for x in col[:128]}
   if missing:candidates.append([p,sum(2**i for i in missing),next((n for n,x in enumerate(col) if x%p in missing),-1)])
  out.append([key,j,candidates])
assert out==list(map(json.loads,read('scan.log').splitlines()))
print('Bend residue masks and counterexamples agree')
for i,code in enumerate([r.split()[0] for r in read('bb.log').splitlines() if r.split()[1]!='0'],1):
 line=next(l for l in read('Windows.lean').splitlines() if l.startswith(f'def M{i} '))
 rules=re.findall(r'none|some \([01],(?:true|false),[0-5]\)',line)
 back=''.join('HHH' if t=='none' else t[6]+('R' if 'true' in t else 'L')+chr(65+int(t[-2])) for t in rules)
 assert back==code.replace('_','')
 print('Lean machine roundtrip',code)
bycode={s:{'/'.join(p.split('/')[2:4]) if '/Accelerations/' in p else p.split('/')[2] for p in files if s in p} for s in codes}
print('distinct',len(codes),'category memberships',sum(map(len,bycode.values())))
for code,labels in sorted(bycode.items()):
 if len(labels)>1:print(code,sorted(labels))
for label in ['Halt','NonHalt','Accelerations']:
 sub=[row.split() for row in read('bb.log').splitlines() if any(k.startswith(label) for k in bycode[row.split()[0]])]
 print(label,len(sub),'certified',sum(k!='0' for _,k,n in sub))

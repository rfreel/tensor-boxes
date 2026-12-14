import json,hashlib,math,re,secrets
from pathlib import Path
from bs4 import BeautifulSoup
from fractions import Fraction
def read(p):
 return json.loads(Path(p).read_text())
def digest(x):
 return hashlib.sha256(x).hexdigest()
def check(b,k,L,channels,gaps):
 assert math.gcd(k+1,b-1)==1
 assert L==math.lcm(*(c[1] for c in channels))
 for p,d,r in channels:
  assert 1<p<k*b+1 and 0<=r<d
  assert (k*b**r+1)%p==0 and (b**d-1)%p==0
  # determinant of evaluations at distinct powers modulo p
  det=math.prod((b**i-b**j)%p for i in range(d) for j in range(i))
  assert math.gcd(det,p)==1
 assert gaps==[i for i in range(L) if all((k*b**i+1)%p for p,d,r in channels)]
rows=read('draw.json')
cs=read('certs.json')
assert [(r['b'],r['k']) for r in cs]==[(b,z) for b,k,j in rows for z in (k,j)]
beacon=read('evidence/beacon.json')
assert digest(bytes.fromhex(beacon['signature']))==beacon['randomness']
seed=str(int(beacon['randomness'],16))+'\n'
assert seed==Path('seed.txt').read_text()
s=BeautifulSoup(Path('evidence/source.html').read_text(),'html.parser')
pool=[]
other=[]
for tr in s.select('table tr')[1:]:
 v=[td.get_text().strip() for td in tr.select('td,th')]
 if v[1].isdecimal() and not v[3] and re.fullmatch('[0-9]+ [(][0-9.]+[KM][)]',v[4]):
  b,k,j=int(v[0]),int(v[1]),int(v[4].split()[0])
  if b!=2 and 0<j<k and all(math.gcd(z+1,b-1)==1 for z in (k,j)):
   pool.append([b,k,j])
   continue
 other.append(v[0])
assert sorted(pool,key=lambda v:digest((seed+str(v)).encode()))[:4]==rows
audit=Path('evidence/entropy')
if not audit.exists(): audit.write_text(secrets.token_hex(32))
for group in [rows,[v for v in pool if v not in rows],other]:
 print('sample',min(group,key=lambda v:digest((audit.read_text()+str(v)).encode())))
for r in cs:
 check(**r)
 print(r['b'],r['k'],len(r['channels']),Fraction(r['L']-len(r['gaps']),r['L']),r['gaps'][:5])
mutants=0
for r in cs:
 for key,value in [('gaps',[r['L']]),('channels',r['channels'][1:]),('L',2*r['L'])]:
  try:check(**(r|{key:value}))
  except AssertionError:mutants+=1
  else:raise RuntimeError((r,key))
print('mutants rejected',mutants)
print('rules',sum(len(r['channels']) for r in cs),'degrees',sorted({d for r in cs for _,d,_ in r['channels']}))
for folder in ['.','OE','Degree']:
 root=Path(folder)
 for i in (1,2):
  log=(root/f'evidence/pass{i}.log').read_text()
  assert 'Your solution is okay!' in log and log.count('kernel accepts the solution')==6
 a=(root/('evidence/axioms' if folder=='.' else 'axioms.log')).read_text()
 for name in read(root/'comparator.json')['theorem_names']:
  assert "'"+name+"'" in a
 assert 'sorryAx' not in a
 print(folder,len(read(root/'comparator.json')['theorem_names']))

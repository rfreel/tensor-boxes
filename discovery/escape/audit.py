import json,math,hashlib,secrets
from pathlib import Path
from bs4 import BeautifulSoup
def read(f):return json.loads(Path(f).read_text())
s=BeautifulSoup(Path('evidence/source.html').read_text(),'html.parser')
pool=[]
rest=[]
for tr in s.select('table tr')[1:]:
 b,k,_,algebra,remaining=[t.get_text().strip() for t in tr.select('td,th')][:5]
 b=int(b)
 if b not in (2,12,18,38,50,62,72,79,92,98,104,140,144,174) and b%2==0 and not algebra and k.isdigit() and remaining.replace(',',' ').split()[0]=='1' and math.gcd(int(k)+1,b-1)==1:
  pool.append([b,int(k),1])
 else:rest.append(b)
seed=str(int(read('evidence/beacon.json')['randomness'],16))+'\n'
assert sorted(pool,key=lambda x:hashlib.sha256((seed+str(x)).encode()).digest())==read('new.json')
rand=Path('evidence/random')
if not rand.exists():rand.write_text(secrets.token_hex())
for group in [pool,rest]:
 print('independent sample',min(group,key=lambda row:hashlib.sha256((rand.read_text()+str(row)).encode()).digest()))
data=read('certs.json')
for src in ('training.json','previous.json','new.json'):
 assert [[x['b'],x['k'],y['k']] for t in data if t['source']==src for x,y in [t['row']]]==read(src)
count=0
for row in data:
 for z in row['row']:
  b,k,L=z['b'],z['k'],z['L']
  assert z['gaps']==[r for r in range(L) if all((k*b**r+1)%p for p,d,a in z['channels'])]
  if 'stride' in z:
   assert k==1 and z['stride']==2 and z['remainders']==['-2','0']
   for n in range(1,301):
    m=n
    while m%2==0:m//=2
    if m==1:continue
    f=b**(n//m)+1
    assert 1<f<b**n+1 and (b**n+1)%f==0
    count+=1
   for M in (5,20,100,1000):
    n=3
    while any((pow(b,n,p)+1)%p==0 for p in range(2,M+1)):n*=2
    assert n%3==0
 if row['source']!='training.json':
  assert not row['row'][0]['gaps']
print('direct moving factors',count)
extra=read('evidence/extra.json')
g=[x for x in extra if not x['gaps']]
assert [(r['b'],r['k']) for r in g]==[(168,4174)]
assert math.gcd(4175,167)==167 and (4174*168+1)//167%167
print('extra',len(extra),'cancelled',len(g))
a=Path('evidence/axioms').read_text()
names=read('comparator.json')['theorem_names']
assert 'sorryAx' not in a and all("'"+n+"'" in a for n in names)
print('statements',len(names))
for f in ['pass1','pass2','replay']:
 t=Path('evidence/'+f+'.log').read_text()
 assert t.count('kernel accepts the solution')==6 and 'Your solution is okay!' in t
 print(f,'accepted')

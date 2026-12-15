from itertools import product
import collections
X=range(4)
def outcome(k,h):
 rows=((0,k,2,2),(2,2,2,0),(0,0,0,0),(h,0,0,0))
 obs=[rows[i][i]==i for i in X]
 # compute greatest stable partition
 while True:
  profiles=[(obs[i],*(obs[r[i]] for r in rows)) for i in X]
  new=[profiles.index(v) for v in profiles]
  if new==obs: break
  obs=new
 # separately traverse reachable pairs
 seen=set()
 q=collections.deque([(1,2,())])
 win=None
 while q:
  i,j,w=q.popleft()
  if (i,j) in seen:continue
  seen.add((i,j))
  if (rows[i][i]==i)!=(rows[j][j]==j):
   win=w;break
  for a,r in enumerate(rows):q.append((r[i],r[j],w+(a,)))
 assert (win is None)==(obs[1]==obs[2])
 return win
res={(k,h):outcome(k,h) for k,h in product(X,repeat=2)}
print(res)
pivots=[q for i,q in enumerate([(0,1),(3,0)]) if any((a[1-i]==b[1-i]) and ((res[a] is None)!=(res[b] is None)) for a in res for b in res)]
assert pivots==[(0,1)] and all(res[3,h]==(0,1) for h in X)
print(pivots,collections.Counter(res.values()))

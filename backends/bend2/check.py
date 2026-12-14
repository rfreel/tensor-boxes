import json,math
from sympy import Matrix,eye,kronecker_product as kron
from sympy.ntheory.modular import crt
ms=list(map(Matrix,json.load(open('filters.json'))))
a,b,c,d=ms
v=Matrix([1,0,0,1])
g=2*eye(4)+9*v*v.T
q=[8*(i//2)+4*(j//2)+2*(i%2)+j%2 for i in range(4) for j in range(4)]
w=kron(a,b)*kron(g,g).extract(q,q)*kron(c,d).T
ps,rs=zip(*json.load(open('residues.json')))
bound=sum(g)**2*math.prod(max(map(abs,m)) for m in ms)
assert math.prod(ps)>2*bound and (max(ps)-1)**2<2**32 and 36*max(ps)<2**32
assert all(math.gcd(p,q)==1 for i,p in enumerate(ps) for q in ps[i+1:])
assert all(len(x)==256 and all(0<=z<p for z in x) for p,x in zip(ps,rs))
got=[crt(ps,x,symmetric=True)[0] for x in zip(*rs)]
assert got==list(w)
r=Matrix(16,16,got)
inv=1
for m in [r.reshape(4,64),r,r.reshape(64,4).T]:
 t=m*m.T
 inv*=t.trace()**2/(t*t).trace()
assert 88<inv<100
print('entries',len(got),'inverse purity product',float(inv))

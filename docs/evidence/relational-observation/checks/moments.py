import itertools
from collections import Counter
pairs=list(itertools.combinations(range(4),2))
a=[[int(j in p) for j in range(4)] for p in pairs]
b=[[1-x for x in r] for r in a]
def gram(m):
 return [[sum(x*y for x,y in zip(r,s)) for r in m] for s in m]
def closure(m,g):
 tests={j for j,f in enumerate(zip(*m)) if all(f[i] for i in g)}
 return [i for i,r in enumerate(m) if all(r[j] for j in tests)]
def census(m):
 return {g:closure(m,g) for k in range(7) for g in itertools.combinations(range(6),k)}
assert a!=b and gram(a)==gram(b) and gram(list(zip(*a)))==gram(list(zip(*b)))
x,y=census(a),census(b)
print(pairs,Counter(len(g) for g in x if x[g]!=y[g]),x[0,1,2],y[0,1,2])
print('number of distinct closed sets',len(set(map(tuple,x.values()))),len(set(map(tuple,y.values()))))

import random,json
from pathlib import Path
R=random.Random(int(Path('seed').read_text(),16))
def perm(n,root=False):
    return ([0] if root else [])+R.sample(range(int(root),n),n-int(root))
def lift(kind,n,b,rule,depth):
    # Randomly distribute transitions across hidden copies. Shuffle all but root.
    a=n*depth; order=perm(a,True)
    obs=[i%n for i in order]
    rules=[]
    for _ in range(2):
        cols=rule()
        raw=[[order.index(v[i%n]+n*R.randrange(depth)) for i in order] for v in cols]
        raw[0][0]=0
        rules.append(raw)
    return dict(group=kind,target='overlap',obs=obs,rules=rules)
cases=[]
for j in range(6):
    n=R.choice([3,4,5])
    def affine():
        sign=R.choice([-1,1])
        stride=R.choice([-1,1])
        return [[(x*sign+d*stride)%n for x in range(n)] for d in range(3)]
    cases.append(lift('affine',n,3,affine,2))
for j in range(6):
    n=4
    def latin():
        p=perm(n,True)
        return [[(x+d)%n for x in p] for d in range(4)]
    cases.append(lift('latin',n,4,latin,2))
for j in range(6):
    n=R.choice([4,6])
    def shuffle():
        p=perm(n,True)
        c=R.randrange(1,n)
        return [p,[(x+c)%n for x in p]]
    cases.append(lift('shuffle',n,2,shuffle,2))
for j in range(6):
    n=R.choice([3,4,5]);b=R.choice([2,3,4])
    def free():
        return [[R.randrange(n) for i in range(n)] for d in range(b)]
    cases.append(lift('unrestricted',n,b,free,1))
print(json.dumps(cases))

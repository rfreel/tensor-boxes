from secondary import S,rule
from itertools import product
from batch import one
import concurrent.futures,json
def generate():
    for a,b,s,t in product([0,2],[0,1],[1,-1],[1,-1]):
        f=[1,a,b]
        reset=[[S.index(((x+s*j)%3,(f[x]+s*j)%3)) for x,y in S] for j in range(3)]
        raw=[[[d[i%6]+6*((i//6+j+i%6)%2) for i in range(12)] for j,d in enumerate(r)] for r in [reset,rule(1,t)]]
        yield dict(group=f'reset{a}{b}_{s}_{t}',target='overlap',obs=[x for x,y in S]*2,rules=raw)
def stats(i,z):
    c=json.load(open(f'F{i}.json'))
    if not c:return []
    reached={0}
    for _ in range(12):reached|={d[x] for r in z['rules'] for d in r for x in reached}
    Q={c['pi'][u] for u in reached}
    rels={tuple(row[x]==row[y] for x in Q for y in Q) for row in c['colors']}
    return [len(reached),len(Q),len(rels),len(set(c['moves']))]
if __name__=='__main__':
    data=list(enumerate(generate(),200))
    with concurrent.futures.ThreadPoolExecutor(4) as pool:
        for (i,z),row in zip(data,pool.map(one,data)):print(json.dumps([row,stats(i,z)]),flush=True)

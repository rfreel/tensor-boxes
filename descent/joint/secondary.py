from pathlib import Path
from itertools import product
import json,concurrent.futures
from batch import one
cases=[]
for b,m in product(range(2,5),range(2,6)):
    cases.append(dict(group=f'TM{b}_{m}',target='overlap',obs=list(range(m)),rules=[[[ (x+i)%m for x in range(m)] for i in range(b)]]))
cases.append(dict(group='sage_inner',target='overlap',obs=list(range(4)),rules=[[[0,2,1,3],[0,1,0,1]]]))
# All direction pairs for two complementary actions on distinct ordered ternary pairs
S=[(x,y) for x,y in product(range(3),repeat=2) if x!=y]
def rule(swap,sign):
    def act(x,y,j):
        if swap:x,y=1-y,1-x
        return S.index(((x+j*sign)%3,(y+j*sign)%3))
    return [[act(x,y,j) for x,y in S] for j in range(3)]
for s,t in product([1,-1],repeat=2):
    cases.append(dict(group=f'ordered{s}_{t}',target='overlap',obs=[x for x,y in S],rules=[rule(0,s),rule(1,t)]))
if __name__=='__main__':
    with concurrent.futures.ThreadPoolExecutor(4) as pool:
        for row in pool.map(one,enumerate(cases,100)):print(json.dumps(row),flush=True)

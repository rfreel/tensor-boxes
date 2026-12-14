from stress import stats,one,product,concurrent,json
S=[(x,y) for x,y in product(range(3),repeat=2) if (x-y)*(x+y)%3==0]
def generate_cross():
    for a,b,s,t in product([1,-1],repeat=4):
        def make(r,v,u):
            return [[S.index((z%3,((-1)**r*z)%3))+5*((i//5+j+i%5)%2)
                     for i in range(10) for z in [v*S[i%5][r]+u*j]] for j in range(3)]
        yield dict(group=f'cross{a}_{b}_{s}_{t}',target='overlap',obs=[x for x,y in S]*2,rules=[make(0,a,s),make(1,b,t)])
if __name__=='__main__':
    data=list(enumerate(generate_cross(),300))
    with concurrent.futures.ThreadPoolExecutor(4) as pool:
        for (i,z),row in zip(data,pool.map(one,data)):print(json.dumps([row,stats(i,z)]),flush=True)

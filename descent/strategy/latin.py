from itertools import permutations
import json
from pathlib import Path
def reduced(n):
    def fill(rows):
        i=len(rows)
        if i==n:
            yield [list(c) for c in zip(*rows)]
            return
        for r in permutations(range(n)):
            if r[0]==i and all(all(a!=b for a,b in zip(q,r)) for q in rows):yield from fill(rows+[r])
    yield from fill([tuple(range(n))])
def task(name,cols,obs=None):
    return dict(group=name,obs=obs or list(range(len(cols[0]))),rules=[cols],target='overlap')
def word(name,*images,obs=None):
    return task(name,[list(map(int,r)) for r in zip(*images)],obs)
if __name__=='__main__':
    data=[task('Latin5-'+str(i),d) for i,d in enumerate(reduced(5))]
    print(len(data))
    Path('latin.json').write_text(json.dumps(data))
    others=[word('A096268','01','00'),word('A191255','01','02','03','01'),
            word('A326420','020','021','211'),word('A284775','012','341','010','123','412',obs=[0,1,0,0,1]),
            word('1210.3146','01','10'),word('1701.00948','01','10'),
            word('0706.0907-cyclic','012','120','201'),word('0706.0907-second','021','102','210')]
    Path('other.json').write_text(json.dumps(others))

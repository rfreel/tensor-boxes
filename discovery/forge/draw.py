import random,sys,json
from pathlib import Path
seed=Path('seed').read_text().strip()
assert len(seed)==64
rng=random.Random(int(seed,16))
pick=rng.randint
excluded=json.load(open('dev'))
cases=[]
for family in ['bit','branch','poly']:
    n=0
    while n<12:
        if family=='bit':
            h=pick(2,4)
            s=pick(2,12)
            d=rng.randrange(1,2**(h-1),2)
            case=[family,s,h,d,pick(0,9)]
        elif family=='branch':
            s=pick(1,12)
            m=pick(3,7)
            case=[family,s,m,pick(2,5),pick(1,m-1),pick(0,4),pick(0,1),pick(0,m-1)]
        else:
            m=pick(4,31)
            case=[family,pick(1,30),pick(1,12),pick(0,12),pick(0,12),m,pick(0,m-1)]
        if case in cases+excluded:continue
        cases.append(case)
        n+=1
print(json.dumps(cases))

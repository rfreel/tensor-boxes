# No engine imports. Bind each claimed result to the concrete orbit, not hypothetical recurrence premises.
import json,sys,math
from pathlib import Path
def independently(z):
    typ,x,*p=z
    result=[]
    for n in range(401):
        if typ=='poly':
            A,B,C,M,T=p
            if (x-T)%M==0:return n
            if x in result:return None
            result.append(x)
            x=(x*(A*x+B)+C)%M
        elif typ=='branch':
            M,B,R,U,V,T=p
            q,r=divmod(x,M)
            if r==T:return n
            x=max(0,q+B**n+(U if not r else -V-int(x>=R and r<R)))
        else:
            H,D,T=p
            u=x+T
            while u%4==0:u//=4
            if u==1:return n
            b=1
            while x%(2*b)==0:b*=2
            x=x+b*2**H-D
    return None
def bind(i,z,kind):
    typ,x,*p=z
    if typ=='bit':
        h,d,t=p
        op=f'y + 2^(padicValNat 2 y + {h}) - {d}'
        prop=f'∃ i k : Nat, orbit{i} i + {t} = 4^k'
    elif typ=='branch':
        m,b,r,u,v,t=p
        op=f'if y%{m}=0 then y/{m}+{b}^_j+{u} else (y-{r})/{m}+{b}^_j-{v}'
        prop=f'∃ i : Nat, orbit{i} i % {m} = {t}'
    else:
        a,b,c,m,t=p
        op=f'{a}*y*y+{b}*y+{c}'
        prop=f'∃ i : Nat, orbit{i} i % {m} = {t}'
    return f"""def transition{i} (_j y : Nat) : Nat := {op}
def orbit{i} : Nat → Nat := Nat.rec {x} transition{i}
theorem audited{i} : {'¬' if kind=='safe' else ''} ({prop}) :=
  case_{i} orbit{i} rfl (fun _ => rfl)
#print axioms audited{i}
"""
if __name__=='__main__':
    source,name=sys.argv[1:]
    rows=json.load(open(name+'.json'))
    inputs=json.load(open(source))
    assert __debug__ and len(rows)==len(inputs)
    print('import '+name)
    for i,z in enumerate(inputs):
        index,case,kind,*proof=rows[i]
        assert i==index and z==case
        hit=independently(z)
        if kind=='unknown':continue
        assert kind in ('hit','safe')
        if kind=='hit':assert hit==proof[0][1]
        else:assert hit is None
        print(bind(i,z,kind))

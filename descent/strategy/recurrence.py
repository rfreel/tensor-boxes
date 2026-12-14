import json,math,itertools,sys,pathlib
P=pathlib.Path
def spec(z):
    op,s,*p=z
    if op=='bit':
        h,d,t=p
        step=f'a n + 2 ^ (padicValNat 2 (a n) + {h}) - {d}'
        bad=f'∃ n k : Nat, a n + {t} = 4^k'
    elif op=='branch':
        m,b,r,u,v,t=p
        step=f'if a n % {m} = 0 then a n / {m} + {b}^n + {u} else (a n - {r}) / {m} + {b}^n - {v}'
        bad=f'∃ n : Nat, a n % {m} = {t}'
    elif op=='poly':
        c,d,e,m,t=p
        step=f'{c} * a n * a n + {d} * a n + {e}'
        bad=f'∃ n : Nat, a n % {m} = {t}'
    else: raise ValueError(z)
    return f'(a : Nat → Nat) (ini : a 0 = {s}) (step : ∀ n : Nat, a (n+1) = {step})',bad

def trace(z):
    op,x,*p=z
    for n in range(64):
        yield x
        if op=='bit':
            h,d,t=p
            x+= (1<<h)*(x&-x)-d
        elif op=='branch':
            m,b,r,u,v,t=p
            x=x//m+b**n+u if x%m==0 else max(0,max(0,x-r)//m+b**n-v)
        else:
            c,d,e,m,t=p
            x=(c*x*x+d*x+e)%m

def prefix(xs,n):
    return '  have h0 := ini\n'+''.join(f'  have h{i+1} : a {i+1} = {xs[i+1]} := by rw [step {i},h{i}] <;> decide +kernel\n' for i in range(n))

def pairsearch(z,xs):
    _,s,h,d,t=z
    c=1<<h
    # Enumerate affine relations whose forbidden sum is a power of two.
    # Check the backward image against forward anchors and test cancellation.
    tried=0
    for depth in range(2):
        if depth and (t-d)%2!=1: continue
        gap=t+depth*(c-d)
        for j,x in enumerate(xs[:8]):
            for A,B,E in itertools.product(range(1,5),range(1,5),range(1,65)):
                tried+=1
                if math.gcd(A,B)>1 or A*x+E!=B*gap or B&(B-1): continue
                if any((u*A+v*B+E).bit_count()==1 for u in xs[:16] for v in xs[:16]):continue
                # Demand transport f(u),v <-> u,f(v) at complementary levels.
                def ok(u,v):
                    f=lambda y:y+c*(y&-y)-d
                    return A*u+B*f(v)+E==A*f(u)+B*v+E
                if not all(ok(u,2**12-u) for u in range(1,32)):continue
                # Try to falsify the one-step inward move on synthetic pairs.
                for y in range(1,65):
                    rhs=2**18-B*(y+c*(y&-y)-d)-E
                    u=rhs//A
                    if rhs%A==0 and A*(u+c*(u&-u)-d)+B*y+E!=2**18:break
                else:
                    return dict(A=A,B=B,E=E,anchor=j,depth=depth,tried=tried)

    return None

def pairproof(z,xs,w):
    _,s,h,d,t=z
    c=1<<h
    A,B,E,j,depth,_=w.values()
    if A!=B:return None
    use=f'''    have r := law n
    have zero : v n = 0 := by
      cases u : v n with
      | zero => rfl
      | succ i =>
        have l := lev n
        rw [u] at l
        obtain ⟨y,hy,_⟩ := halves l
        omega
    rw [zero] at r
''' if depth else ''
    # Power gaps at index zero are checked separately.
    if depth:
        b=0
        while 4**(b+1)<=s+t:b+=1
        end=f'''  cases n with
  | zero =>
    by_cases small : k ≤ {b}
    · have := Nat.pow_le_pow_right (show 0<4 by decide) small
      omega
    · have := Nat.pow_le_pow_right (show 0<4 by decide) (show {b+1} ≤ k by omega)
      omega
  | succ n =>
'''
    else:end='  have aux : False := by\n'
    return prefix(xs,j)+f'''  let v := fun i => padicValNat 2 (a i)
  have law (i : Nat) : a (i+1)+{d}=a i+{c}*2^(v i) := by
    rw [step,Nat.pow_add,Nat.mul_comm (2^(padicValNat 2 (a i)))]
    change a i + {c} * 2^(v i) - {d} + {d} = _
    have := Nat.two_pow_pos (v i)
    omega
  have lev (i : Nat) : Level (a i) (v i) := by
    apply valuation
    cases i with
    | zero => omega
    | succ i => have := law i; have := Nat.two_pow_pos (v i); omega
  have forbid (k i j : Nat) (e : {A}*a i+{B}*a j+{E}=2^(k+1)) (ord : i≤j) : False := by
    induction j using Nat.strongRecOn generalizing i with
    | ind j ih =>
      rw [Nat.pow_succ'] at e
      by_cases eq : i=j
      · subst i; omega
      cases j with
      | zero => omega
      | succ j =>
        have r := law j
        have f := law i
        have l := paired (k:=k+1) (lev i) (raiseLevel (lev j) {c//4}) (by rw [Nat.pow_succ']; omega)
        rw [l] at f
        by_cases adj : i=j
        · subst i
          exact center (k:=k) (q:={c//4}) (lev j) (by decide) (by omega)
        exact ih j (by omega) (i+1) (by rw [Nat.pow_succ']; omega) (by omega)
  rintro ⟨n,k,eq⟩
{end}    have p : 1 < a {('('+'n+1'+')') if depth else 'n'} + {t} := by
      have bnd (i : Nat) : {s} ≤ a i := by
        induction i with
        | zero => omega
        | succ i ih => have := law i; have := Nat.two_pow_pos (v i); omega
      have := bnd {('(n+1)') if depth else 'n'}
      omega
    cases k with
    | zero => rw [eq] at p; contradiction
    | succ k =>
      rw [Nat.pow_succ] at eq
{''.join('  '+line+chr(10) for line in use.splitlines())}      by_cases ord : {j} ≤ n
      · apply forbid (2*k+1) {j} n _ ord
        rw [Nat.pow_succ,Nat.pow_succ,Nat.pow_mul]
        change _ = 4^k*2*2
        omega
      · apply forbid (2*k+1) n {j} _ (by omega)
        rw [Nat.pow_succ,Nat.pow_succ,Nat.pow_mul]
        change _ = 4^k*2*2
        omega
'''+('' if depth else '  exact aux\n')

def plane(z,xs):
    _,s,m,b,r,u,v,t=z
    candidates=[]
    for a,l in itertools.product(range(1,49),range(1,17)):
        if math.gcd(a,l)>1:continue
        vals=sorted({a*x-l*b**i for i,x in enumerate(xs)})
        if len(vals)<=8:candidates.append((len(vals),a,l,vals))
    if not candidates:return None
    _,a,l,vals=min(candidates)
    pred=' ∨ '.join(f'{a}*a n+{max(0,-y)}={l}*{b}^n+{max(0,y)}' for y in vals)
    return ['affine',a,l,vals],f'''  have inv (n : Nat) : {pred} := by
    induction n with
    | zero => rw [ini]; decide +kernel
    | succ n ih =>
      rw [step,Nat.pow_succ]
      have := Nat.pow_pos (show 0<{b} by decide) (n:=n)
      split <;> omega
  rintro ⟨n,h⟩
  have := inv n
  omega
'''

def modular(z):
    _,s,c,d,e,m,t=z
    for p in range(2,65):
        seen=[]
        x=s%p
        while x not in seen:
            seen.append(x)
            x=(c*x*x+d*x+e)%p
        if any((x-t)%math.gcd(m,p)==0 for x in seen):continue
        dis=' ∨ '.join(f'a n % {p} = {v}' for v in seen)
        elim='rw [ih] <;> decide +kernel' if len(seen)==1 else 'rcases ih with '+' | '.join(['h']*len(seen))+' <;> rw [h] <;> decide +kernel'
        return ['mod',p,seen],f'''  have inv (n : Nat) : {dis} := by
    induction n with
    | zero => rw [ini] <;> decide +kernel
    | succ n ih =>
      rw [step]
      have red (x : Nat) : ({c}*x*x+{d}*x+{e})%{p}=({c}*(x%{p})*(x%{p})+{d}*(x%{p})+{e})%{p} := by
        simp only [Nat.add_mod, Nat.mul_mod,Nat.mod_mod]
      rw [red]
      {elim}
  rintro ⟨n,h⟩
  have := inv n
  omega
'''
def discover(z):
    xs=list(trace(z))
    for i,x in enumerate(xs):
        if z[0]=='bit':
            y=x+z[-1]
            if y.bit_count()!=1 or y.bit_length()%2==0:continue
            wit=f'{i},{y.bit_length()//2}'
        else:
            if x%z[-2 if z[0]=='poly' else 2]!=z[-1]:continue
            wit=str(i)
        if i>32:return None
        if z[0]=='poly':
            x=z[1]
            for j in range(i):
                x=z[2]*x*x+z[3]*x+z[4]
                if x.bit_length()>2048:return None
                xs[j+1]=x
        return 'hit',['index',i],prefix(xs,i)+f'  exact ⟨{wit},by rw [h{i}] <;> decide +kernel⟩\n'
    if z[0]=='bit':
        w=pairsearch(z,xs)
        if w:
            body=pairproof(z,xs,w)
            if body:return 'safe',w,body
        return None
    cand=plane(z,xs) if z[0]=='branch' else modular(z)
    if cand:return 'safe',*cand

def compile_all(data,stem):
    src='import Bridge\nset_option maxHeartbeats 3000000\nset_option maxRecDepth 8000\n'
    log=[]
    for i,z in enumerate(data):
        head,bad=spec(z)
        res=discover(z)
        if not res:
            log.append([i,z,'unknown']);continue
        kind,inv,body=res
        name=f'case_{i}'
        src+=f"theorem {name} {head} : {'¬ ' if kind=='safe' else ''}({bad}) := by\n{body}#print axioms {name}\n"
        log.append([i,z,kind,inv])
    P(stem+'.lean').write_text(src)
    P(stem+'.json').write_text(json.dumps(log,indent=1))
if __name__=='__main__':compile_all(json.loads(P(sys.argv[1]).read_text()),sys.argv[2])

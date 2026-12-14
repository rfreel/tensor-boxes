from pathlib import Path
import zipfile,json,hashlib,re,sys
def parse(s):
    l=[x.strip() for x in s.splitlines() if x.strip() and not x.strip().startswith('#')]
    if not re.fullmatch(r'msd_\d+',l[0]):return l[0]
    b=int(l[0][4:]);states={};out=[]
    if not 2<=b<=24:return 'radix'
    for line in l[1:]:
        if '->' in line:
            i,v=line.split('->')
            if not i.strip().isdigit() or not v.strip().isdigit():return 'not deterministic'
            assert int(i) not in states[u]
            states[u][int(i)]=int(v)
        else:
            u,o=map(int,line.split())
            assert u not in states
            states[u]={};out.append(o)
    if len(states)>24:return 'size'
    if min(out)<0:return 'negative label'
    if not all(set(v)==set(range(b)) for v in states.values()):return 'partial'
    ids=list(states)
    if states[ids[0]][0]!=ids[0]:return 'leading zero'
    labels=sorted(set(out))
    return dict(target='overlap',obs=[labels.index(x) for x in out],rules=[[[ids.index(states[u][j]) for u in ids] for j in range(b)]])
z=zipfile.ZipFile(sys.argv[1])
assert z.comment.decode()=='c3343cd54d753f6ecc741a92b8ef475f6a5031ea'
items=[]
for path in sorted(z.namelist()):
    if not path.startswith('Walnut-main/Word Automata Library/') or not path.endswith('.txt'):continue
    name=Path(path).stem
    s=z.read(path)
    a=parse(s.decode())
    print(name,hashlib.sha256(s).hexdigest(),a if type(a)==str else len(items)+10)
    if type(a)==dict:items.append(dict(group=name,**a))
Path('walnut.json').write_text(json.dumps(items[:60]))

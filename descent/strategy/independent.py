import re,hashlib,zipfile,sys,json,html,itertools
from pathlib import Path
path=Path(sys.argv[1])
def item(z,n):
    d=z['rules'][0]
    digits=[]
    while n:n,i=divmod(n,len(d));digits.append(i)
    s=0
    for i in reversed(digits):s=d[i][s]
    return z['obs'][s]
assert __debug__
archive=zipfile.ZipFile(path/'Walnut-Theorem-Prover.zip')
for z in json.load(open('walnut.json')):
    f=archive.read('Walnut-main/Word Automata Library/'+z['group']+'.txt')
    assert hashlib.sha256(f).hexdigest() in Path('walnut.tsv').read_text()
    # Evaluate transitions directly from the published state numbers, without reindexing.
    text=re.sub('#[^\n]*','',f.decode())
    b=int(re.search('msd_([0-9]+)',text)[1])
    states={int(i):(int(v),{int(j):int(t) for j,t in re.findall(r'(\d+)\s*->\s*(\d+)',a)}) for i,v,a in re.findall(r'(?m)^(\d+) +(\d+) *\r?\n((?:\s*\d+\s*->\s*\d+)+)',text)}
    lab=sorted({x[0] for x in states.values()})
    assert len(states)==len(z['obs'])
    queue=[next(iter(states))]
    while len(queue)<4096:
        queue=[states[x][1][j] for x in queue for j in range(b)]
    assert all(item(z,n)==lab.index(states[x][0]) for n,x in enumerate(queue[:4096]))
    print(z['group'],'4096 terms match')
for z in json.load(open('other.json'))[:4]:
    f=(path/(z['group']+'.txt')).read_bytes()
    nums=re.search(r'%S ([0-9,]+)',html.unescape(re.sub('<[^>]+>','',f.decode())))[1]
    seq=list(map(int,nums.strip(',').split(',')))
    assert [item(z,n) for n in range(len(seq))]==[x-min(seq) for x in seq]
    print(z['group'],hashlib.sha256(f).hexdigest(),len(seq),'terms match')

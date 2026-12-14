import re,collections,json,csv,hashlib
from pathlib import Path
read=lambda f:Path(f).read_text()
def results(m):
    text=read(m+'.log')
    assert not re.search('error|sorryAx|ofReduceBool|native_decide',text)
    out=set()
    for i,ax in re.findall(r"'audited(\d+)' (.*)",text):
        if '[' in ax:assert set(ax.split('[')[1].strip(']').split(', '))<={'propext','Classical.choice','Quot.sound'}
        else:assert ax=='does not depend on any axioms'
        out.add(int(i))
    return out
assert __debug__ and hashlib.sha256(Path('freeze.sha256').read_bytes()).hexdigest()=='08ac13b16cc39228aa9898e91353b8694c963e4bf02279f3a26ee750265b0a72'
for file,mods in [('run',['Core','Bridge','Controls','Link','Checked']),('partial',['Passed','Attached']),('after',['Revised','FinalBound'])]:
    for m in mods:assert m+' replay passed' in read(file+'.log')
assert results('Checked')=={0,1}
one,two=results('Attached'),results('FinalBound')
rows=json.loads(read('Blind.json'))
assert len(rows)==len({tuple(r[1]) for r in rows})==36 and one<=two=={r[0] for r in rows if r[2]!='unknown'}
assert read('Blind.json')==read('Revised.json')
assert not set(map(tuple,json.loads(read('dev')))) & set(tuple(r[1]) for r in rows)
def chunks(file):
    text=read(file+'.lean')
    return {int(i):p for i,p in re.findall(r'theorem case_(\d+) (.*?\n#print axioms case_\d+\n)',text,re.S)}
frozen=chunks('Blind')
assert chunks('Passed')=={i:frozen[i] for i in one}
with open('results.csv','w') as f:
 w=csv.writer(f)
 w.writerow(['id','input','frozen','after','evidence'])
 for i,z,k,*v in rows:
    w.writerow([i,json.dumps(z),k if i in one else ('unproved' if i in two else 'unknown'),k,json.dumps(v)])
for scope in [one,two]:
 print('accepted',len(scope),'of',len(rows))
 for family in ['bit','branch','poly',None]:
    print(family,collections.Counter((k if i in scope else 'unknown' if k=='unknown' else 'unproved') for i,z,k,*_ in rows if family==None or family==z[0]))
 print('hits at start',sum(1 for i,z,k,*p in rows if i in scope and k=='hit' and p[0][1]==0))

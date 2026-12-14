import subprocess,sys,json,concurrent.futures,pathlib,time,hashlib
from pathlib import Path
from audit import inspect,attach
def execute(cmd,log):
    try:
        with open(log,'w') as f:
            return subprocess.run(cmd,stdout=f,stderr=subprocess.STDOUT,timeout=100).returncode
    except subprocess.TimeoutExpired:return 124
def one(pair):
    i,z=pair
    name='F'+str(i)
    assert not Path(name+'.lean').exists()
    Path(name+'.input').write_text(json.dumps(z))
    ret=execute([sys.executable,'joint.py',name+'.input',name],name+'.search')
    if ret:return (i,z['group'],'search failure',ret)
    c=json.loads(Path(name+'.json').read_text())
    count,hit=inspect(z,c)
    if not c:return (i,z['group'],'unknown',count,hit)
    Path('B'+str(i)+'.lean').write_text(attach(z,name))
    for mod in [name,'B'+str(i)]:
        ret=execute(['lean','-o',mod+'.olean',mod+'.lean'],mod+'.log')
        if ret:return (i,z['group'],'proof failure',mod,ret)
        log=Path(mod+'.log').read_text()
        assert 'sorryAx' not in log and 'depends on axioms' in log
        ret=execute(['leanchecker',mod],mod+'.replay')
        if ret:return (i,z['group'],'replay failure',mod,ret)
    return (i,z['group'],'pass',count,len(c['colors']),c['m'],len(c['obs']) if 'obs' in c else len(z['obs']),max(c['pi'])+1)
if __name__=='__main__':
    assert __debug__
    cases=json.load(open('cases'))
    assert len(cases)==24 and len(set(json.dumps((x['obs'],x['rules'])) for x in cases))==24
    with concurrent.futures.ThreadPoolExecutor(4) as pool:
        for r in pool.map(one,enumerate(cases)):print(json.dumps(r),flush=True)

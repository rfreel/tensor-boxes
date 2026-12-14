import json,subprocess,sys,os,concurrent.futures
from pathlib import Path
from audit import attach
def cmd(args,file):
    with open(file,'w') as out:
        try:return subprocess.run(args,stdout=out,stderr=subprocess.STDOUT,timeout=90).returncode
        except subprocess.TimeoutExpired:return 124

def bind(z,name,mode,wit):
    if mode=='joint':return attach(z,name)
    src=attach(z,name).split('theorem attached')[0].replace('Fin '+str(len(z['obs']))+' := '+''.join([]),'Fin '+str(len(z['obs']))+' := ')
    src=src.replace('import '+name,'import '+name+'\nopen Joint').replace('open Joint\nopen Joint','open Joint')
    b=len(z['rules'][0])
    src=src.replace('def ruleB (r : Fin 1)','def ruleB (_r : Unit)').replace('def viewB (u : A)','def viewB (u : A)')
    src=src.replace('def viewB (u : Fin '+str(len(z['obs']))+') : Fin '+str(len(z['obs'])),'def viewB (u : Fin '+str(len(z['obs']))+') : Nat')
    claim='¬ Overlap stream n p' if mode=='synth' else f'Overlap stream {wit[0]} {wit[1]}'
    args='(n p : Nat) (hp : 0<p)' if mode=='synth' else ''
    invocation='observed n p hp' if mode=='synth' else 'refutation'
    return src+f"""
def stream (j : Nat) := viewB (build base 0 ruleB (fun _ => ()) 0 j)
theorem checked {args} : {claim} := by
  have rt : ruleB=(fun (_ : Unit) (i : Fin {b}) => D i.val) := by
    funext r i x
    cases r
    exact (show ∀ (i : Fin {b}) (x : A), ruleB () i x=D i.val x by decide +kernel) i x
  have vt : viewB=view := by
    funext x
    exact (show ∀ x, viewB x=view x by decide +kernel) x
  unfold stream
  rw [rt,vt]
  exact {invocation}
#print axioms checked
"""

def trial(pair):
    i,z=pair
    name=f'E{i}';log=[name,z['group']]
    assert not Path(name+'.lean').exists() and not Path(name+'.json').exists()
    Path(name+'.input').write_text(json.dumps(z))
    rc=cmd([sys.executable,'synth.py',name+'.input',name],name+'.txt')
    if rc:return log+['unknown','search',rc]
    data=json.loads(Path(name+'.json').read_text())
    if data is None:return log+['unknown','empty']
    mode=data.get('mode','joint')
    from itertools import product
    w=[0]
    for _ in range(16):
        w=[d[x] for x in w for d in z['rules'][0]][:8192]
        if len(w)>=8192:break
    w=bytes(z['obs'][a] for a in w)
    if mode=='hit':
        n,p=data['witness']
        assert w[n:n+p+1]==w[n+p:n+2*p+1] and n+2*p<len(w)
    else:
        for p in range(1,129):
            assert not any(w[n:n+p+1]==w[n+p:n+2*p+1] for n in range(len(w)-2*p))
    Path('V'+str(i)+'.lean').write_text(bind(z,name,mode,data.get('witness')))
    for module in (name,'V'+str(i)):
        for action,args in [('lean',['lean','-o',module+'.olean',module+'.lean']),('replay',['leanchecker',module])]:
            file=module+'.'+action+'log'
            ret=cmd(args,file)
            if ret:return log+['unknown',mode,module,action,ret]
            if action=='lean':
                text=Path(file).read_text()
                assert 'axioms' in text and not any(k in text for k in ['sorryAx','ofReduceBool','native_decide','error:'])
    return log+[mode,data.get('strategy'),data.get('width'),data.get('witness')]
if __name__=='__main__':
    tasks=json.load(open(sys.argv[1]))
    assert __debug__
    with concurrent.futures.ThreadPoolExecutor(3) as ex:
        for row in ex.map(trial,enumerate(tasks,int(sys.argv[2]))):print(json.dumps(row),flush=True)

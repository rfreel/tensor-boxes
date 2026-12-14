from pathlib import Path
def source(path):
    return '\n'.join(x for x in Path(path+'.lean').read_text().splitlines() if not x.startswith(('import ','#print axioms')))+'\n'
out=source('Kernel')+source('Lift')
for i,b,m in [(101,2,3),(103,2,5),(106,3,4),(107,3,5),(111,4,5)]:
    out+=f'namespace Case{i}\n'+source('T'+str(i))+source('A'+str(i))+f'#print axioms published_{b}_{m}\nend Case{i}\n'
Path('Five.lean').write_text(out)

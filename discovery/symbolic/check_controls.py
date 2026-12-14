from independent import parse,load,reduce_poly,complete
from pathlib import Path

out='import Answers\nopen Box\n'
for i,(m,g,c) in enumerate(zip(load('laws'),load('goals'),load('certs'),strict=True)):
    # Change the root property by one, and perturb a relevant coordinate
    # of both the update and the merge by one.
    inv=[parse(p,{}) for p in c['polys']]
    ideal=complete(inv)
    assert reduce_poly(parse('('+g+')+1',{}),ideal)
    both=complete(inv+[parse(p.replace('x','y'),{}) for p in c['polys']])
    for tag,h in [('first',ideal),('fork',both)]:
        env={'x'+str(j):parse(v,{}) for j,v in enumerate(m[tag])}
        for j in range(len(env)):
            mutated=env|{'x'+str(j):parse('('+m[tag][j]+')+1',{})}
            if any(reduce_poly(parse(p,mutated),h) for p in c['polys']):
                print(i,tag,'wrong coordinate rejected',j)
                break
        else: raise AssertionError('no mutation rejected')
    out+=f"""
namespace T{i}
def damaged : Law St := {{box with fuse := fun k _ _ => outside k}}
theorem rejectMerge : ¬ Closed damaged inv := by
  intro h
  have a := h.base 0 0 0 0
  exact proper 0 (consequence _ _ (h.fuse _ _ _ a a))
theorem rejectWrong : ¬ Holds box (fun k x => ¬goal k x) := by
  intro h
  exact h 0 (.leaf 0 0 0) (claim _ _)
end T{i}
"""
Path('Controls.lean').write_text(out)

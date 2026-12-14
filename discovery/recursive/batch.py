"""Batch the predeclared single-start domain without failing on the first unsupported file."""
import sys
import json
from pathlib import Path
from cases import suite
from prooftrail.model.parser import load_specification
from bridge import generate
from Oracle import make

def eligible():
    return [p for p in suite() if isinstance(p,int) or len(load_specification(p).system.initial_states())==1]

if __name__=='__main__':
    cases=eligible()
    if sys.argv[1]=='input': generate(cases)
    elif sys.argv[1]=='challenge': make(cases)
    elif sys.argv[1]=='audit':
        names=json.loads(Path('comparator.json').read_text())['theorem_names']
        for i in range(len(cases)):
            names.extend(f'M{i}.{n}' for n in ('auxiliary','exactRows'))
        Path('Audit.lean').write_text('import Answers\n'+''.join(f'#print axioms {n}\n' for n in names))

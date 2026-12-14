from pathlib import Path
s=Path('engine.py').read_text()
a,b=s.split('def modular(z):')
b=b.replace('rw [ini]; decide +kernel','rw [ini] <;> decide +kernel')
b=b.replace("rcases ih with {' | '.join(['h']*len(seen))} <;> rw [h] <;> decide +kernel","{elim}")
b=b.replace("        return ['mod',","""        elim='rw [ih] <;> decide +kernel' if len(seen)==1 else 'rcases ih with '+' | '.join(['h']*len(seen))+' <;> rw [h] <;> decide +kernel'
        return ['mod',""")
Path('revised.py').write_text(a+'def modular(z):'+b)

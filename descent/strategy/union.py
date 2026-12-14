import json,subprocess
from pathlib import Path
from audit import attach
data=json.load(open('latin.json'))
z=dict(target='overlap',obs=list(range(5)),rules=[x['rules'][0] for x in data])
Path('Switch.input').write_text(json.dumps(z))
subprocess.run(['python3','synth.py','Switch.input','Switch'],check=True)
if json.load(open('Switch.json')):
    print('candidate')
    Path('SwitchBind.lean').write_text(attach(z,'Switch'))

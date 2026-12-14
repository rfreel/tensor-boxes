import re
from pathlib import Path
src=Path('Blind.lean').read_text().splitlines(True)
err={int(m) for m in re.findall(r'^Blind.lean:(\d+):\d+: error',Path('Blind.log').read_text(),re.M)}
bad=set()
for i,line in enumerate(src,1):
    if line.startswith('theorem case_'):cur=int(line.split('_')[1].split()[0])
    if i in err:bad.add(cur)
assert err and bad
print('failed',sorted(bad))
def filter_src(text,pattern):
    keep=True
    for line in text.splitlines(True):
        match=re.match(pattern,line)
        if match:keep=int(match[1]) not in bad
        if keep:yield line
Path('Passed.lean').write_text(''.join(filter_src(''.join(src),r'theorem case_(\d+)')))
Path('Attached.lean').write_text(''.join(filter_src(Path('Bound.lean').read_text().replace('import Blind','import Passed'),r'def transition(\d+)')))

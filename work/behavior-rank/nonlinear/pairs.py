"""Independent unary oracle. A repeated pair fixes the entire remaining orbit."""
import json
import sys
from collections import Counter


def same(x, y, obs, step):
    seen = set()
    while (x, y) not in seen:
        if obs[x] != obs[y]:
            return False
        seen.add((x, y))
        x, y = step[x], step[y]
    return True


hist = Counter()
for index, line in zip(range(4096), sys.stdin, strict=True):
    row = json.loads(line)
    o, t = divmod(index, 256)
    if len(row) != 15 or row[:2] != [o, t] or any(type(v) is not int for v in row):
        raise ValueError(index)
    states = range(4)
    obs = [(o >> i) & 1 for i in states]
    step = [(t >> (2*i)) & 3 for i in states]
    signatures = [tuple(same(x, y, obs, step) for y in states) for x in states]
    count = len(set(signatures))
    d = (count - 1).bit_length()
    labels = row[3::3]
    if row[2] != d or any(b < 0 or b >= 2**d for b in labels):
        raise ValueError(("width", row))
    if row[4::3] != obs or row[5::3] != [labels[y] for y in step]:
        raise ValueError(("read or step", row))
    for x in states:
        for y in states:
            if (labels[x] == labels[y]) != signatures[x][y]:
                raise ValueError(("kernel", row, x, y))
    hist[count] += 1
print("Passed", hist.total(), "machines. Counts by class count", sorted(hist.items()))

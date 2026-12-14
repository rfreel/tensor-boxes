import json
import re

D = json.load(open("/tmp/corpus"))
for filt in [
    r"linear rec|constant coeff|linrec",
    r"\ba\(n *- *1\)",
    r"\ba\(2\*?n",
    r"\bg\.?f\.?\s*[:=]",
    r"\bfibonacci\b",
    r"\bpell\b",
    r"\blucas\b",
    r"\bdivisible\b",
    r"\bmod\b",
]:
    a = [s for s in D.values() if re.search(filt, s, re.IGNORECASE)]
    print(
        filt,
        len(a),
        {
            p: sum(bool(re.search("^%F .*conject.*" + p, s, re.IGNORECASE | re.MULTILINE)) for s in a)
            for p in [r"a\(n *- *1", r"a\(2\*?n", r"mod|divis", r"\^n", r"\bg\.?f"]
        },
    )

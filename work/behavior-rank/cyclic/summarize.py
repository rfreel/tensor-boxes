import csv
from itertools import groupby
from statistics import median
import sys

for key, rows in groupby(csv.DictReader(sys.stdin), lambda r: (r['n'], r['sensors'])):
    samples = list(rows)
    if [int(r["trial"]) for r in samples] != list(range(1, 8)):
        raise ValueError("incomplete trial group")
    g, e, enc = (median(float(r[k]) for r in samples)
                 for k in ['gcd_ns', 'elimination_ns', 'encode_ns'])
    print(f"| {key[0]} | {key[1]} | {g:.1f} | {e:.1f} | {e/g:.2f} | {enc:.1f} |")

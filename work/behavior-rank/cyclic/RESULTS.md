# Evidence for the cyclic specialization

## Proof scope

[Cyclic.lean](Cyclic.lean) was checked separately with Lean 4.37.1 and
Mathlib. The four directly imported sources matched tag v4.37.1 at
58f6e1abecd1dd1ec62c854c5c1d0aa266502bcf. See [the replay](lean-check.txt).
The seven axiom reports list only propext, Classical.choice and Quot.sound.
Changing the divisibility criterion to False caused Lean to reject the file.

| Declaration | Statement checked |
|---|---|
| cyclic_rank, single_rank | Dimension of the span of all polynomial shifts modulo the cyclic modulus |
| recovery | Agreement of every pair of dual states on a target iff the common divisor divides it |
| onto, same_code | Restriction to the row space reaches every label and has exactly the probe equivalence relation |
| minimal, width | Labels inject into every sufficient code type and their vector space has the stated dimension |

The [written proof](README.md) connects masks and raw readings to this model.
Lean does not verify the array representation, affine offset handling,
specific probe ordering, C or Python, benchmark, or ATG and RTT applications.
This Mathlib experiment does not add a dependency to the trusted bundle.

From a Mathlib v4.37.1 checkout with its compiled dependencies available,
run the following with an absolute path to this directory.

```sh
lake env bash "$CYCLIC/check-lean.sh"
```

## Finite checks

From this folder run the following on Linux with GCC and Python 3.10+.

```sh
bash run.sh > fresh.csv
python3 summarize.py < fresh.csv
```

* Zero width discrepancies in 8,190 single masks (n=1 through 12)
  and 21,844 ordered pairs (n=1 through 7). This independently reruns
  the reported single-mask comparison. The two counts are separate
  families. Every case checks the packed C result, Python polynomial
  result, explicit binary elimination and the unchanged parent verifier.
* On all pairs through n=5, 37,448 state cases checked full periods,
  record decoding, both coordinate systems and sections. Another 37,448
  target cases checked the divisibility decision on the zero fiber and
  verified ambiguous witnesses against direct rotations.
* 147 packed cases at 21 dimensions through 4096 include empty sensors
  and limb boundaries. The C divisor and label were matched against Python
  throughout, with elimination through 513 in this family.
  The 120-bit biased controls gave widths 3, 60, 120 and 0.
* Ten negative checks rejected wrong probes, step, section, action,
  short and inconsistent records, zero dimension, dirty padding,
  excessive dimension and a missing sensor buffer. The native library
  also passed with address and undefined-behavior sanitizers.
* The original parent experiment and its supplementary 32,768-machine
  enumeration were replayed separately. Both historical node-cap misses
  remain UNKNOWN. The original CI locally passed freeze hashes, 49
  mutants and 128 abstention patterns, then returned UNKNOWN at the
  4.36.0 pin on the 4.37.1 host. No change to the pin. The repository
  workflow tests the archived bundle independently. External review,
  sealed custody and promotion of this experiment remain UNKNOWN.

## Native measurement

[Raw samples](timings.csv) from [bench.c](bench.c). Intel Xeon Platinum
8573C, Linux x86-64, GCC 14.2.0, -O3 -march=native, separate translation
units without LTO. Each cell is the median of seven warm batch means,
in elapsed nanoseconds per case. Ratio is elimination median divided by
GCD median. Encoding measures a state with a precomputed divisor.

| n | Sensors | GCD ns | Elimination ns | Ratio | Encode ns |
|---:|---:|---:|---:|---:|---:|
| 32 | 1 | 131.0 | 1040.5 | 7.94 | 73.7 |
| 32 | 4 | 242.5 | 3079.8 | 12.70 | 73.6 |
| 120 | 1 | 574.6 | 15754.0 | 27.42 | 259.2 |
| 120 | 4 | 1184.2 | 55587.2 | 46.94 | 251.9 |
| 256 | 1 | 1906.5 | 82682.9 | 43.37 | 847.9 |
| 256 | 4 | 2344.2 | 182301.3 | 77.77 | 575.1 |
| 512 | 1 | 3710.6 | 279630.5 | 75.36 | 1202.8 |
| 512 | 4 | 4243.4 | 503442.2 | 118.64 | 1185.6 |
| 1024 | 1 | 9450.5 | 1433867.8 | 151.72 | 2567.3 |
| 1024 | 4 | 13076.0 | 3574896.7 | 273.39 | 2698.2 |

Each size and sensor count has 24 fixed synthetic inputs in equal groups
of zero, antipodal pairs, dense masks and a repeated dense mask (one copy
when there is only one sensor). The generator and seed are in the source.
The comparator generates shifts on demand and stops at full rank.
Each input must agree before timing. The clock is CLOCK_MONOTONIC.
Warm-up doubles each repetition count until a batch takes at least 3 ms.
Width order alternates. No CPU pinning. Process startup, data generation,
Python, certification, learning and full history reconstruction are excluded.
Ratios apply to this mixture and these implementations only. No claim of
a lower bound on runtime or of benefit on every individual input.

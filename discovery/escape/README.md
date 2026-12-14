# When constant divisors fail

The new Lean result is a separation between two witness languages. For
every even integer base b greater than 1, any finite list of possible
divisors and any time horizon N, there is an n>N such that b^n+1 is
composite but has no divisor greater than 1 in that list. A single
symbolic divisor rule succeeds on those missed terms. See finiteFailure
and escapeAll in Answers.lean and the proofs in Escape.lean.

## Mechanism

1. The previous engine.py is unchanged. Its successful covers use
   fixed divisors. A gap only triggers search. A failed search cannot
   prove an impossibility.
2. solve.py probes geometric exponent shifts by reducing X^d-1 modulo
   kX+1 over the rationals. With k=1 the remainders are -2 and 0.
   This generates n=a(1+2q) with positive a,q and divisor b^a+1.
   The Lean periodSearch independently tests at -1. searchCertified
   proves minimality among positive strides for this universal template.
   The solver searches up to 8, with no per-case change.
3. The recursive tensor evaluates to the base raised to the tree weight.
   tensorRule permits any positive-weight subtree as the source of a.
   Strong induction proves the new exponent language is exactly the
   positive numbers other than powers of two. notPeriodic proves that
   no eventually periodic recognizer can express that exact set.
4. For the separation proof, a divisor p>2 of x+1 cannot recur on
   x^(2q)+1 because x^(2q) is 1 modulo p. Even b removes p=2.
   Induct on the maximum allowed divisor and start with base b^3.
   Sufficiently late successive squarings then miss every listed
   divisor while the factor corresponding to multiplier 3 still works.
5. Search inside b for c^e=b with e in the inferred multiplier class.
   A match gives c^n+1 as a proper factor even on powers of two.
   Training bases 8, 64, 216 and 1000 all had such a match. Their
   proposed minima were artificial negative controls. No credit as
   external conjectures. Base 2 is a known cover control.

The geometric substitution, fixed-divisor obstruction theorem, proof
schemas and root search were designed here before the draw. The solver
learns a stride and witnesses in this supplied grammar. It does not
invent arbitrary languages or synthesize the generic proof. The
impossibility concerns fixed divisors, not every modular algorithm.
No priority claim for the elementary number theory. All synthesis
uses symbolic algebra and finite residue arithmetic, not tree traces.

## External results

The last four tests all passed the universal compositeness direction.
The smaller coefficient 1 still needs a prime at b^(2^s)+1 for some
s to prove the proposed minimum. There are other smaller coefficients
as well. No open minimum was settled.

| Base | Proposed minimum | Learned fixed divisors | Number of remaining coefficients listed |
|---|---|---|---|
|86|28|3,29|2|
|68|22|3,23|2|
|168|9244|13,5,17,73|72|
|122|40|3,41|2|

The source already supplies the covers. They are withheld from inference.
The previous bases 144,104,174,92 retained their upper bounds. For 174
the previous outstanding coefficient 4 does not fit the new rule.
All four new rows passed through the same code. In the supplementary
scan, secondary.py passes the 78 listed outstanding coefficients to the
same search function with factorization caching in a temporary directory.
Only (168,4174) had a complete raw cover, by 167. The exact challenge
divides by gcd(k+1,b-1)=167. Tests.lean proves the guard rejects it and
the factor disappears at n=1. No secondary solve. The 78 probes are
diagnostics and are not counted as comparator theorems.

## Selection and evidence

Wikiversity contributors, Sierpinski conjectures, CC BY-SA, unchanged
snapshot in evidence/source.html. History and attribution at
https://en.wikiversity.org/w/index.php?title=Sierpinski_conjectures&oldid=2573214
Status means listed on that page, not independently guaranteed current.
We selected the domain and exclusions. The external table determined
all four eligible cases. Data existed locally from the previous trial.
Only the count of eligible rows was inspected here before freezing.
The BLS-checked drand default round 6726556 determined order only.
The second HTML parser reproduced the set. Audit samples 86 and 37
match inclusion and exclusion respectively. No independent administrator,
trusted timestamp, training-data exclusion or external human review.
freeze.sha256 digest fb5d7db3abf69c3d7d8172e12ea03e55da95f4d034893893a331c61720c58a9f

## Verification and reproduction

Lean 4.36.0 Linux. For direct replay run
    leanchecker --silent --from-export solution.ndjson
For the full run use bash replay.sh with SymPy 1.14, beautifulsoup4,
py_ecc 8, git, bubblewrap and user namespaces. Use only with trusted
sources. Challenge placeholders are separated from solution proofs.
The authored comparison checks 108 named statements including controls
and applications. Two clean builds and one export replay passed six
kernels each. See evidence/pass1.log, pass2.log, replay.log and axioms.
Tests.lean is supplemental. The prior environment blocked the stock
sandbox. isolated.sh retains the workaround with the built-in sandbox
off inside an outer read-only project and isolated network namespace.
It is not an official OpenAI run. Comparator reference
https://github.com/openai/math/tree/main/lean/ComparatorChallenges

Wrong statement, admission, and corrupted modulus-period pair were
rejected. Tests.lean also rejects odd-base generalization and stride 3.
The independent integer audit checked 3201 factor applications.
Ruff and Biome ran. The full ten-linter suite was unavailable.
Hash links are local integrity checks, not authenticated timestamps.

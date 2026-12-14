# The four-site path and collective filtering

## Result and scope

For the real Verstraete tensor G in order A,L,M,T take 2G to have coefficients (11,11,9,9,2,2) on (0000,1111,0011,1100,0101,1010) and zero elsewhere. Normalize inputs and postselected outputs. Entropies are in bits. The target is the regularized lower quantum functional with weights 1/3 on A, AL, T. The single-block value of a filtered state on n copies is 2^((S_A+S_AL+S_T)/3). The dimension ceiling per copy is 2^(4/3). It is the representation value because the nonzero determinant of the middle flattening, raised to power k, pairs with simultaneous rectangular Schur types (k,k,k,k) in the middle and (2k,2k) on the endpoints. The alternating volume covector on each four-dimensional side transforms by the determinant, which restricts on either local factor to the determinant squared.

The arguments below give an exact reduction, a restricted impossibility theorem and a necessary condition. They do not decide the unrestricted problem.

## 1. A single entropy and real projections suffice

Write s=S_AL/n. Purity and subadditivity give 2s-2 ≤ (S_A+S_T)/n ≤ 2. Thus reaching the ceiling is equivalent to s tending to 2. Each one-site entropy must then be n-o(n). Tensoring filters adds entropies, so a subsequence approaching the target suffices by superadditivity. Singular square maps with nonzero output can be approximated by invertible ones by continuity, and local isometric embeddings change no cut entropy.

**Type reduction.** Fix any block of n copies and any filters. Choose a subset of sites to replace by projections. Repeat this fixed experiment r times. At each selected site take a singular value decomposition and ignore the output unitary. On the output measure the type (multiplicities of indices) in the singular basis. There are at most (r+1)^(2^n) outcomes per site. On a given type the tensor power of the diagonal positive factor is scalar, so on nonzero branches this measurement is equivalent up to local isometry to projecting the unfiltered input at that site onto the corresponding right singular subspace of strings. This does not change the maps at unselected sites.

Each sequential local measurement decreases average pure-state cut entropy by at most the Shannon entropy of its outcome conditional on previous outcomes. Indeed, the ensemble on the opposite side has the previous reduced state as its average, and the entropy of mixing is at most the outcome entropy. A branch therefore retains at least r S_AL minus 4·2^n log₂(r+1) bits. Take r to infinity for each fixed n first. No uniformity in n or lower bound on branch probability is used.

**Real reduction.** For a normalized complex output y, the equal mixture of y and its conjugate has the same density matrix as the ensemble of its normalized real and imaginary parts weighted by squared norms, dropping zero parts. After partial trace, concavity and the mixing bound give one real branch of middle entropy at least S_AL(y)−1. Expanding four complex filters into real and imaginary matrices expresses either part as a signed sum of eight products of real maps on G^n. A four-party GHZ state of local dimension eight implements the sum by applying the corresponding maps on each label, absorbing signs at A and erasing the labels coherently. This is a linear restriction, not a probabilistic mixture.

Nine extra copies suffice. To make one binary GHZ, first obtain EPR pairs on AL, AM and AT from three copies. Fix the two unused bits to 00 for AL and AM, and LM to 01 for AT. The resulting matrices for 2G have determinants 99,22,−18, so real invertible maps give EPR pairs. At A retain only equal triples and output the common bit. Three binary GHZ states supply eight labels. Pad output maps with zeros to make square matrices if needed. Apply the type reduction over the reals to this entire real block. The one-bit loss and nine extra copies are negligible as the original n grows.

Hence the unrestricted question is equivalent to existence of four real orthogonal projections on n-qubit sites such that the nonzero normalized projection of G^n has middle entropy 2n−o(n). All four ranks necessarily exceed or equal 2^(n−o(n)). This does not impose nonnegative matrix entries.

## 2. Quantitative restriction on every pair of filters

Fix any pair i,j. Write D=2^n and let P,Q be projections on the pair. Direct contraction gives each normalized single-copy pair state as (1−γ)I/4 + γ|Φ⟩⟨Φ| with a maximally entangled Φ. For AL,MT take γ=99/103 and for AM,LT take γ=22/103, using Φ=(00+11)/√2. For AT,LM take γ=−18/103 and Φ=(01−10)/√2. See check.py for exact matrix checks.

After a basis change the joint success probability is τ(Pᵀ D_γ^⊗n(Q)), with normalized trace τ and D_γ(X)=γX+(1−γ)tr(X)I/2. For negative γ compose D_|γ| with D_−1, the spin flip X ↦ j Xᵀ j† for j=[[0,1],[-1,0]]. Its nth tensor power is global transpose followed by unitary conjugation and preserves projection ranks. Corollary 14 of Cubitt, Kastoryano, Montanaro and Temme (https://arxiv.org/pdf/1504.06143) with both exponents 1−|γ| yields

    p_pair ≥ [(rank P / D)(rank Q / D)]^(1/(1−|γ|)).

The sum of log rank deficits is at most mn(2−s) where m=1 for AL,MT by subadditivity on that side, and m=2 for cross pairs by bounding the sites separately. This applies to the final state even when other sites filter as well. Set k=m/(1−|γ|).

Normalize the remaining two filters U,V to operator norm one and put b=(log₂ κ(U)+log₂ κ(V))/n, with κ the spectral condition number. The joint success probability p satisfies

    −log₂ p / n ≤ k(2−s) + 2b

since the remaining two maps have product minimum singular value 2^(−nb). All sites act on separate systems. For 0<a<1 the input middle squared singular values per copy are (100,1,1,1)/103. No individual unnormalized singular value increases under contractions on the two sides. Bounding Shannon entropy by Rényi entropy of order a gives

    (1−a)s ≤ B(a) − a log₂ p / n,
    B(a)=log₂(100^a+3)−a log₂(103).

Combine and rearrange to obtain

    s ≤ [B(a)+2ka+2ab]/[1−a+ka].

This holds for arbitrary complex filters on i,j by the type reduction on those two sites alone. Indeed, repeat the fixed block, keep U,V as tensor powers so b does not change, and take r to infinity in the high-entropy branch bound. If either passive filter is singular, the condition-number bound is vacuous. The two-active-site case uses passive identity maps.

For b=0 or asymptotically b→0 the per-copy ceilings are strictly below 2.474 for AL or MT, 2.290 for AM or LT, and 2.284 for AT or LM. The script evaluates a=0.153, 0.335, 0.339 respectively using validated ball arithmetic. No optimization assumption enters.

For saturation send s to 2 at fixed a first. Then send a down to zero. Every pair of local filters must obey

    liminf b ≥ log₂(103/(4√10))/2 = 1.512768239869768...

The minimum over six pairs obeys the same bound. Thus even the product of the two smallest condition numbers must grow exponentially. This is necessary only. Orthogonal projections have infinite condition number when singular.

## 3. Failure of a tempting extension

On one copy fix A,L,M to 0,1,1. All pair events have positive probability, yet the three-way event has zero probability because both 0110 and 0111 vanish. Replace the M bra by (⟨1|+ε⟨0|)/√(1+ε²). Only 0101 survives. Success is ε²/[103(1+ε²)] and the normalized result is product for any positive ε. Tensor this example with identity operations on n−1 copies. All three ranks are half the local dimension and joint success can be arbitrarily small while pair probabilities stay bounded below. The resulting middle entropy is only (n−1) times the input single-copy entropy. This defeats a lower bound on success from ranks alone and does not defeat the conjecture.

The missing result is a bound on the normalized singular spectrum for four large real product projections, or a construction reaching the entropy ceiling. The spectral-point theorem for non-crossing upper functionals (Vrana and Zuiddam, https://arxiv.org/pdf/2611.34664, Theorem 6.8) does not by itself supply such a lower-functional construction.

## Reproduction and scope

Run python check.py and python test.py with assertions enabled. Dependencies are python-flint 0.9.0, SymPy 1.14.0 and NumPy 2.3.5. Exact contractions, ball evaluations and the counterexample are in check.py. The randomized experiments in test.py only stress-test the entropy arguments at small sizes. The proofs are analytic and have no Lean or independent peer review here.

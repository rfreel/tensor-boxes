# Strict two-copy separation on the four-site path

## Statement

Use Verstraete et al., Theorem 2 (https://arxiv.org/pdf/quant-ph/0109033) in order A,L,M,T. For G = G(10,1,1,1), write the AL by MT flattening as
G = I + (9/2) vvᵀ with v = (1,0,0,1)ᵀ. Thus 2G has entries 11 on 0000,1111, 9 on 0011,1100 and 2 on 0101,1010, and zero elsewhere.

For n copies grouped by site define F_n as the supremum of 2^((S_A+S_AL+S_T)/3) over four independent local GL(2^n,C) transformations followed by normalization. Entropies use bits. Continuity allows nonzero singular-filter outputs and limits of normalized orbits. This is the lower quantum functional for the uniform path distribution. For background and the prior upper/lower separation see Botero et al., https://arxiv.org/abs/2604.18283. No novelty claim is required.

**Theorem.** F_1 < 2.066 and F_2 > 4.620. In particular F_2 > F_1².

## Universal upper bound

Rescale each filter to determinant one, which only rescales the tensor. Let X = P G Qᵀ, with P and Q each a product of two such filters under Kronecker multiplication. Put j = [[0,1],[-1,0]], J = j ⊗ j and X♯ = J Xᵀ J. Transpose here never conjugates. Since Uᵀ j U = det(U) j, we have P♯ = P⁻¹ and likewise for Q and their transposes. J is real orthogonal, symmetric and involutory. Jv=v gives G♯=G.

Consequently tr(X♯X) = tr(G²) = 103. By Cauchy-Schwarz on entries and invariance of singular values under sharp, ||X||_F² ≥ 103. Also

    X − (X♯)⁻¹ = P (G − G⁻¹) Qᵀ.

G has eigenvalues 10,1,1,1, so the difference has rank one. Write s₁ ≥ ... ≥ s₄ > 0 for the singular values of X. The singular values of Y=(X♯)⁻¹ are 1/s₄,...,1/s₁. On the intersection of ker(X−Y) with the bottom three right singular directions of Y, dimension at least two, X agrees with Y and has operator norm at most 1/s₃. The min-max principle gives s₃ ≤ 1/s₃, so s₄ ≤ s₃ ≤ 1.

In the middle Schmidt distribution the last two entries therefore have total mass q ≤ 2/103. Splitting into two pairs bounds entropy by h₂(q)+1, where h₂ is binary entropy. Since 2/103 < 1/51 < 1/2 and 51^2550 < 2^357 50^2500, h₂(q) < 7/50. Both endpoint entropies are at most one. Thus F_1 ≤ 2^((3+h₂(2/103))/3) < 2^(157/150) < 2.066. The uniform bound survives limits.

## Integer witness

filters.json contains four integer matrices in A,L,M,T order, rows indexing outputs. Each local basis is 00,01,10,11 in copy order. Scalar normalization cancels. Run python verify.py (standard library only). It checks invertibility and contracts the sparse input directly. For each cut it forms an integer Gram matrix B, trace t, and computes the characteristic polynomial by Newton identities. For D=2^32 the number of eigenvalues of B/t above q/D equals the positive root count of det((x+qt)I−DB). Its roots are real, so Descartes sign variations count positive roots exactly, including multiplicities, ignoring zero coefficients. This follows by applying the rule to both signs of x and using that the sum of the two variation counts is at most the degree after removing zero roots.

Bisection gives l/D ≤ p ≤ r/D for every probability. With N=4096, the integer bit length of r^N−1 equals ceil(log₂(r^N)). Therefore the contribution −p log₂ p is at least (l/D)(32−ceil(log₂(r^N))/N), including p=0 by continuity. Summing and rounding down gives respective lower bounds 1.971965, 2.680656, 1.971955 bits. Their sum exceeds 6.624. Hence F_2 > 2^(276/125) > 4.620 > 2.066².

independent.py uses a separate dense Kronecker construction, a basis permutation and validated Arb eigenvalue enclosures at 768 bits. It verifies F_2 > 4.62126 for this same witness. No optimizer output enters either checker except the integer matrices. algebra.py checks the fixed identities and thresholds and stress-tests random inputs. These are mathematical arguments and executable certificates, not a Lean formalization or outside peer review.

## Asymptotic obstruction

The per-copy limit exists by superadditivity of log F_n under product filters and the dimension bound. Repeating the witness gives a lower bound 2.14971189. The representation value is 2^(4/3). Indeed the degree-four middle determinant does not vanish, and its kth power transforms by det^k on each four-dimensional side and det^(2k) on each individual two-dimensional site. In the symmetric tensor dual this functional is supported on the simultaneous rectangular Schur types (k,k,k,k) in the middle and (2k,2k) at the endpoints. Equivalently antisymmetrize each block of four middle indices on each side. The resulting covector is a determinant on each block, so pairing with G to power 4k gives a nonzero multiple of det(G)^k. Those normalized shapes reach all dimension bounds.

Here is a restriction on every possible saturating sequence. Work with the unnormalized matrix W=(2G) to Kronecker power n in paired copy order, absorbing regrouping permutations into left and right filters L,R. Set X=L W Rᵀ and Z=|L| W |R|ᵀ using entrywise modulus. Write C=||Z||_F/||X||_F ≥ 1. Then

    S_AL ≤ n log₂(283/81) + 2 log₂ C.

Proof. Split each copy into three disjoint blocks, singleton 01, singleton 10, and matched {00,11}. The singleton weights are 2, and the matched block K has diagonal 11 and off-diagonal 9. For each block sequence b with m matched positions, let L_b,R_b be the restricted columns, and set X_b = 2^(n−m) L_b K^⊗m R_bᵀ. Define Z_b similarly with absolute values. Factor K^⊗m = H Hᵀ using positive definiteness. The trace norm of a product is at most the product of Frobenius norms. Bounding every kernel entry by 11^m gives

    ||X_b||_* ≤ 2^(n−m) 11^m || |L_b| 1 ||₂ || |R_b| 1 ||₂.

Every kernel entry is at least 9^m, so the same expression with 9 in place of 11 lower bounds ||Z_b||_F. By the triangle inequality, Cauchy-Schwarz, and nonnegative cross terms in Z,

    ||X||_*² ≤ (Σ_b (11/9)^(2m)) Σ_b ||Z_b||_F²
             ≤ (2 + 121/81)^n ||Z||_F².

Shannon entropy of the normalized squared singular values is bounded by twice the logarithm of the trace to Frobenius norm ratio, by Jensen's inequality. This proves the claim.

For nonnegative filters or C=2^o(n), the asymptotic value is at most (4·283/81)^(1/3) < 2.409. This also applies to arbitrary diagonal filters since their phases can be removed by output unitaries. Reaching the representation target requires C ≥ (324/283)^(n/2) 2^−o(n). This is a necessary condition, not an upper bound on C.

A second restriction applies to arbitrary complex filters. Normalize each local operator to spectral norm one and normalize the input. Write p_n for squared output norm before renormalizing. For 0<α<1, singular values cannot increase under contractions, so

    S_AL ≤ [n log₂ Σ_i λ_i^α − α log₂ p_n]/(1−α),
    λ = (100,1,1,1)/103.

Here the first inequality uses the Rényi entropy upper bound, obtained by Jensen. Saturation requires S_AL/n → 2, hence liminf (−log₂ p_n)/n ≥ [2(1−α)−log₂ Σ_i λ_i^α]/α for each fixed α. Sending α down to zero gives log₂(103/(4√10)) ≈ 3.02553648. This argument does not interchange the limits. The probability refers to that particular product Kraus branch. Unrestricted equality remains open in this analysis.

## Reproduction

Run python verify.py, python independent.py and python algebra.py from this folder with assertions enabled. Tested dependencies for the latter two are sympy 1.14.0, python-flint 0.9.0 and numpy 2.3.5. Optional discovery used scipy 1.17.0. Run OPENBLAS_NUM_THREADS=1 python findw.py 4 in a disposable folder with the script. The second start w4_1.npy produced the witness after reshaping to (4,4,4), dividing each matrix by its Frobenius norm and rounding after multiplication by 10^9. Files l1 to l4 record all initial two-copy starts. Discovery is floating-point and platform-dependent. Only the fixed integer witness matters for verification.

# A strict tensor square on the uniform path

## Statement and audit

Let G have ordered legs A,L,M,T and Verstraete parameters 10,1,1,1. Normalize after filtering. Use equal weights on A, AL and T and the lower quantum functional. With natural-log entropy S the objective is exp((S_A+S_AL+S_T)/3), identical to the base-two convention. Use the supremum over local invertible complex filters, allowing limits by continuity. Then

    F(G) ≤ 2 exp(21/480),     F(G ⊠ G) > 88^(1/3) > [2 exp(21/480)]².

These sufficient bounds leave slack and do not claim either optimizer. The proof uses a different single-copy relaxation and a different certificate from the earlier numerical search. No floating-point eigenvalue or logarithm enters Lean.

The starting abstract in this conversation already supplied a numerical claim and a proposed tensor. This audit concerns a proof of the strict square, not priority for proposing the example. Search covered the exact tensor, tensor-square, supermultiplicativity, regularization, four-party and laminar formulations and contrary claims. The papers checked were:

* Verstraete et al., theorem 2, https://arxiv.org/pdf/quant-ph/0109033, fixes the normal form.
* Christandl, Vrana and Zuiddam, https://arxiv.org/pdf/1709.07851, give supermultiplicativity. A weak inequality permits equality.
* Botero et al., https://arxiv.org/pdf/2604.18283, definition 2.15 and theorems 3.1 and 3.14. Their upper versus lower separation compares two functionals at the same input. Their nonuniversality proof uses a Zariski semicontinuity argument with local dimension three. It does not identify this square.
* Vrana and Zuiddam, https://arxiv.org/pdf/2611.34664, theorem 6.8 concerns spectrality of the upper functional. It does not imply strictness for this lower functional.

No matching prior proof surfaced in those searches. Search coverage, unpublished work, priority and external peer review remain unverified.

## Reading the Lean theorem

Open Whole.lean and search for Sep (the namespace) and pathStrict. The other source layout in Full/ compiles the same argument in modules. The formal statement is a uniform bound for every determinant-one local filter and every compatible singular frame, with arbitrary endpoint probability distributions on two outcomes. Its right side is the entropy objective of the concrete two-copy integer output. Its proof never imports the challenge module.

The following interpretation steps connect the statement to the usual supremum definition. These steps are mathematical explanations outside the checked theorem.

1. Multiplying any invertible complex 2-by-2 matrix by the reciprocal of a square root of its determinant does not affect normalized output. Right-side filters enter transposed and their transposes range over the same group.
2. A full ordered SVD exists for any complex square matrix. In Decomp, choose its left and right unitary frames. For a frame U choose dual J conjugate(U), where J sends (a,b,c,d) to (d,−c,−b,a). Then the pairing in Frame is the ordinary bilinear dot product and both maps preserve squared length. The theorem quantifies over all such frames. Lean proves the transposed equation from the forward one. Lean does not separately prove existence of the SVD or this choice of frame. The endpoint quantifiers include all possible qubit spectra.
3. The two-copy matrices are explicitly in Spec.lean. The data use 2G with the six nonzero coefficients from the normal form, in ordered binary notation. Multiplying by this common scalar does not change the normalized spectra. Grouping two bits per site gives the three flattenings A, B and T. The real Gram spectra are also the complex Schmidt probabilities after normalization. Independent determinant checks in audit.py establish that the four filters are invertible. In any event a nonzero singular-filter output is a limit of invertible-filter outputs.
4. A common bound on every single-copy value bounds their supremum. One attainable value bounds the two-copy supremum from below. The Lean theorem uses this uniform-bound formulation rather than a separate formalization of a tensor semiring or of orbit closure.

## Proof mechanism

Local.lean proves preservation of the bilinear form and diagonalizes the middle matrix in an explicit basis. Pencil.lean uses the product of the filtered flattening with its form-adjoint. This has an eigenvalue 100 and a three-dimensional fixed space. The kernel of three linear constraints in four variables supplies a nonzero vector in the fixed space avoiding the last singular direction at both diagonal steps. If the third singular value exceeded one, both steps would strictly increase length. Thus the two smallest normalized squared singular values are each at most 1/100. Entropy.lean uses logarithm tangent inequalities for a uniform entropy bound.

For the witness, write R=XXᵀ for each integer flattening X. The collision probability is tr(R²)/tr(R)². The exact product of the three probabilities is below 1/88. SpectrumSq.lean uses the spectral theorem and trace identities to convert this integer result into a von Neumann entropy bound. The final comparison uses real logarithms with no decimal constants.

## Reproduction and trust boundary

Use Lean 4.36.0 and the pinned Mathlib revision in Full/lakefile.toml. From Full/ run lake exe cache get, then lake build Final. Alternatively run ./replay.sh from the package root. For the standard challenge comparison run lake comparator --paranoid separately at the root and in Full/ on a compatible Linux sandbox. Only the challenge templates intentionally contain proof holes. The proof sources have no custom axioms, native_decide or proof holes. No OpenAI endorsement is implied.

The root challenge tests only the finite integer witness and requires no Mathlib. Its six-kernel log records an outer isolated namespace and a disabled nested sandbox. The Full challenge is supplied for reproduction. Check STATUS.md for which replays actually finished. The challenge templates were prepared locally and are not external problem statements.

Run python audit.py and python advance.py with assertions enabled, SymPy 1.14.0 and python-flint 0.9.0. Asymptotic.md describes a further restricted obstruction. The unrestricted equality is unresolved here.

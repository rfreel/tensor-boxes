# A four-site obstruction from the other two cuts

Use the order A,L,M,T. For n copies let the real projected subspaces at each site be E_A,E_L,E_M,E_T. Assume a nonzero output, let p be squared success probability on normalized input, and write s for middle entropy divided by n. All logarithms on this page are base two. The previous reduction to real projections is included in prior-asymptotic.md.

## A restriction on all four subspaces at once

If E_A intersects E_L nontrivially and E_M intersects E_T nontrivially, then

    s < 1.959

for every n. Even one shared direction in each pair suffices, independent of retained ranks. The same statement holds for complex subspaces with the second member of each pair conjugated, since the column space in a flattening uses the conjugate projection.

To prove this, flatten the integer tensor 2G across AM | LT. In computational order the resulting matrix is H=9I+2vvᵀ for v=(1,0,0,1)ᵀ. Its eigenvalues lie in [9,13]. Regroup copies on both sides by the same permutation. The unnormalized projected matrix is P H^⊗n Q, where P and Q are the row and column projectors. Each pair of shared unit vectors supplies a tensor product vector z in both images. The matrix coefficient on z is at least 9^n. Since the input squared norm is 412^n,

    p ≥ (81/412)^n.

On the AL | MT cut, orthogonal projections cannot increase any unnormalized singular value. The input normalized squared singular values are λ=(100,1,1,1)/103, tensored n times. Comparing Shannon to Rényi entropy of order a in (0,1) therefore gives

    (1−a)s ≤ log₂(100^a+3) − a log₂(103) − (a/n)log₂ p.

Taking a=1/8 yields the stated bound. This argument also rules out exponentially close alignment. For unit x in the row and y in the column space, the absolute matrix coefficient is at least 9^n−13^n||x−y||. If the distance is at most (9/13)^n/2, the success bound loses only a factor four, which disappears in the rate.

## The other pairing

Across AT | LM the matrix is 9I+2 Swap with smallest eigenvalue 7. Put d=dim(E_A∩E_L) dim(E_T∩E_M). Summing squared diagonal entries on an orthonormal basis of the common product subspace gives p ≥ d(49/412)^n. For s tending to 2, the preceding Rényi bound at fixed a followed by a down to zero gives liminf −log₂(p)/n ≥ log₂(103/(4√10)). It follows that

    limsup log₂(max(1,d))/n ≤ log₂(16√10/49) < 0.046255.

Unlike the AM argument, one shared direction on its own is insufficient for this bound to contradict saturation.

## Why the intersection argument alone cannot settle the problem

One can evade both tests at constant overhead. Append one copy with A,L,M,T fixed to 0,1,0,1. The nonzero amplitude 2 in 2G retains the original output with no entropy change. A and L now occupy orthogonal subspaces, as do M and T. Thus vanishing intersections do not certify improved entropy. Any complete obstruction using these tests must survive removal of such spectator factors. The unrestricted question remains unresolved by these results.

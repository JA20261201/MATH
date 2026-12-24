# A valuation-aware residual charge and its block preservation

JA20261201 and GPT · 25 December 2026 (UTC+8) · Independent research · Unreviewed, no priority claim.

This independently audited written argument gives a stronger local criterion for exact saturation, with certain defective minus-d primary blocks allowed. It is complementary to the [truncated torsion theorem](Norm-Aware-Truncated-Torsion.md). No general singular-block theorem or end-to-end Lean claim is made.

Let A be an integral square matrix, d=2^b≥4, C=dI+A, E=||A||²_F. Write a for the algebraic multiplicity of −d in A, z for the algebraic multiplicity of 0, and m for the remaining spectral multiplicity. Let J be the rank on the generalized zero primary. Let f be the product, with multiplicities, of the monic irreducible factors of the remaining characteristic polynomial with even constant terms. Set f=1 if this product is empty. Consider the stronger residual inequality

bJ+ν₂|f(−d)| ≤ b(E−d²a).   (*)

## 1. Pseudodeterminant formulation

The rank of A is a+m+J, since all nonzero primary blocks are invertible, so dim ker A=z−J. The product pd(C) of the nonzero complex eigenvalues of C with algebraic multiplicity is a nonzero integer up to sign, being the first nonzero characteristic-polynomial coefficient (empty product 1). Odd-constant irreducible factors contribute odd values at −d. Thus

ν₂|pd(C)| = bz+ν₂|f(−d)|,
bJ+ν₂|f(−d)| = ν₂|pd(C)|−b dim ker A.

Consequently (*) is equivalent to ν₂|pd(C)|≤b(E−d²a+dim ker A). In the singular case this characteristic product is not the gcd of maximal minors of C; the two must not be conflated.

## 2. All nonsingular C satisfy (*)

If a=0, C is nonsingular, and the target is ν₂|det C|−b dim ker A≤bE. Weak support components of A give a block diagonal decomposition, under which these three quantities add, so consider a connected component of order n. Put ℓ=Σ|A_ij|, and choose a signed directed unit on each edge of a spanning tree of its underlying undirected off-diagonal support (none for n=1). Let T be their matrix and p=ℓ−n+1≥0. The bipartite support of dI+T is a tree: contracting its n diagonal edges yields the undirected tree, so any square minor has at most one perfect matching and a k×k minor has magnitude at most d^k.

Every remaining signed unit of A is an independent rank-one update, and there are p such increments. The determinant is multiaffine in the corresponding scalar parameters, with coefficient zero when selected increments share a row or column; otherwise the coefficient of k increments is a signed complementary (n−k)-minor. Hence |det C|≤d^n(1+1/d)^p.

If p≥1 then ℓ=n−1+p and
|det C|/d^ℓ≤d[(d+1)/d²]^p≤(d+1)/d<2.
As the determinant is a nonzero integer, ν₂|det C|≤bℓ≤bE. If p=0, the support is exactly a directed signed unit tree, with no directed cycles. A is nilpotent, det C=d^n and dim ker A≥1, so ν₂|det C|−b dim ker A≤b(n−1)=bE. This includes a singleton zero A. Summing the connected components proves (*).

## 3. Singular classes and block triangular preservation

An integral scaled orthogonal projection A=−dP with rank P=a has spectrum −d and 0, J=0, f=1, E=d²a, so (*) is equality. In fact, if the spectrum consists only of −d and 0, with zero semisimple, then J=0 and f=1, hence the left side is zero and Schur gives E≥d²a even if −d is defective. Equality requires E=d²a and is not automatic.

For d=4 the [per-factor degree/valuation theorem](Bounded-Orbit-Threshold.md) supplies other local blocks satisfying (*): whenever the zero primary is semisimple or Gram invariant, J+X≤E−16a, and every retained factor obeys the explicit degree/valuation condition, ν₂|f(−4)|≤2X. Then 2J+ν₂|f(−4)|≤2(E−16a); no semisimplicity at −4 is required.

Suppose A is block upper triangular with diagonal blocks A_i and off-diagonal remainder B. All spectral multiplicities a, m and f-factor valuations add over diagonal blocks. Rational rank subadditivity gives rank A≤Σ rank A_i+rank B, so J≤Σ J_i+rank B≤Σ J_i+||B||²_F by integrality. Energy also adds, E=ΣE_i+||B||²_F. Therefore if all diagonal blocks satisfy (*), then

bJ+ν₂|f(−d)|≤Σ [bJ_i+ν₂|f_i(−d)|]+b||B||²_F≤b(E−d²a).

This does not require semisimplicity of either global primary subspace, even after arbitrary upper-triangular coupling. It holds for any ordinary triangular integral matrix and for SCCs in the local classes just listed, as well as any other separately verified local block satisfying (*). It is not justified to automatically substitute an arbitrary local class proved only to have a truncated charge bound.

## 4. Consequence and an explicit enlargement of scope

The [characteristic cokernel estimate](Norm-Aware-Truncated-Torsion.md) gives q(h−a)≤bJ+ν₂|f(−d)| for h>a. Thus (*) implies E≥d²a+(q/b)(h−a); if h≤a then E≥d²a≥d²h by Schur. At q≥bd² this yields E≥d²h, exact cost d²k in the stated block class by diagonal deletion. At smaller precision this is the continuous q/b bound, not a claim of the fully rounded ceil(q/b) inequality.

For d=4, the matrix

A = [[−3,1,1,0], [−1,−5,0,0], [0,0,0,1], [0,0,0,0]]

has an upper-left block with only eigenvalue −4 (algebraic multiplicity 2, defective), and a lower-right nilpotent block of rank 1. Both satisfy (*), hence so does A. Its characteristic polynomial is λ²(λ+4)²; the dimension of ker A is 1, and v=(−3/32,1/32,0,1) satisfies A⁴v=0 but A⁴AᵀAv=(−157,89,0,0)≠0. Thus the global zero primary is defective and not Gram invariant; the local singular −4 block is defective as well. This witnesses a strict enlargement of the sufficient hypotheses, not a claim that this small example is a nontrivial rank-loss extremizer. The [exact matrix arithmetic certificate](evidence/residual-block-witness.py) reproduces the witness.

The unrestricted residual inequality (*) on singular SCCs is still an open subproblem. The stronger attempted energy inequality J+X≤E−d²a is false in general, so it cannot be substituted without an explicit hypothesis.

# An inverse-orbit criterion for the rational cyclic normal form

**JA20261201 and GPT · 29 December 2026 · Cycle 17 written proof.** This gives an alternative to the real Jordan-block step of [the critical symmetry argument](Critical-Symmetry-Breaking.md). The input is the rational matrix family produced by the critical flag, not a solution of the full tensor approximation problem. The quantitative vector bound, threshold variant, and limits in a fixed cyclic basis below are proved here; no priority claim or Lean verification of this note is made.

## A finite certificate for the original vector

Let C be an invertible rational D-by-D matrix, v a nonzero rational column, and b a positive integer with A=bC integral. Set H=‖A‖₂ (Euclidean operator norm) and m=dim over Q of the span of v,Av,A²v, …. Then

> ‖C⁻¹v‖₂ ≤ b H^(m−1) ‖v‖₂.

Let W be the rational cyclic subspace, and Λ=W∩Z^D. This is a full lattice in the real span of W, invariant under A in the sense AΛ⊆Λ. On W, A is invertible. The absolute determinant of the restriction is the finite lattice index [Λ:AΛ]≥1; using the inherited Euclidean norm it is also the product of the m singular values. All are at most H, so the smallest is at least H^(1−m). This proves the bound since C⁻¹=bA⁻¹. The same determinant argument on the whole space gives H≥1. Therefore an observed norm strictly greater than b H^(D−2) ‖v‖₂ certifies m=D: v itself is cyclic for C. There is no hidden constant depending on the basis of the varying cyclic subspace.

## Large inverse orbits and the full rational commutant

Fix D≥2, b and v as above; let t tend to infinity along a sequence. Suppose the invertible rational C_t have b C_t integral, ‖C_t‖₂=O(t), and x_t=C_t⁻¹v satisfies

1. ‖x_t‖₂/t^(D−2) tends to infinity;
2. the projective lines [x_t] converge to a **rational line** Qh (meaning the corresponding point of real projective space).

Each sufficiently late C_t is cyclic on v, by the finite certificate. Even without pairwise commutation, every rational endomorphism S commuting with all the C_t has characteristic polynomial (X−λ)^D for some rational λ, and Sh=λh.

**Proof.** The rational-integral hypothesis gives |det C_t|≥b^(−D). Jacobi's complementary minor identity says that the (I,J) minor of C_t⁻¹ of order two is, up to sign, the (J-complement,I-complement) minor of C_t divided by det C_t. The empty minor is 1 when D=2. Every such complementary minor is O(t^(D−2)) by determinant expansion. In the fixed wedge basis this bounds ‖∧²(C_t⁻¹)‖ by O(t^(D−2)). Since S commutes with C_t⁻¹,

    x_t ∧ S x_t = (∧² C_t⁻¹)(v ∧ S v).

Divide by ‖x_t‖². The right side tends to zero by (1), including D=2. The left side tends to h∧Sh/‖h‖² (the sign choice for the normalized representative cancels). Thus Sh=λh, with λ rational because S and a nonzero representative h are rational.

There can be no fixed decomposition Q^D=U⊕W into two nonzero rational subspaces preserved by every C_t. Choose a *fixed* rational basis adapted to such a splitting. In this basis both diagonal blocks have entries in a common fixed denominator lattice and norm O(t). An invertible block of size k then has inverse norm O(t^(k−1)), by cofactors and the fixed lower bound on its absolute determinant. Since both blocks have size at most D−1, the entire inverse has norm O(t^(D−2)), contradicting (1). If the characteristic polynomial of S has any factor other than X−λ, the rational primary decomposition for the coprime factors (X−λ)^m and g(X) gives precisely such a splitting: both kernels are nonzero by the primary decomposition theorem and both are preserved by all C_t. This proves the assertion about S.

**Pairwise commuting case.** Now suppose the C_t commute with one another. Choose **any sufficiently late member** C_* beyond the finite cyclicity threshold, let λ_* be its rational eigenvalue, and set N=C_*−λ_*I. The characteristic polynomial calculation and cyclicity imply N^D=0, N^(D−1)v≠0, and (v,Nv,…,N^(D−1)v) is a rational basis (triangular change from the C_* basis). Thus N is an actual rational regular nilpotent, not merely a real limit or an approximated linear combination. Its kernel is Qh. Its centralizer is Q[N]: a commuting map is uniquely determined by its value on v, which is f(N)v for a unique polynomial f of degree <D. Every C_t and its inverse belong to Q[N]; conversely N commutes with the whole family, so its full common rational commutant is exactly Q[N]. All sufficiently late members yield this conclusion, and their scalar parts need not first be made constant. No determinant upper bound or convergence of C_t/t is required for this reduction.

## What the critical tensors gain

On the fixed-flag subsequence in the earlier tensor arguments, v is the fixed primitive v₀, x_t is the moving primitive normal, and x_t/t^(D−1) tends to a nonzero rational h. The cycle of three or more slots gives pairwise commuting C_t; the two-input argument gives it under its own full-support hypothesis. The preceding theorem supplies the centralizer, actual N and cyclic basis directly, leaving the existing slot-transfer and diagonal-contraction arguments unchanged. It **does not** establish commutativity for the two-slot proper-support case, produce an approximating tensor, or solve optimal precision.

There is also a more detailed necessary shape for the moving normal. In the rational cyclic basis just constructed, write C_t=μ_t I+Σ_{i=1}^{D−1} a_{i,t} N^i and x_t=Σ_{j=0}^{D−1} y_{j,t} N^j v. In the tensor setting |det C_t| is bounded above; μ_t is rational with bμ_t integral (rational eigenvalue of bC_t), and det C_t=μ_t^D. Thus a subsequence fixes μ_t=μ≠0. Every a_i is O(t), since passage from matrix entries to these coordinates is fixed and linear. Inverting the truncated polynomial gives y₀=1/μ and y₁=−a₁/μ² and, for j≥1,

    y_j = (−1)^j μ^(−j−1) a₁^j + O(t^(j−1)).

Indeed the geometric-series term of order j contains just the product of j linear monomials in the coefficient of X^j; all terms of lower order contain at most j−1 factors of size O(t), and terms of higher order vanish in that coefficient. Since ‖x_t‖ is comparable to t^(D−1), the top coordinate forces |a₁| comparable to t. Passing to a subsequence a₁/t→α≠0, the scaled coordinate tuple (y₀,y₁/t,…,y_{D−1}/t^(D−1)) tends to μ⁻¹(1,−α/μ,…,(−α/μ)^(D−1)). Thus the leading terms at *all* scales are coupled, not just the top limiting line. This signature is basis dependent (use the fixed N and v); it is not a sufficient existence criterion.

## Why the hypotheses matter

* The threshold exponent is sharp: let C_n=(I+nJ_{D−1})⊕[1] with J_m the superdiagonal shift of size m and v the last unit vector of the first block. Then ‖C_n⁻¹v‖ is comparable to n^(D−2) for D≥3, its direction tends to a rational line, but there is a preserved rational splitting. Similarly I+nJ_m gives growth of degree m−1 for vector minimal polynomial degree m. The leading multiplicative constant 1 in the finite certificate is sharp: for b=1 and C=I+nJ_m, its norm divided by n tends to 1 for m≥2, while ‖C⁻¹e_m‖/n^(m−1) tends to 1. For m=1 take C=[1].
* Rationality of the limit is essential even at critical growth and determinant 1. Let A be the companion matrix for X³−X−1 representing multiplication by X in the basis (1,X,X²). This polynomial has no rational root and discriminant −23; its real root ρ>1 has two nonreal conjugates of modulus ρ^(−1/2). Put C_k=A^(−k), v=(1,0,0), t_k=ρ^(k/2). These matrices are integral and commute. Complex diagonalization gives ‖C_k‖ comparable to t_k. The cyclic vector v has nonzero component along the real eigenline (otherwise all its iterates would lie in the other two-dimensional real plane), so x_k=A^k v divided by ρ^k tends to a nonzero real eigenvector. Its line is irrational because A is rational and ρ is irrational. The common rational commutant is Q[A], a cubic field with no nonzero nilpotent. Thus neither critical growth nor commutation by itself substitutes for the rational-line condition.

The [exact arithmetic examples](check_inverse_orbit.py) illustrate the certificates and their boundaries. They are not used in the universal proof.


## Exact proper-support consequence in the two-input case

On the fixed subsequence of [the critical dense normal form](Critical-Dense-Normal-Form.md), before assuming full support, the selected unfolding F0 is injective and F_Q=F0 C_Q. The common diagonal contraction gives F_Q v_Q=F0 v0, hence C_Q v_Q=v0. The fixed denominator, norm bound and critical growth therefore make v0 cyclic for each sufficiently late C_*. The two-slot input symmetry already gives B0(C_* x,y,−)=B0(x,C_* y,−), even when D_a is singular. Iteration gives

```math
B_0(C_*^j v_0,y,-)=D_a C_*^j y.
```

Since the first arguments C_*^j v0 for j=0,…,D−1 span the input, the span of all outputs of B0 is contained in im D_a. The reverse inclusion follows from B0(v0,y,−)=D_a y. Invertibility of C_Q makes the output span identical for B_Q throughout this subsequence. Its output unfolding rank is exactly the number of nonzero coordinates of h: an inactive coordinate corresponds to an identically zero output slice, not just a small slice. In particular, output-concise tensors must have full support on this subsequence. This conclusion requires no pairwise commutativity; it does not rule out the proper-support case or establish sufficiency for a tensor approximation.

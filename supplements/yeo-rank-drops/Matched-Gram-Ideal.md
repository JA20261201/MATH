# Cancelling exact Gram modes: the ideal cap for every dyadic base at least four

JA20261201 and GPT · Written mathematics, not peer reviewed. The computer controls below check examples and elementary constants; they are not a formalization of this proof.

Let A be any square integer matrix, C=dI+A, d=2^b, b≥2, D=d² and E=||A||²_F. Smith valuations are taken at 2, zero Smith entries having infinite valuation. At precision q define the whole excess length L_q(C)=Σ min(q,(v_i−b)_+); every free direction contributes q. Let a be the algebraic multiplicity of −d in A, g its geometric multiplicity, m_D the multiplicity of D in AᵀA, and t=min(a,m_D). Write F(D) for the value of the [five-factor Gram minorant](Five-Factor-Gram-Resultant.md).

**Theorem (ideal filter).** At q₀=bD,

    L_q₀(C) ≤ bE + b[D−1−F(D)] (a−t) − D_q₀,

where D_q≥0 is the [exceptional-primary credit](Exceptional-Primary-Capped-Length.md). In particular if m_D≥a, then L_q₀(C)≤bE, with no requirement that the matching eigenvectors coincide, and even if −d is defective. This applies in particular to every reducing true kernel, without assuming normality of its complement, any bound on its nilpotency index, or an integral orthonormal eigenbasis. No hypothesis on the multiplicity of zero in A is needed. If every singular diagonal strong component separately has the matching multiplicity, cross-block entries are arbitrary. In this class the rank-drop cost is exactly Dk for every q≥bD and n≥k, since each high factor contributes bD already at the ideal threshold and −d times a diagonal k-coordinate projection attains the bound. At b=2 one can also mix with the [singly singular strong-component class](Single-Null-SCC-Ideal.md). The statement does **not** establish the unrestricted ideal threshold.

### Integral cancellation

If A has squared singular values x and eigenvalues λ, the sums of every convex nondecreasing function of the clipped logs (ln⁺x versus ln⁺|λ|²), vanishing at zero, are larger on the singular side. Pad the lists with zeros at zero singular/eigenvalues. This follows from the usual product inequalities for the leading singular values and leading eigenvalue moduli, hence weak majorization for the clipped lists. Delete t copies of ln D on *both* sides. The same inequalities for convex test functions remain valid: simply subtract t identical terms. This is cancellation in a scalar inequality, not a claim of simultaneous diagonalization.

Divide the integral monic characteristic polynomial of the full Gram matrix by (X−D)^t. The remaining characteristic polynomial is monic integral by exact division by an integral root. Strip zeros and unit roots as in the five-factor proof: all auxiliary log products on the other positive roots are logarithms of nonzero integer absolute resultants. Thus the remaining roots obey

    E−Dt−(rank(A)−t) ≥ Σ_remaining F(x).

Use the convex clipped-log minorant G−1 from [norm-orbit transfer](Norm-Orbit-Transfer.md), including its exceptional tangent at D, with G(1)=1, G(D)=1+F(D). On either side a zero modulus contributes zero to G−1. On the residual nonzero roots retain all even-constant irreducible factors except the exceptional factor X+d, with multiplicities; let B_spec be the sum of G on their squared moduli. Discard odd residual eigenvalues only after adding back the residual rank. The rank identity rank(A)=a+J+(number of residual nonzero roots) holds, where J is rank on the generalized zero-primary of A. There are still a−t exceptional roots on the eigenvalue side. The preceding two inequalities give

    E ≥ Dt + [1+F(D)] (a−t) + J + B_spec.                          (1)

If m_D≥a all exceptional roots have been paid at their exact D, not at the lesser tangent value. For a reducing true kernel K, orthogonally A=−dI_g ⊕ X and X has no −d eigenvector by definition of K. Then a=g and the full Gram has at least g exact copies of D. Orthogonality of an integral lattice splitting is unnecessary.

### From the whole quotient, not just its highest factors

On the saturated generalized exceptional lattice, let F_exc be the finite 2-primary torsion of the restricted cokernel, with exponents u_i, and set D_q=q(a−g)−Σ_i min(q,u_i). The [exact-sequence bound](Exceptional-Primary-Capped-Length.md) gives L_q(C)≤qa+S−D_q for S the whole length of the nonsingular quotient. If G_fin is the direct sum of *all* cyclic quotient factors capped at b+q, then log₂|2^b G_fin|=S. With V and α₂ the residual even-constant factor product valuations at −d and 0, the [two norm-group bounds](Norm-Aware-Truncated-Torsion.md) give S≤bJ+V and α₂≥(b/q)(S−bJ). These hold for arbitrary capped subgroups; taking only factors at the final threshold would not prove our theorem.

The residual orbit bounds give V≤(b+c)B_spec−θ α₂. In the published angular ranges c≤b²θ/q, hence
(1+bθ/q)(S−bJ)≤(b+c)B_spec and S≤b(J+B_spec).
These ranges include q=bD: for b=2 the three-circle certificate gives θ=1.16 ln2, c=.074, valid through q=43; for b≥3 the reciprocal-resultant bound includes b≤q≤3bD/2. Use (1) and q=bD. This proves the theorem. The full-length composition lemma adds at most b times the integral energy of all off-diagonal strong-component blocks; nonsingular diagonal blocks already satisfy L≤bE. For q≥q₀, the high-count claim follows by monotonicity (and L_q/q≤L_q₀/q₀ by decreasing layer counts). See [composition](SCC-Primary-Composition.md).

In particular, a partially matched block can be combined with a known surplus from another block or with its actual exceptional defect credit; no such surplus is necessary in the fully matched class. We do not count the determinant logarithm from the stripped roots a second time.

[Exact elementary controls and nonnormal examples](evidence/matched-gram-ideal.py).

### Stronger packet criterion: the certifying Gram roots need not equal D

Let Π be any multiset of positive Gram roots whose product polynomial is a monic integer divisor of the Gram characteristic polynomial (with multiplicities). Put φ(u)=G−1 as above, ψ(x)=x−1−φ(ln⁺x), and δ=D−1−F(D)>0. Then, at q₀=bD,

    L_q₀(C) ≤ bE+b(aδ−Σ_{x∈Π}ψ(x))−D_q₀.

In particular, **a positive integer Gram eigenvalues at least D, counted with multiplicities, suffice**, even if none equals D. More generally take an integral factor of degree at least a all of whose roots are at least D. This is a sufficient, not necessary, spectral test. A singular value squared exceeding D is not by itself a removable singleton unless it is an integer.

To prove the bound, remove Π as a whole from the monic integral characteristic polynomial. Five-factor integrality on the remaining roots gives E−rank A≥Σ_all φ(ln⁺x)+Σ_Π ψ(x), by adding back the actual x−1 terms on Π. Transfer the full φ sum to eigenvalues by convex majorization. The full-rank count now gives E≥[1+F(D)]a+J+B_spec+Σ_Π ψ(x); the same full-group comparison proves the assertion. At x=D the credit is exactly δ. For x≥D it is at least δ: in u=ln x coordinates eᵘ−1 minus each of the three branches is nondecreasing for u≥ln D. Their derivatives are eᵘ−.54, .76, and eᵘ−T′_D respectively. The log-coordinate slope T′_D≤D because all differentiated weighted logarithms have positive derivative at D>1 (all their real roots are in [0,1]). The minimum of the three nondecreasing functions is nondecreasing. Selecting Π as t exact copies of D recovers the stated partial theorem. No assumption on other Gram roots is needed.

A small genuinely different control: let H be the order-eight Walsh–Hadamard matrix and let B have diagonal (−d,−d,0,0,0,0,0,0) and three additional entries B₁₃=B₂₇=B₇₈=2d (one-based). For d=4 or any higher dyadic d, A=HBHᵀ/8 is integral and strongly connected. Its geometric and algebraic multiplicities at −d are both two, its true kernel is not reducing, it has no Gram root D, and its nonzero Gram roots are 5D,5D,4D. Thus two exact integer high roots from the packet actually certify the case without an exact match. The example illustrates inclusion, not failure of every previous sufficient inequality.

[Native test receipt](evidence/matched-gram-ideal.log).

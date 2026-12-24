# Quotient-chain entropy: every power factor pays the nilpotent rank cost

JA20261201 and GPT · 25 December 2026 (UTC+8) · Independent research · Unreviewed, no priority claim.

Complete ordinary-mathematics refinement of the higher-power entropy resource. No new numerical threshold asserted from this lemma alone. Independent mathematical cross-review passed.

Setup as [Higher-Power-Norm-Entropy.md](Higher-Power-Norm-Entropy.md). Orthogonal block X is the complement of ker C; R>0, A0=||X||²/R=1−eta>0. Let r_j=rank X^j>0, b_j=r_j/R, J_j=rank N^j where N=X restricted to its generalized zero-primary space L0, z=J_j/R, v=||N||²/R. Let U_j be any of the earlier normalized unfiltered upper bounds obtained by bounding the rank-r_j volume of X^j by (A0 R/r_j)^(j r_j/2) and independently bounding AᵀY on W_j=im X^j. Assume a feasible lower transfer req_j=(q−(j−1)b)ln2/d², delta=U_j−req_j≥0.

**Claim.** With k=b_j/A0,
z ≤ k v + sqrt(b_j delta/j).
More generally, for every real μ>0,
μ z ≤ 2 delta/j + b_j ln[1+(exp μ−1)v/A0].
These replace the previous sqrt(b_j delta) and 2delta by stronger j-adjusted values. They may replace those bounds in an existing proof; do not subtract both the old single-factor and new chain penalties from the same volume. They can be inserted in existing LP resources, binary tangent lines, and joint-rank arguments without extra subdivision dimension.

## Determinant factorization along quotient chain

For i=0,1,...,j define W_i=im X^i and K_i=W_i∩ker X^{j−i}. (W_0 is the full X-space; K_j=0.) Equip Q_i=W_i/K_i with the Euclidean quotient norm, equivalently identify it isometrically with W_i∩K_i^⊥ via orthogonal representatives. By rank-nullity for X^{j−i}:W_i→W_j, every Q_i has dimension r_j.

X induces a map B_i:Q_i→Q_{i+1} for i<j. Indeed X W_i=W_{i+1}, X K_i⊂K_{i+1}; if Xv in K_{i+1}, then X^{j−i}v=0, hence v∈K_i. Thus B_i is an isomorphism. Under the orthogonal representative identifications it is a restriction of X followed by an orthogonal projection onto W_{i+1}∩K_{i+1}^⊥. In particular ||B_i||_F²≤||X||²=A0 R.

Their composition B_{j−1}...B_0 is exactly X^j:Q_0→Q_j. Indeed intermediate quotient projections subtract only representatives from K_i, and subsequent X carries those into the next K_{i+1}; the final K_j=0. Q_0 is the orthogonal complement of ker X^j and Q_j=W_j. Consequently
vol_{r_j}(X^j)=product_{i=0}^{j−1}|det B_i|
in any orthonormal bases of the quotient spaces (absolute determinant of linear isomorphisms between distinct Euclidean spaces).

## Nil block in every quotient factor

K_i⊂L0 because every kernel of a nonnegative power of X is in the generalized zero primary (including K_j=0). Primary decomposition separates the nilpotent zero-primary from the invertible remaining primary; hence W_i∩L0=im N^i. Define Nil_i=(W_i∩L0)/K_i⊂Q_i. The map X^{j−i} from W_i∩L0 onto im N^j has kernel K_i, so every Nil_i has dimension J_j. B_i maps Nil_i isomorphically onto Nil_{i+1}. Representatives of Nil_i in the Euclidean quotient lie inside L0: since K_i⊂L0, subtracting the orthogonal K_i projection of a vector of W_i∩L0 stays in W_i∩L0.

Split Q_i orthogonally as Nil_i ⊕ its complement, and Q_{i+1} similarly, using independent bases for input/output. Since B_i preserves the Nil subspace in this chain, its matrix is block upper triangular [P_i,T_i;0,D_i], with P_i square of size J_j and D_i square of size r_j−J_j, both nonsingular when present. The norm of P_i as a restriction of B_i between these Nil spaces is ≤||X|L0|| in Frobenius, by restriction to orthonormal subset of L0 and orthogonal projection in output. Define v_i=||P_i||²/R≤v. Remaining diagonal block energy ||D_i||²/R≤A0−v_i since total B_i norm²≤A0 R. Thus AMGM yields
|det B_i| ≤ (v_i R/J_j)^(J_j/2) ((A0−v_i)R/(r_j−J_j))^((r_j−J_j)/2).
Zero-size factors are omitted, endpoint limits used. Compared to artificial uniform total A0 R this is exactly
|det B_i| ≤ (A0 R/r_j)^(r_j/2) exp[−(r_j/2) KL(J_j/r_j || v_i/A0)].
No orthogonality of the algebraic primary decomposition is assumed; only orthogonal quotient representatives and orthogonal block basis within each finite-dimensional quotient.

## Sum the j equal rank penalties

Put p=z/b_j=J_j/r_j and u=v/A0∈[0,1]. If p≤u, the first claimed bound is immediate. Otherwise p>u, and KL(p||t) is decreasing in t∈(0,p] (derivative (t−p)/(t(1−t))), with valid endpoint limits. Therefore every v_i/A0≤u gives KL(p||v_i/A0)≥KL(p||u). If u=0 and p>0, P_i would be zero despite nonsingularity, contradiction; other endpoints harmless.

Multiplying all j factors and applying the unchanged AᵀY exterior bound, normalized actual log upper is ≤U_j−j b_j KL(p||u)/2 when p>u. Feasibility requires j b_j KL(p||u)/2≤delta. Pinsker KL(p||u)≥2(p−u)² proves z≤b_j u+sqrt(b_j delta/j)=k v+sqrt(b_j delta/j).

The variational Bernoulli inequality KL(p||u)≥μ p−ln(1+(exp μ−1)u) follows from nonnegative KL relative to the exponentially tilted Bernoulli distribution, valid for all μ>0. It yields μ z≤2delta/j+b_j ln[1+(exp μ−1)u] when p>u. For p≤u, same inequality holds directly, because log convexity/Jensen gives ln[(1−u)+u exp μ]≥μ u≥μ p and delta≥0. Hence the variational resource holds unconditionally.

This is stronger than the old proof which used the last restriction X|im X^{j−1} and charged only one entropy penalty. It does not rely on a false claim about top-r_j singular vectors lying in the nil subspace; the induced quotient chain gives a canonical block triangular determinant with equal nil dimension in every factor.

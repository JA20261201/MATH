# Common-discriminant higher-power quotient-chain resource

JA20261201 and GPT · 25 December 2026 · Independent research, not peer reviewed. No priority claim.

Independently mathematically audited ordinary theorem. It gives additional lower bounds on the **same** kernel discriminant used in the first-unfiltered D1 penalty; no q34 threshold is claimed.

## 1. One superlattice denominator for every power

Let d≥2 be integral, A integral, K=ker(dI+A), P orthogonal projection onto K. Let M=A+dP; in the orthogonal splitting K⊕V, M=[0,U;0,X]. R=||M||²>0 and η=||U||²/R. Let D=Λ_K^*/Λ_K for the primitive lattice Λ_K=K∩Z^n, and I=|dD|. As in the independently audited kernel-discriminant note, PZ^n=Λ_K^*, so the superlattice L'=Z^n+dPZ^n has index I over Z^n. Since MP=0, M(L')=M Z^n⊂L'. Thus M^j Z^n⊂L' for every positive integer j, with the **same** I. It is not necessary to use the much larger denominator I^j.

Any nonzero exterior wedge of independent columns of M^j lies in (1/I)∧^k Z^n, where k is the rank of M^j: choose simultaneous Smith basis of the nested lattices, whose individual denominators have product I. Its Euclidean norm is at least 1/I. The operator norm of the top nonzero exterior power is the product of positive singular values, so
```math
 \ln I\ge-\ln\mathrm{vol}(M^j). \tag{1}
```
More precisely the volume identity gives vol(M^j)=det(M^j Z^n) det(ker M^j∩Z^n)≥det(ker M^j∩Z^n)/I; one may retain this additional kernel determinant if independently bounded. For a rank-zero map volume means empty product 1, and (1) is trivial.

Recall the stronger independent j=1 bound from exact orthogonal glue on ker M:
```math
 \ln I\ge r_1+k_0-R,\qquad k_0=\mathrm{rank}(U|_{\ker X}),\quad r_1=\mathrm{rank}X. \tag{2}
```
The resources below and (2) can be maximized; they must not be added without a joint proof.

## 2. Basic all-power resource

Let L0 be the generalized zero-primary of X, N=X|L0, v=||N||²/R, b_j=rank X^j/R, z_j=rank N^j/R. The generalized zero-primary of M is exactly K⊕L0: the diagonal block X iterates, and one additional step kills the K-component because MP=0. Its energy is ≤(v+η)R. Let p'=rank M^j/R≥b_j and z'=rank(M^j|_{K⊕L0})/R≥z_j, by projection onto V. Put u=v+η≤1.

Apply the already audited quotient-chain factorization to M itself, with rank p'R in all j quotient factors and nil block rank z'R. Each factor has Hilbert–Schmidt squared norm ≤R and nil diagonal block squared norm ≤uR. For any μ≥0, the determinant AMGM and Bernoulli variational entropy inequality give
```math
 -\frac1R\ln\mathrm{vol}(M^j)\ge\frac j2
 [p'\ln p'+\mu z'-p'\ln(1-u+u e^\mu)].
```
This holds also when z'/p'≤u: the right-side entropy term is then nonpositive by Jensen, so unpenalized AMGM suffices. At u=0 nonzero nil rank is impossible; at u=1 the entropy term ≤0, and μ=0 gives the base bound. These conventions cover all endpoints.

For b_j>0 choose μ satisfying
```math
 \ln(1-u+u e^\mu)\le 1+\ln b_j. \tag{3}
```
Then the bracket is increasing in p' for p'≥b_j, by derivative ln p'+1−ln(1−u+u e^μ), and increasing in z' since μ≥0. Combining with (1),
```math
 \boxed{\frac{\ln I}{R}\ge\frac j2[b_j\ln b_j+\mu z_j-b_j\ln(1-u+u e^\mu)].} \tag{4}
```
If b_j=0, use trivial ln I≥0. If b_j<1/e and no μ satisfies (3), use other resources. In particular μ=0 is valid whenever b_j≥1/e.

If 0<u<1, u<z_j/b_j<1, take μ=ln(z_j(1−u)/(u(b_j−z_j))). Condition (3) becomes b_j−z_j≥(1−u)/e. In this case (4) equals
```math
 \frac j2[z_j\ln(z_j/u)+(b_j-z_j)\ln((b_j-z_j)/(1-u))]. \tag{5}
```
When the optimal μ is not admissible, any admissible nonnegative μ in (4) remains valid.

## 3. Sharper mixed X / M factors, actual energy and nil caps

One can use the exact identity M^j|V=F X^{j−1}, F=[U;X], rather than j identical M factors. This permits stronger energy and nil-rank caps for every factor, without needing orthogonality of primary spaces.

Write W_i=im X^i, i=0,…,j−1. On W_i let K_i=W_i∩ker(F X^{j−1−i}). Since F has X as its lower block, K_i⊂L0 even when i=j−1. Let Q_i=W_i/K_i with its Euclidean quotient norm. All Q_i have dimension rank M^j. For i<j−1, X induces isomorphism Q_i→Q_{i+1} (the kernels are precisely the removed ones); final F induces Q_{j−1}→im M^j. The determinants multiply to vol(M^j), because intermediate representatives differ only by K_i vectors annihilated by the remaining product. The nil subspace of each Q_i is the image of W_i∩L0=im N^i, all have dimension rank(F N^{j−1}) on L0, which is ≥rank N^j. The final nil space is F(im N^{j−1}); all induced maps preserve these nil subspaces as isomorphisms. The orthogonal representatives of the nil subspaces are in L0, since K_i⊂L0. Thus every induced factor is block triangular with respect to its nil/complement orthogonal input/output splittings.

Let t=rank M^j/R, w=rank(F N^{j−1})/R. Choose valid normalized squared Frobenius upper bounds a_i for the full factor and c_i≤a_i for its nil diagonal block, i=0,…,j−1. Safe options:
- For i<j−1 use a_i≤1−η, c_i≤||N|im N^i||²/R.
- For i=j−1 use a_i≤1, c_i≤||N|im N^{j−1}||²/R+η.
- More generally if E_top is any upper bound for the sum of the largest rank X^{j−1} squared singular values of X divided by R, put a_i=E_top for i<j−1 and a_{j−1}=E_top+η, bounded by defaults. Indeed the dimension of each quotient factor equals rank M^j≤rank X^{j−1}; a restriction followed by projection has Frobenius norm bounded by the corresponding top singular energy. For the last F factor add ||U||²≤ηR. For j=1 use rank X^0=dim V and E_top=1−η. For nil caps, use min(a_i, listed c_i).
Here each a_i must be an actual upper bound, not merely an arbitrary value below the listed default. Zero a_i impossible for positive rank t; if c_i=0 then w=0, and endpoints as above apply. This construction is valid even with rank F exceeding rank X.

For each factor apply determinant AMGM on its two orthogonal diagonal blocks of dimensions wR and (t−w)R. Then for any μ_i≥0,
```math
 -\frac1R\ln\mathrm{vol}(M^j)\ge
 \frac12 \left[jt\ln t+w\sum_i\mu_i-t\sum_i\ln(a_i+(e^{\mu_i}-1)c_i)\right].
```
The entropy term still valid if actual nil fraction below cap. The factorization, nil rank and energies just proved are enough; no separate top-singular entropy subtraction on the same factors is assumed. Put b=b_j,z=z_j. If b>0 and
```math
 \sum_i\ln(a_i+(e^{\mu_i}-1)c_i)\le j(1+\ln b),
```
the derivative in t is nonnegative for t≥b, and derivative in w nonnegative. Hence
```math
 \boxed{\frac{\ln I}{R}\ge\frac12[jb\ln b+z\sum_i\mu_i-b\sum_i\ln(a_i+(e^{\mu_i}-1)c_i)].} \tag{6}
```
For all active factors, when 0<c_i<a_i and c_i/a_i<z/b<1, the optimum μ_i=ln(z(a_i−c_i)/(c_i(b−z))). Then derivative condition becomes j+Σ_i ln((b−z)/(a_i−c_i))≥0; under this condition (6) equals
```math
 \frac12\sum_i[z\ln(z/c_i)+(b-z)\ln((b-z)/(a_i-c_i))]. \tag{7}
```
If some factors inactive choose μ_i=0, or arbitrary admissible values. These formulations are continuous endpoint conventions or safe direct variational choices.

## 4. Use in the D1 penalty, no double counting

The independently audited gluing inequality in the kernel discriminant note is
```math
 \ln I/R\le 2L+2p_0\ln d+\eta/d^2,\qquad
 L=\ln D_1/R,\quad p_0=k_0/R.
```
The skew restriction gives p_0 ln(p_0/η)≤2L (if η=0 then p_0=0), and its tangent yields (1+lnρ)p_0−ηρ≤2L for ρ>e^{-1}. Therefore every lower B≤ln I/R obtained from (4) or (6) produces
```math
 L\ge \frac{B-\eta/d^2-(2\ln d)\eta\rho/(1+\ln\rho)}
 {2+(4\ln d)/(1+\ln\rho)}. \tag{8}
```
Use max with zero and with the earlier stronger j=1 bound retaining +p_0 in (2); the latter has 2ln d−1 replacing 2ln d in its numerator/denominator. These bounds constrain the same L; they are alternatives, not additive entropy penalties. The first unfiltered torsion upper U1 can subtract L by the exact integer kernel-discriminant volume identity established separately.

## 5. Diagnostic at previous rational q34 witness

The prior witness η=.0004, v=.5, b=(1.158,1.112,1.092), z=(.737,.691,.671), v_i=(.5,.4883,.4667), E_top,3=(1−η)·.9885. It has D/R=b1−1=.158. Basic (5) for j=3 gives B≈.1871712. Mixed (7) for j=3, with a=(.9881046,.9881046,.9885046), c=(.5,.4883,.4671), gives B≈.2145774, derivative condition margin≈2.466625>0. These are not claims of matrix realization. The exact interval checks follow. The previous stronger D1 penalty itself already excludes that witness; the new purpose is a distinct all-power discriminant resource in the remaining feasible domain. No generic q34 theorem or heavy checker run is asserted.

[Exact BigInt interval diagnostic](evidence/common-discriminant-powers-diagnostic.js) and [receipt](evidence/common-discriminant-powers-diagnostic.json) using already audited 10^9-scale atanh primitives: PASS. Basic j3 B∈[.187171213,.187171253], mixed j3 B∈[.214577409,.214577447], derivative condition margin∈[2.466625181,2.466625275]; all three active-factor comparisons strictly positive (lower .108449561,.120290413,.141936920). Mixed versus earlier D/R=.158 gain ≥.056577409. Equation (8) at ρ=64 yields L≥.065301403 (not additive to previous .0555 penalty). This excludes the previous witness even by first raw transfer bound, but it was already excluded; no domain-wide result. Exact native and hosted V8 results agree. Source SHA-256 `3dd10f2f70c32a082ff01d11f3606f79ef321eee091d274e51a281adc7171721`.

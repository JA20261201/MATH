# Deficient-dimension gap in the rank-H nonsingular stratum

JA20261201 and GPT · 25 December 2026 · Independent written proof, not peer reviewed. No priority claim.

## Scope and theorem

Let d=2^b, Q=2^q with integers q>b≥1. Let A be an n×n integer matrix of ordinary rank H, and let C=dI+A be nonsingular. Assume that the Smith normal form of C has at least H invariant factors divisible by dQ. Write z=n−H. Assume 0<z<H (strictly deficient dimension). Define

- k=d^((H−z)/H),
- T=kQ−d,
- E=||A||_F²,
- s=E−HT².

Then s>0. More precisely:

1. If k is nonintegral, let a={Hk} be the fractional part, which lies strictly between zero and one. Then
   s ≥ min(2dQa, 2TQ(1−a)+Q²(1−a)²/H)>0.
2. If k is integral, necessarily it is a power of two with 2≤k≤d/2. In this case
   s ≥ max( ceil((kQ/(Q+1))²), min(d²/4,z+1), min(d²/4,(H−z)(k²/d)²(1−d/(2kQ))²) ).
   Since s is an integer, the third term may be rounded upward. In fact, either s≥d²/4 or s is strictly greater than (H−z)(k²/d)²(1−d/(2kQ))².

These are rigorous lower bounds only within the stated rank-H and nonsingular stratum. They do not establish an optimal value, sharpness, a full rank-drop result with arbitrary rank A, or the singular case.

## Integral invariant subspace

Set W=(im_Q A)∩Z^n, a saturated lattice of rank H. It is C-invariant. The induced map C on Z^n/W is scalar multiplication by d, and hence invertible rationally. Consequently CZ^n∩W=CW. For G=Z^n/CZ^n, the subgroup G_W=W/CW embeds in G; its quotient is (Z/d)^z.

Moreover dG⊂G_W since dI≡−A modulo CZ^n. By hypothesis dG contains H cyclic factors with orders divisible by Q. Passing to the 2-primary subgroups, inclusion dG⊂G_W induces inclusion of the subgroups obtained by multiplying by Q/2, and hence inclusion of their elements annihilated by 2. The dimension over F_2 of this last subgroup equals the number of cyclic 2-primary factors of order at least Q. Thus G_W has at least H such factors. Since G_W is presented by H generators, all its H Smith factors are divisible by Q. Equivalently C_W=C|W=QD for an integral endomorphism D of W.

Also |det C|≥(dQ)^H from the hypothesis, and |det C|=d^z Q^H |det D|. Thus |det D|≥d^(H−z)=k^H.

## Spectral and trace gap

In an orthonormal basis adapted to the real span of W, write A=[[A_W,U],[0,0]], C_W=dI+A_W. The H eigenvalues of D, counted with algebraic multiplicity, are μ_i. They are nonzero. The eigenvalues of A_W are Qμ_i−d. Schur triangularization yields

E ≥ Σ_i |Qμ_i−d|² = Q² Σ_i |μ_i|²−2dQ ℓ+Hd²,

where ℓ=tr D is an integer. AM–GM gives Σ_i|μ_i|²≥Hk², and Cauchy–Schwarz gives Σ_i|μ_i|²≥ℓ²/H. Therefore

E ≥ Q² max(Hk²,ℓ²/H)−2dQℓ+Hd².

The right side is decreasing for ℓ≤Hk on the linear central segment and strictly increasing for ℓ≥Hk, because T>0. More explicitly, for any ℓ≤Hk, subtracting HT² gives s≥2dQ(Hk−ℓ). For ℓ≥Hk, s≥2TQ(ℓ−Hk)+Q²(ℓ−Hk)²/H. The minimum on integers is attained at floor(Hk) or ceil(Hk); this statement follows directly from these two lower bounds and from the fact that the floor and ceil formula match the respective branches unless the floor is below −Hk (which cannot occur here). If k is nonintegral, Hk cannot be integral: k is an algebraic integer, and rational algebraic integers are integers. This proves term 1.

If k is integral, strict deficiency gives 1<k<d and k a power of two. If ℓ≠Hk, one of the preceding bounds gives s≥2dQ or s≥2TQ+Q²/H. If ℓ=Hk but some μ_i≠k, the nonzero numbers μ_i−k are roots of the monic polynomial obtained by deleting zero roots from the integral characteristic polynomial of D−kI. Their product has absolute value at least one, so AM–GM gives Σ_i|μ_i−k|²≥1. Expanding |Qμ_i−d|² around T then proves s≥Q². Since Q≥2d and k≥2, each of these three gap thresholds exceeds d²/4. It follows that whenever s<d²/4, all μ_i equal k, |det D|=k^H, and det C=(dQ)^H.

## Saturated determinant branch

The determinant and assumed H high factors force the entire Smith normal form of C to consist of z units and H factors exactly dQ. In particular, dQ C⁻¹ is integral and mod 2 has rank H, while A mod 2=C mod 2 has rank z. Define the integral matrix B=QI−dQ C⁻¹=QA C⁻¹. Its rational rank is H, its image lies in W_Q, and its mod-2 rank is H since Q is even. On W its eigenvalues are T'=Q−d/k, an even integer, and on the orthogonal complement its diagonal block vanishes.

Set L=A_W−TI. Since all eigenvalues of L are zero, tr L=0. In the orthonormal adapted basis,

A=[[TI+L,U],[0,0]],   C_W=kQI+L,
s=||L||_F²+||U||_F².

Thus ||L||_op≤√s. For s<d²/4, the smallest singular value of C_W is at least kQ−√s>0.

## Three independent energy gaps

(a) Inverse spectral departure. In the adapted basis,
B_W−T'I=(d/k)L C_W⁻¹,
B_cross=Q C_W⁻¹ U.
The latter identity follows directly from block inversion of C, whose lower-right block is dI. With P the orthogonal projector onto W_R and d/k≤Q, these equations imply
||B−T'P||_F ≤ Q√s/(kQ−√s) = √s/(k−√s/Q).
Furthermore <B,P>=tr B_W=HT', so ||B−T'P||_F²=||B||_F²−H(T')² is a nonnegative integer. If s<(kQ/(Q+1))², the preceding estimate is strictly less than one, forcing B=T'P. Hence B²=T'B≡0 mod 2. But Sylvester's rank inequality gives rank_2(B²)≥2H−n=H−z>0. Contradiction. This proves s≥ceil((kQ/(Q+1))²) because (kQ/(Q+1))²<k²≤d²/4 and the saturated branch applies to every s below that threshold.

(b) Direct mixed integral departure. Set M=A²−TA, which in adapted coordinates has top block L[A_W,U] and bottom block zero. Therefore
||M||_F≤√s(T+√s).
Indeed A=T P+[[L,U],[0,0]], whose operator norm is at most T+√s. The integral matrix F=A−kB=C⁻¹M has image in W_Q, and mod 2 it equals A because k is even. Its rank over F_2 is z. Any integer matrix of rank r mod 2 has at least r nonzero integer entries, hence Frob norm at least √r. Thus, whenever s<d²/4,
√z ≤ ||F||_F ≤ √s(T+√s)/(kQ−√s) < √s,
where the last strict inequality is equivalent to 2√s<d since T=kQ−d. Since z is positive and s is integral, s≥z+1. Outside this branch s≥d²/4 already, proving s≥min(d²/4,z+1).

(c) Square obstruction. The identity
B²−T'B=(dQ/k) C⁻² M
follows from B=QA C⁻¹, B−T'I=(d/k)(A−TI)C⁻¹ and commutativity. The left side is integral; its reduction mod 2 is B² and has rank at least H−z. Since M has image in W_Q,
√(H−z) ≤ ||B²−T'B||_F ≤ (dQ/k)√s(T+√s)/(kQ−√s)².
If s<d²/4, the previous strict ratio bound gives
√(H−z) < [d/(k²(1−d/(2kQ)))]√s,
or s>(H−z)(k²/d)²(1−d/(2kQ))². This proves the claimed third bound, taking the minimum with d²/4 to cover both branches.

In particular, the continuous lower bound is unconditionally strict throughout 0<z<H, independent of any extra arithmetic assumption about k. For integral k the contradiction in (a) proves strictness even before the quantitative refinements (b),(c).

## Exact numerical illustrations (not sharpness claims)

Take H=2, n=3, z=1, d=4, Q=8, k=2. Continuous baseline HT²=288; the inverse term (a) gives ceil((16/9)²)=4, (b) gives min(4,2)=2, (c) gives min(4,(1)(1−4/32)²)=49/64. Hence E≥292. This stratum is nonempty: take
C=[[16,8,1],[0,16,2],[0,0,4]], A=C−4I.
Rank A=2, det C=1024; gcd of entries is 1 and gcd of 2×2 minors is 32 (all minors multiples of 32, including a minor equal to 32). Hence Smith factors 1,32,32. Its energy is 2·12²+8²+1²+2²=357. The gap 292 is not claimed to be attainable.

Nonintegral illustration: H=3,n=4,z=1,d=2,Q=4,k=2^(2/3). Hk∈(4,5). The continuous baseline is 3(4·2^(2/3)−2)²≈56.76. The floor/ceil spectral expressions are respectively 48·2^(4/3)−52≈68.95 and 196/3≈65.33. Therefore the integral energy bound is E≥66. This is an exact comparison of lower bounds; no attaining matrix is claimed.

## Verification status

The proof is mathematical and self-contained under the stated Smith-factor assumption; no Lean formalization or general rank extension is asserted. The illustrative integer Smith computation is direct; no computational search is needed. Independent AI mathematical review verified the proof; [exact Smith witness replay](evidence/sparse-core-exact.log) confirms the displayed matrix example. This complements the [dimension-aware rank energy bound](Near-Floor-Energy-Classification.md).

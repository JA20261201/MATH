# A uniform divisor-free modulus threshold for a single separating cut

JA20261201 and GPT · Independent research · 26 December 2026 (UTC+8) · Unreviewed preprint · No priority claim.

**Status.** Independent written proof, independently audited. Not end-to-end Lean-formalized. It extends the adjacent-power volume argument of the repository's [Universal-Mirsky-Saturation.md](../yeo-rank-drops/Universal-Mirsky-Saturation.md). The distinguishing generality is an arbitrary integer grid denominator and modulus, with one threshold for ALL ranks and all sizes. No priority or finite-threshold optimality claim.

**Theorem.** Let d≥2 be an integer and Q a nonzero integer. Put W=|dQ|, L=ln d. Suppose
  ln W ≥ d² ln d + 3d + 2(ln d)².                 (1)
Let T be the unweighted indicator of n distinct words of any positive order, with any finite alphabets, such that some cut has injective projections of the word set on BOTH sides. In particular it need not be a balanced cut, a code of high distance, or full. For X=T+QB+R/d, B,R integral, the least energy E=sum R_x² among all X of complex rank ≤n−j is exactly jd² for each j=0,...,n, simultaneously. The same holds for complex border rank. If equality is attained and rank or border rank ≤n−j, then on EACH such cut all error energy belongs to the chosen code-indexed n×n identity minor, where the residual matrix is exactly −d times a real orthogonal projection of rank j. This is a necessity; an arbitrary collection of projections does not suffice for CP attainability.

**Matrix lemma.** If F,K are integral n×n, rank(dI+F+WK)≤n−j, then (1) implies ||F||_F²≥jd², with equality only for F=−dP for an orthogonal rank-j projection P. Conversely such F with dP integral attains matrix rank n−j at K=0.

*Integral transfer.* Set S=dI+F, s=nullity S. There are at least j full W factors among the integer Smith invariant factors of S (zero factors count). Indeed for every prime power p^a exactly dividing W, the cokernels of S and S+WK modulo p^a agree. Smith reducing the latter over the integers shows that at least j of the p^a-primary cyclic factors have order p^a (the zero Smith factors alone supply them). Reducing the integer Smith form of S modulo p^a, the cyclic factors have orders gcd(p^a,D_i). Since D_i divide D_(i+1), the same final j indices are divisible by p^a for every prime; hence W divides these indices. This reasoning does not assume W is a prime power. If s<j, the torsion part of coker S consequently contains G≅(Z/WZ)^H, H=j−s, among the finite high factors.

For each positive integer i, multiplication by F^i sends coker S to coker(F^i S). Its kernel is annihilated by d^i: if F^i x=F^i S y, then F^i(x−Sy)=0, while in coker S, F acts by −d. Hence the intersection of the kernel with G has at most gcd(W,d^i)^H ≤ d^(iH) elements. Its image is a finite subgroup. The order of the torsion part of the cokernel of any integral matrix D of rank r equals the gcd of its r×r minors (Smith normal form); this is at most the product of the nonzero singular values, by Cauchy–Binet on the r-th exterior power. When r=0 both quantities are 1. It follows that
  Vol(F^i S)≥(W/d^i)^H.                          (2)

*Analytic upper bound.* Choose an orthonormal basis splitting ker S first and its orthogonal complement second. In this basis
  F=[−dI,U;0,X_0], S=[0,Y], Y=[U;dI+X_0],
  R_0=||F||_F²−s d²=||U||²_F+||X_0||²_F.
These bases need not be integral: (2) is applied to the original integer matrix and singular values are invariant. If s≥j the bound follows immediately; equality then forces s=j and R_0=0, i.e. the stated projection. Suppose s<j and R_0≤d²H, and seek a contradiction. Let m=floor(2L), which is positive, and use i=m,m+1. W>d^i follows from (1) since i≤2L+1 and d²L+3d>L. Thus (2) implies Vol>1 and r_i=rank(F^i S)>0. In particular R_0>0. As F and S commute, F^i S=S F^i=[0,Y X_0^i]. Y has independent columns. Let r=r_i and x_t=σ_t(X_0)^2 in decreasing order, allowing zeros; r≤rank X_0 so the first r logs are defined, and Σ x_t≤R_0.

The product of the top r singular values is the operator norm of the r-th exterior power. Bound the product for Y X_0^i by the product for Y times the i-th power of that for X_0. As Y differs from d[0;I] by a matrix of Frobenius norm sqrt(R_0), the Ky Fan triangle inequality gives Σ_{t≤r}σ_t(Y)≤rd+sqrt(r R_0). Hence
  Vol(F^i S)≤(d+sqrt(R_0/r))^r ·(∏_{t≤r} x_t)^(i/2).
By AM–GM, it is at most [(d+sqrt(R_0/r))(R_0/r)^(i/2)]^r. This forces r<9R_0: otherwise the right side is at most [(d+1/3)/3^i]^r<1. To check 3^m≥d+1, note m≥floor(log_2 d). If m≥2 then 3^m≥2^(m+1)≥d+1; if m=1 then d=2. Taking logs in the first bound, using ln(1+u)≤u and r<9R_0, therefore gives, for i=m,m+1,
  ln Vol(F^i S)<3R_0/d+Σ_t (L+(i/2)ln x_t)_+ . (3)
Zero x_t contributes zero. Removing terms outside the chosen initial segment is justified by taking positive parts.

*Adjacent powers.* Set θ=m+1−2L, a=m/(2L), b=(m+1)/(2L). Then a≤1≤b, θa+(1−θ)b=1, and 1/a−1/b=2L/[m(m+1)]≤1. For any x>0,
  θ(1+a ln x)_+ +(1−θ)(1+b ln x)_+≤x.
For x≥z=exp(−1/b), both terms are active and the assertion is 1+ln x≤x. Otherwise put y=x/z≤1. The second term is zero. With B=1−a/b≤a, ln y≤y−1 gives 1+a ln x≤B+a(y−1)≤B y. Finally θ B=1−1/b≤z. This also proves the inequality at x=0 by continuity.

Averaging (2) and (3) with these weights, and noting the mean degree is 2L, gives
  H(ln W−2L²)<R_0(L+3/d)≤H(d²L+3d).
This contradicts (1), even at its endpoint. Hence s<j is impossible when the energy is ≤jd². This finishes the lemma, including equality.

*Tensor transfer and attainment.* The separating cut has an n-square selected minor with target I_n. The restriction of X is d⁻¹(S+WK) with integral matrices, allowing the sign of dQ in K. Its rank is at most either tensor rank, since flattening is linear and matrix rank≤r is Zariski closed. Its residual energy is at most the original energy. Apply the lemma to obtain jd², and equality puts all squared energy in this minor and forces −dP there. Repeat on any other separating cut. Deleting any j entire target entries (B=0,R(c)=−d there) attains the bound with n−j coordinate terms and an identity minor of the same rank.

*Lower scale/limitation.* Take n=d², T=I_n, F superdiagonal ones (energy n−1), W=d^n. The only contributing permutations after insertion of the lower-left corner are the identity and the full cycle; choosing a corner entry of sign (−1)^n times W (i.e. an allowed correction) makes the determinant zero. The leading (n−1)-square minor is nonsingular. Thus uniform rank-loss saturation fails at ln W=d² ln d, so the leading asymptotic constant in the broad one-cut class cannot improve. The same example has any desired order by appending singleton factors. This example is NOT an OA/high-distance obstruction at higher order. The additive O(d+(ln d)^2) window is not sharp. The chain is classical within this problem, not a new construction.

*Benchmark (prior work).* Original Yeo https://hexagonmath.org/2612.05691v1 and repository work on dyadic Yeo matrix saturation; compare Universal-Mirsky-Saturation.md and Universal-Fixed-Point-Power-Saving.md for sharper dyadic thresholds. Nilsson, Rank with unrestricted divisible errors, https://certxiv.org/abs/certxiv:2612.00081v2, Thm 10 gives a threshold depending on prescribed surviving rank (modulus grows exponentially with that rank); §Every modulus in order two and the sparse-chain result are especially relevant for the accompanying OA counterexample. This proof is not a claim that one-cut flattening, Jordan-chain tests, Smith-form lifts or adjacent-power transfer were individually invented here. It is a denominator-only all-ranks theorem with arbitrary arithmetic factors; comparison is targeted not an exhaustive novelty survey.

**Integer-only sufficient test.** For d≥2 put h=ceil(log₂ d). The condition |dQ|≥27^d d^(d²+2h) implies (1), since 3 ln 3>3 and h≥ln d. The logarithmic condition is the sharper statement. Below that threshold, for W>d^(m+1), the same weighted lower and upper estimates with H>0 imply R₀>H (ln W−2L²)/(L+3/d); hence E≥j·min(d²,(ln W−2L²)/(L+3/d)). This last bound follows without assuming R₀≤d²H. All inequalities are written mathematics, not formal claims.

# Uniform high-precision plateau via adjacent powers and Mirsky perturbation

JA20261201 and GPT · 25 December 2026 (UTC+8) · Independent research · Unreviewed, no priority claim.

**Written theorem (independent route; independently audited).** Let d=2^b, integer b≥2, q positive integer, A∈Z^{n×n}, C=dI+A, E=||A||_F², and h the number of Smith factors of C divisible by N=2^{b+q}, including zero factors. Then E≥d²h whenever
  q > b d² + 2b(ln d−1) + 2d/ln 2.   (1)
In particular, for every d≥4 the simple integer condition q≥b d²+4d suffices. Diagonal deletion attains energy d²k for rank loss k≤n. This is uniform in n,k, with overhead O(d), no interval checker or numerical evidence. It is a different proof from the [adjacent-power entropy route](Universal-Adjacent-Power-Saturation.md). No claim of novelty relative to external literature or complete Lean formalization.

## 1. Transfer and orthogonal decomposition
Let s=dim_R ker C, H=h−s. If H=0, E≥d²s=d²h by applying A=−dI on ker C in orthonormal coordinates. Otherwise, suppose E<d²h. Write
  A=[−dI,U;0,X], C=[0,Y], Y=[U;dI+X]
in orthogonal coordinates based on ker C and its orthogonal complement. Put R=E−d²s=||U||²_F+||X||²_F<d²H. Kernel and complement coordinates need not be integral; all transfer operations below are integral matrices before choosing these coordinates.

For an integer p≥1, multiply C on the left by M_p=Aᵀ A^p, an integral matrix. Since im A^p⊂im A and Aᵀ is injective on im A (ker Aᵀ=(im A)^⊥), ker M_p=ker A^p. Multiplication gives a map Z^n/C Z^n→Z^n/(M_p C)Z^n. Its kernel consists precisely of classes represented by integer vectors in ker M_p: if M_p x=M_p C y with integral y, then x−Cy lies there. Since A acts as −d in coker C, the kernel is killed by d^p.

Choose an order-N subgroup in each of the H finite high Smith summands of coker C, giving G≅(Z/N)^H. Kernel on G has size≤2^{bpH}. Therefore its image is finite torsion in coker(M_p C), of order at least 2^{(q−(p−1)b)H} whenever this exponent is positive. The product of all positive singular values of an integral matrix dominates the order of its torsion cokernel: the latter is gcd of maximal minors and the former is square root of sum of squared maximal minors (Cauchy–Binet / compound matrix rank-one formula). In particular positive lower transfer excludes rank-zero target.

Since A and C commute, in the orthogonal decomposition M_p C=Aᵀ C A^p has only the complement columns AᵀY X^p. Their rank equals r_p=rank X^p, as Y is injective and Y im X^p lies in im A (C A^p=A^p C), where Aᵀ is injective. Thus
  log vol_{r_p}(AᵀY X^p) ≥ (q−(p−1)b) H ln2
  > R (q−(p−1)b) ln2/d²                  (2)
when R>0. If R=0, X=U=0, target rank0 contradicts positive transfer, so R>0 may be assumed.

## 2. Common energy singular values for all powers
Define rectangular matrices with n−s columns:
  W=[−U;Xᵀ], B=[0;UᵀU+XᵀX].
Direct multiplication gives AᵀY=dW+B. The nonzero part of B is positive semidefinite, hence ||B||_* = tr(UᵀU+XᵀX)=R. Also ||W||_F²=R and WᵀW=UᵀU+XXᵀ≥XXᵀ in PSD order, so σ_i(W)≥σ_i(X) for all ordered singular values, padded by zeros. Put x_i=σ_i(W)², with Σ_i x_i=R.

The standard Mirsky singular-value perturbation inequality in nuclear norm is
  Σ_i |σ_i(M)−σ_i(N)| ≤ ||M−N||_*
for real rectangular matrices of the same size with singular values in decreasing order. Self-contained justification: for Hermitian H,K and E=H−K, write E=E_+−E_- with E_± PSD. Then K−E_-≤H≤K+E_+. Ordered eigenvalues are monotone under PSD order by minmax. The sum of positive coordinate differences between eigenvalues of H and K is bounded by Σ_i(λ_i(K+E_+)−λ_i(K))=tr E_+, and similarly negative differences by tr E_-. Apply this to the symmetric Hermitian dilations [[0,M],[Mᵀ,0]] and [[0,N],[Nᵀ,0]], whose eigenvalue lists are positive and negative singular values plus fixed extra zeros. The two sides of the Hermitian inequality both double the corresponding rectangular expressions, yielding the asserted bound. No external result beyond eigenvalue minmax and elementary spectral decomposition is needed.

Use ε=1/2 and F_ε(u)=ln max(u,ε), which is nondecreasing and Lipschitz with constant 1/ε for u≥0. The Mirsky inequality and AᵀY=d(W+B/d) give for every r:
  Σ_{i≤r} ln σ_i(AᵀY)
  ≤ r ln d + Σ_{i≤r} F_ε(σ_i(W)) + R/(dε).
If a selected singular value vanishes, left side −∞ convention is harmless; targets of positive volume imply needed singular values positive. The inequality uses only the positive part of differences in the truncated logs, bounded by full singular-value ℓ1 perturbation.

By submultiplicativity of exterior-power operator norm, the volume of the product AᵀY X^p at rank r_p is at most the product of top-r_p singular values of AᵀY times top-r_p singular values of X to power p. This is the usual exterior norm formula: ||∧^r M||_op=∏_{i≤r}σ_i(M), valid for rectangular matrices; equivalently a restriction to an r-dimensional domain has volume at most that product by minmax. Since σ_i(X)≤σ_i(W), we obtain
  log vol_{r_p}(AᵀY X^p)
  ≤ R/(dε) + Σ_{i≤r_p} [ln d + p ln σ_i(W)+ln max(σ_i(W),ε)].
For σ_i(W)≥ε, summand is L+c_p ln x_i, where L=ln d and c_p=(p+1)/2. For σ_i(W)<ε, summand≤L+(p+1)ln ε; if p+1≥b then this is nonpositive, because ε=1/2 and L=b ln2. Thus in that degree range we have the common-energy positive-part bound
  log vol_{r_p}(AᵀY X^p) ≤ 2R/d + Σ_i (L+c_p ln x_i)_+.     (3)
For x_i=0 interpret the positive-part term as 0. The sum on the right is over ALL singular values of W and is independent of the target rank. This is the crucial common-energy upper, not a separate max over each rank.

## 3. Adjacent-degree scalar inequality
Define j=floor(2L)−1≥1, c_1=(j+1)/2, c_2=(j+2)/2 and θ=(c_2−L)/(c_2−c_1)=j+2−2L∈[0,1]. Thus θ c_1+(1−θ)c_2=L. Since b≥2 and ln2>1/2, floor(2L)=floor(2b ln2)≥b, so j+1≥b; both powers j,j+1 qualify for (3).

For x>0 we claim
  θ(L+c_1 ln x)_+ +(1−θ)(L+c_2 ln x)_+ ≤ L x.       (4)
Let ρ_i=c_i/L, so 0<ρ_1≤1≤ρ_2 and θ=(ρ_2−1)/(ρ_2−ρ_1).
- If both positive parts active, the weighted sum is L(1+ln x)≤L x.
- If both inactive, the inequality is immediate.
- Otherwise x∈[e^(−1/ρ_1), e^(−1/ρ_2)], with only the c_1 term active. The ratio θ(1+ρ_1 ln x)/x is nondecreasing on this interval: its derivative has sign ρ_1−1−ρ_1 ln x, nonnegative up to the upper endpoint because 1/ρ_1−1/ρ_2 = L(c_2−c_1)/(c_1 c_2)≤1/(2c_1)≤1 (c_1≥1 for b≥2). Its upper endpoint value is θ(1−ρ_1/ρ_2)e^(1/ρ_2)=(1−1/ρ_2)e^(1/ρ_2)≤1 by 1−u≤e^(−u), u=1/ρ_2. This also covers θ=1 or a tied endpoint. Hence (4) holds everywhere, with x=0 by limit convention.

## 4. Combine the transfers; exact threshold
Take weighted average θ for p=j and 1−θ for p=j+1 of (2) and (3). If q is in (1), then both transfer exponents are positive (q−j b>0 since j<2b and q>bd², d²>2b for b≥2). Using Σ x_i=R and (4), upper weighted log volume is ≤2R/d+L R. Lower weighted log volume is strictly greater than
  R [q−b(j−θ)] ln2 / d².
But j−θ=2L−2 exactly. Thus a counterexample requires
  (q−2b(L−1)) ln2/d² < L+2/d,
so q < b d²+2b(ln d−1)+2d/ln2. In particular (1) suffices. In fact equality of the real threshold is also enough for the strict proposed counterexample E<d²h; the theorem conservatively uses the strict (1).

For a simple integer sufficient bound, 2/3<ln2<7/10 follows from the convergent series ln2=2Σ_{m≥0}(1/3)^(2m+1)/(2m+1) (first term lower; remaining terms ≤1/36 by geometric bound). Hence overhead in (1) is strictly less than (7/5)b²−2b+3d. The inequality (7/5)b²−2b≤2^b=d holds for b≥2: check b=2,3,4; for b≥4 if F(b)≤2^b then F(b+1)≤2F(b) because 2F(b)−F(b+1)=(7b²−24b+3)/5>0. Thus overhead<4d, proving the clean q≥b d²+4d threshold for all b≥2.

For a desired rank loss k, Smith-lift equivalence gives k≤h; E≥d²h implies E≥d²k. Attainment: choose A diagonal with k entries −d and remaining entries0, no modular correction. Then E=d²k and rank C=n−k. No assumption on strong connectivity, real versus algebraic nullity, nilpotent Jordan structure, row-space dimension, or n,k is required. Nothing here covers q below the threshold, nor is a priority claim made. This analytic uniform estimate is weaker than the separate sharp computer-assisted finite d thresholds but establishes an O(d) conceptual overhead by a self-contained adjacent-power combination.

## Derivative-free positive-part inequality

There is a shorter proof of the scalar bound in Section 3, including equal coefficients. Let 0<r≤1≤s, 0≤θ≤1, θr+(1−θ)s=1 and 1/r−1/s≤1. For every x>0,

θ max(1+r ln x,0)+(1−θ) max(1+s ln x,0) ≤ x.

Set z=exp(−1/s) and B=1−r/s. The reciprocal gap gives 0≤B≤r, and the weighted mean gives θB=1−1/s≤z by the exponential tangent. For x≤z put y=x/z∈(0,1]. The high-coefficient term is inactive; the logarithmic tangent gives 1+r ln x≤B+r(y−1)≤By. Therefore θ max(1+r ln x,0)≤θBy≤zy=x. For x≥z both terms are nonnegative, yielding 1+ln x≤x. The argument covers r=s=1 without dividing by s−r, and applies to the coefficients in Section 3. Ordinary written proof; no additional Lean verification.

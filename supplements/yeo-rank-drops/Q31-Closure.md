# Complete three-drop lower bound on the quarter grid

JA20261201 and GPT · 25 December 2026 (UTC+8) · Unreviewed independent mathematical research; no priority claim.

This closes q=31, the last missing precision for the case b=2, k=3 of [Yeo's §9 question](https://hexagonmath.org/pdf/2612.05691v1). Together with the [preceding proof](One-Kernel-Trace-Obstruction.md), for every integer q≥1 and n≥3 we have
```math
 F_3(n;2,q)\ge 3\min\{\lceil q/2\rceil,16\}.
```
For q≥31 equality holds in **every** dimension n≥3 by diagonal deletion, giving exact cost 48. For q≤30 equality holds whenever n≥3(ceil(q/2)+1) by the disjoint-path construction. This is a complete lower bound for d=4,k=3, not a proof of every k or every d, and it does not determine the exact costs when paths are too long for the ambient dimension. The matrix proof is independently reviewed written mathematics with exact finite certificates, not end-to-end Lean-verified.

## 1. Reduction and notation

We reuse the results proved in [High-Precision-Extensions](High-Precision-Extensions.md), [Precision-Interpolation](Precision-Interpolation.md), [Three-Drop-Refinement](Three-Drop-Refinement.md), [Terminal-Chain-Obstruction](Terminal-Chain-Obstruction.md), [Two-Kernel-Exclusion](Two-Kernel-Exclusion.md), and [One-Kernel-Trace-Obstruction](One-Kernel-Trace-Obstruction.md). In particular the true-nullity-two and nonsingular cases at q=31 have been excluded; true nullity at least three costs at least 48. By the component reduction using Yeo's first and second loss bounds and nonsingular result, it suffices to consider one weakly connected block A of integers, with C=4I+A, h≥3 admissible Smith zero factors modulo N=2^33, true nullity s=1, energy e≤47. Put u=rank A, w=e−u, r=u−1, n=size of A, p=e−n+1. Use r for the rank of the quotient of A by the −4 eigenspace; write m for the degree of its nonzero characteristic polynomial, J=r−m, and V=v₂ of its characteristic polynomial evaluated at −4. By the omitted-row, trace and Gram estimates in our preceding note,
```math
 p\le15,\quad 15\le w\le17,\quad r\ge30,\quad 2q=62\le 2J+V.
```
In particular −4 has algebraic multiplicity one (two roots would force w>24 by the squared singular product estimate), so the quotient used in the characteristic budget is valid. These constraints leave e=46,w=15,r=30; e=47,w=15,r=31; or e=47,w=16,r=30. The case e=46,w=15 has p≤14 and is excluded by exactly the trace and low-valuation Gram sieve of the preceding proof (its bounds use e≤q+15). We thus assume e=47 for the rest.

For strongly connected components (SCCs) B of A let W_B=||B||²−rank B, p_B=||B||²−size B+1, z_B=size B−rank B. There is exactly one singular corrected SCC, containing the −4 eigenvalue. It has W_B≥15 by the strengthened Gram rank-cost lemma. The sum of diagonal component rank costs is at most w; also p≥sum p_B, by selecting distinct unit-cost connecting edges after contracting SCCs. Each nontrivial SCC has no empty rows or columns; for a singleton these definitions remain valid. For an integral matrix M, P_M denotes the product of its positive squared singular values; this equals the sum of squares of its maximal-rank minors.

## 2. Global rank cost w=15

Here u=32,r=31,n=48−p. All other SCCs have W=0, so they are zero singletons or signed permutations and their nonzero eigenvalues have odd algebraic norm. The Gram bound P_A≤16 at rank cost 15 follows from the tangent log inequality at (16,1,…,1). Equality forces precisely these positive squared singular values; since A has eigenvalue −4 the corresponding eigendirection is reducing for A. In the case p≤14, the singular core has W_B=15 and z_B≥2, so the Gram sieve of [the previous note](One-Kernel-Trace-Obstruction.md) excludes any residual characteristic factor with norm divisible by 4. Thus V≤m. The budget 62≤2(31−m)+V forces m=0.

For p=15, z=n−u=1. Congruence C≡A mod4 implies at least three Smith factors of A are divisible by 4, counting zeros. Therefore two nonzero Smith factors are multiples of 4, every maximal-rank minor is divisible by 16, and P_A≥256, contradiction.

For p=14, z=2. At least one nonzero Smith factor is a multiple of 4, hence P_A≥16. Equality gives exactly one nonzero rank minor, of magnitude 4. Every nonzero column of A belongs to some column basis, and any pair of a row and column basis forms a nonzero maximal minor by rank factorization. Consequently the row space projector Π is an integral coordinate projector: exactly u columns are nonzero. For the primitive integral −4 eigenvector x,
```math
 A^TA=\Pi+15xx^T/(x^Tx).
```
Thus xᵀx divides 15, since the products of coordinates of a primitive integer vector have gcd 1. From m=0 and the reducing eigendirection, A^j=(-4)^j xxᵀ/(xᵀx) for sufficiently large integer j. Integrality now gives xᵀx dividing 4^j as well. Hence x is a signed coordinate unit. Its row and column are isolated −4, impossible in this weakly connected block with n>1.

For p=13, p_B≤13 gives z_B=16−p_B≥3 and by the basis-exchange lower bound
```math
 16\ge P_B\ge (z_B+1)^2\ge16 .
```
So z_B=3,p_B=13,P_B=16. There are exactly four row bases and four column bases and every associated maximal minor is ±1. Fix any row basis U of B. Then det(UUᵀ)=4 by Cauchy–Binet, so the orthogonal row-space projector Π_B=Uᵀ(UUᵀ)⁻¹U satisfies 4Π_B integral. With primitive reducing −4 eigenvector x of B, BᵀB=Π_B+15P_x and B^j=(-4)^j P_x (other eigenvalues zero). Thus xᵀx divides both 60 and 4^j, hence is at most 4. Write B=−4P_x+U_0 with U_0=P_x^⊥U_0P_x^⊥ of norm at most one. If x_i≠0 and x_j=0, entries B_ij and B_ji have modulus at most sqrt(1−x_i²/||x||²)<1, hence vanish. Strong connectivity implies x has no zero coordinate. Since size B≥4 from z_B=3 and its positive rank, size B=4 and B=−xxᵀ with all four x_i equal to ±1.

Since p=p_B, outside B all SCCs are zero singletons (m=0) connected by a tree of single off-diagonal signed unit edges after contracting B. The ambient dimension n=35 is larger than four, so some arc is incident with B. Primitive right and left integral kernel vectors of C restrict to c_R x and c_L x inside B. On the contracted directed tree a right kernel vector is supported only at vertices reaching B, the left only at those reachable from B; this follows by eliminating the triangular singleton equations, which have diagonal 4. The respective supports intersect only inside B. On an incoming arc to B the equation of that neighbor gives 4 times its right coordinate equal, up to sign, to a single core coordinate ±c_R; on an outgoing arc the analogous left equation gives the result for c_L. Thus at least one of c_R,c_L is divisible by 4. The left-right pairing is 4c_Lc_R and has 2-adic valuation at least 4. For any integer C of corank one with semisimple zero eigenvalue, writing its integer adjugate as a scalar times primitive right-left kernel outer product gives the gcd Δ of its maximal minors as
```math
 |\Delta|=|\mathrm{pd}(C)|/|y^Tx|,
```
where pd is the product of its nonzero eigenvalues (the trace of adj(C)). Here pd=4^34. Hence v₂(Δ)≤68−4=64, contrary to divisibility by N² with valuation66. This completes w=15.

## 3. Global rank cost w=16, singular core cost 15

Now u=31,r=30,n=48−p. The characteristic budget requires V≥2m+2, so at least one residual irreducible factor has constant coefficient divisible by 4 (if none, every valuation at −4 is at most 1 per factor, V≤m). Such a factor must lie in the singular SCC B if W_B=15, since the remaining components have total rank cost ≤1. To see this latter fact, each nonsingleton such component has size v_i, nonempty rows and columns and energy between v_i and v_i+1. All entries must be 0 or ±1. At energy v_i it is a signed permutation; at v_i+1 it has full rank and just one row of degree two, so its nonzero determinant has absolute value ≤2 by expanding permutations (at most two terms). Consequently none has a characteristic factor with norm divisible by 4. In either case v₂(det(4I+A_i))≤2v_i; for a singleton zero this is equality, for a singleton ±1 the valuation is zero.

If z_B≥2, the previous Gram sieve at W_B=15 excludes a high factor (P_B<9 versus P_B≥(z_B+1)²). Hence z_B=1,p_B=15 and p=15,n=33. Here 4≤P_B<9. If the gcd of maximal minors of B were even, independent row and column basis exchange would give at least four nonzero minors of size ≥2 and P_B≥16. Thus B mod2 has full rational rank v_B−1, and C_B=4I+B mod2 does too. Some maximal cofactor of C_B is odd. Deleting this row and column in the full triangular SCC ordering of C leaves a determinant that factors exactly into that core cofactor and the determinants of the other corrected SCCs. It has 2-adic valuation ≤2(n−v_B)<66, contradiction.

## 4. Global and core rank cost both 16

The unique singular core now has W_B=16, all other SCCs have W=0. At least one high factor lies in B as above. Write r_B=rank B−1≤30, so energy of B is r_B+17. Its z_B=17−p_B≥2. The following precise Gram sieves will be used.

Suppose a selection of its nonzero residual irreducible factors has total absolute norm at least L, with L=4 or 8. With total degree m_0, the product H of the top m_0+1 positive squared singular values of B is at least 16L² (exterior power spectral bound including the −4 eigenvalue), and the largest is ≥16. Put a=L^(2/m_0). If L=8,m_0=1, Schur's energy bound excludes that eigenvalue directly. Otherwise a≤16. If r_B=m_0, the top energy is at least 16+m_0 a>r_B+17 (m_0(a−1)≥ln L²>1), impossible. When r_B>m_0, define β=(r_B+1−m_0 a)/(r_B−m_0)<1. Positive remaining energy is necessary. The tangent log argument of the previous note, now with reference vector (16,a,…,a,β,…,β), bounds
```math
 P_B\le16L^2\beta^{r_B-m_0}.
```
For completeness, if S is the sum of the top m_0+1 squared singular values, then S−(16+m_0 a)≥a ln(H/(16L²)) by log tangents and x_1≥16. Bound the remaining log sum using the remaining energy at β; the extra log gain is at most (1−a/β)ln(H/(16L²))≤0. The [exact integer root bounds](evidence/q31_arithmetic.py) check all r_B≤30 and m_0; for L=4 the upper bound is <29, for L=8 it is <16. (The maximal upper bounds are below 28.799 and 13.032 respectively.) This is a finite scalar sieve, not enumeration of matrices.

If p=15, then n=33 and z_B≥2. The L=4 bound P_B<29 forces the gcd of maximal minors of B to be odd: otherwise at least (z_B+1)²≥9 nonzero minors each have modulus ≥2. By Smith decomposition, the image lattice of B localized at 2 is saturated in its rational span. The primitive right eigenvector x of eigenvalue −4 belongs to im_Q B, so x=Bz over Z localized at 2. For the primitive left eigenvector y, yᵀx=−4yᵀz, hence its pairing has valuation at least 2. Deleting a cofactor in B as before gives
```math
 66\le v_2(\Delta(C_B))+\sum_{i\ne B}v_2(\det C_i)
 = 2(n-1-m)+V-v_2(y^Tx).
```
For n=33 this forces V−2m≥4. The trace estimate of [the previous note](One-Kernel-Trace-Obstruction.md) then excludes it: tr A≤p−12≤3 and R≤31 give 8(tr A+4)+R≤87<128ln2. Here and below the scalar inequalities can be verified by rational arithmetic as in the accompanying script.

It remains p≤14, so z_B≥3 and P_B≥16. The L=8 Gram upper bound then establishes that the total absolute norm of all nonzero residual factors in B is less than 8. Since at least one factor has norm divisible by 4, there is exactly one such factor f of absolute norm 4; all other nonzero residual factors throughout A have norm one.

Put T=tr A+4, X=the sum of squared absolute values of all residual nonzero eigenvalues. We have X≤31, m≤31 (the latter from the integral nonzero eigenvalue norm product). Also T≤6 by p≤14 and the earlier trace/positive-diagonal bound tr A≤p−12. Thus by AM–GM,
```math
 |\det(4I+D)|/4^m\le (1+79/(16m))^{m/2}\le(575/496)^{31/2}<12.
```
Since V≥2m+2, this integer determinant is a power of two up to sign: its ratio to 4^m is divisible by 4 and less than 12, hence is 4 or 8. Every unit-norm irreducible factor g therefore has |g(−4)|=1, since it is odd. Such a factor has degree at least two (the degree-one unit roots ±1 give 3 or 5); some conjugate λ has |4+λ|≤1, hence |λ|≥3, costing energy at least 9. The remaining high factor f would have energy X_f≤22, degree m_f≤22, valuation v_f≥2m_f+6 (two extra degrees and no valuation from unit factors). But f(1)≠0, so the sum of |λ−1|² over its roots is at least m_f. The identity |4+λ|²=20+5|λ|²−4|λ−1|² gives
```math
 |f(-4)|/4^{m_f}\le(1+110/(16m_f))^{m_f/2}\le(21/16)^{11}<32
```
contrary to the required ratio ≥64. Thus there are no unit factors. The inequalities of this paragraph follow from monotonicity of (1+a/m)^m and the exact comparisons in the script. The only nonzero residual characteristic factor is f itself, of degree m.

Since f(0)=±4 and f(−4) is divisible by 16, reduction modulo 16 gives f'(0) odd. Thus zero is a simple root of f mod2. On the rational quotient by the −4 eigenspace, take the saturated zero-primary lattice of the induced A; the resulting integral corrected quotient on the nonzero part D has characteristic polynomial of D equal to f, so 4I+D has kernel dimension at most one mod2 and its 2-primary cokernel is cyclic. The quotient by the −4 eigenspace injects torsion from coker C (semisimplicity), including a subgroup (Z/N)^2. Mapping this subgroup to a cyclic group leaves an element of exact order N in the kernel: choose two cyclic images and cancel the one of smaller order by subtracting a multiple of the other generator. The kernel is the embedded nilpotent-block cokernel by the same exact lattice sequence used earlier. Its exponent divides 4^ℓ, where ℓ is the maximal zero-Jordan length, by the polynomial geometric-series identity. Thus ℓ≥17, J≥16 and m=r−J≤14.

We now strengthen the energy estimate on this unique nonzero residual orbit to X<20. Degree one is impossible, as f must have root +4 (the −4 root was removed), giving |f(−4)|=8, whose valuation is 3<4. Therefore 2≤m≤14. Pad the positive squared singular values of B by ones to length 31; their sum is 47, product P_B≥16. If X≥20, the top m+1 have sum S≥16+X≥36 by the singular-value domination of eigenvalues (equivalently complex Schur triangularization on the invariant eigenspace sum, followed by Ky Fan's Frobenius bound). The top value is ≥16. Applying log tangents to reference (16,20/m,…,20/m,11/(30−m),…,11/(30−m)) gives
```math
 P_B\le16(20/m)^m(11/(30-m))^{30-m}<16 .
```
Indeed the log increment is at most (x_1−16)(1/16−m/20)+(S−36)(m/20−(30−m)/11), both coefficients nonpositive for this interval. The strict integer comparison 20^m·11^(30−m)<m^m(30−m)^(30−m) holds for all these m, verified in the script. Contradiction. So X<20. Since T=tr A+4=tr B+4 (outside components have only zero eigenvalues), the required |f(−4)|≥4^(m+1) and AM–GM give
```math
 8T+X\ge16m(16^{1/m}-1)>64\ln2>44 .
```
If T≤3 the left side is strictly less than 44. Hence tr B≥0.

The final signed row-envelope lemma rules this out. If a strongly connected square integral B has eigenvalue −4 and p_B≤14, then tr B<0. The nonsingleton case has at least one off-diagonal per row. Each row is described by its diagonal d_i∈{−3,…,3} and descending absolute off-diagonal weights, with nonnegative cost d_i²+sum weights²−1, total cost ≤13. The zero-cost type is diagonal zero with one unit off-diagonal. Suppose tr B≥0; it is the sum of the diagonals of the positive-cost types. Normalize the maximum absolute component of a −4 eigenvector to 1. In a row of diagonal d_i, its modulus is bounded by the sum of off-diagonal weighted moduli divided by 4+d_i. The [independent exact signed-envelope script](evidence/q31_pf_certificate.py) enumerates all 86,652 multisets of positive-cost row types (174 types), 50,197 with nonnegative trace. Pad with fifteen identical zero-cost rows, sufficient since no off-support has more than fourteen entries, and round the new caps **upward** in fixed-point dyadic integer arithmetic. Specifically use the maximum weighted sum over distinct other-coordinate caps (sorted and excluding the current row); take the minimum with its previous cap. Extra copies of the unit type do not change the largest relevant caps since their caps remain identical. The normalized maximum must remain at least one. 21,654 cases are excluded by initial row sums, 28,541 more by at most three rounds, leaving exactly two:

- one row with diagonal −2 and eight unit off-diagonal entries, two rows diagonal +1 and one off-diagonal unit each;
- one row with diagonal −1 and twelve off-diagonal units, one row diagonal +1 and one off-diagonal unit.

All other rows have zero cost. Only the negative center can attain modulus 1 (zero-cost rows ≤1/4, positive rows ≤1/5). Its eigenvector equation forces every target of its eight or twelve distinct edges to have modulus exactly 1/4, since the target coefficients sum to eight or twelve and the required sums are two or three. These targets must be zero-cost rows with their unique edge pointing back to the center. The center plus these targets is closed under outgoing arcs, excludes the required positive-diagonal rows, and violates strong connectivity. This completes the final contradiction. The enumeration checks only row envelopes, not all signed matrices.

## Reproducibility, scope, and remaining problems

Run `python evidence/q31_arithmetic.py` and `python evidence/q31_pf_certificate.py` from this directory. All finite decisions here are exact integers with conservative rational bounds, rather than numerical eigenvalue tests. The Gram, characteristic lattice, maximal-minor, and sparse-envelope proof streams were independently checked before publication. The [Lean verification inventory](VERIFICATION.md) remains explicit about its exact scope. In particular this article is not a claim that all of these matrix arguments have end-to-end Lean proofs.

The original general question of arbitrary b and k remains open in this project. Other fractional grids, other codimensions, and cost determination when paths do not fit are separate problems. No claim of publication priority or peer review is made.

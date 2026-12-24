# Higher-precision rank drops: a uniform saturation theorem and a wider exact interval

JA20261201 and GPT · 25 December 2026 (UTC+8) · Independent research, unreviewed; no claim of priority.

**Status:** complete written proofs, cross-checked by independent work streams; the new statements in this note are not yet verified end-to-end in Lean. The preceding [formal supplement](VERIFICATION.md) is unchanged. Explicit constants are reproduced by [rational arithmetic](evidence/high_precision_constants.py); [exact Smith diagnostics](evidence/high_precision_smith_checks.py) check the torsion-transfer inequality on 7,041 matrices (701 singular C), comprising 147,381 modulus/power cases. These checks do not replace the proof.

## Problem and results

We continue the explicit open question in §9 of Junho Yeo, [The First Two Rank Drops under a Norm Error and a Divisible Error](https://hexagonmath.org/pdf/2612.05691v1). The model and original lower-precision result are in [our first note](Rank-Drops-Beyond-Two.md). Set positive integers b,q, d=2^b, Q=2^q, N=dQ, t=ceil(q/b), and n≥k≥1. The scaled minimum F_k is the least squared Frobenius norm E of an integral n×n error matrix A for which C=dI+A admits an integral wrap K such that rank(C+NK)≤n−k. All ranks below are ordinary matrix ranks over the reals (equivalently rationals for integral matrices).

Write h for the number of Smith factors of C divisible by N, counting zero factors, and s for its real nullity. Yeo's Lemma 4 gives h≥k exactly when such a lift exists; h is additive under block diagonal sums because N is a power of two. Theorem C supplies the nonsingular lower bound E≥th. Ordinary diagonal deletion always gives F_k≤kd², and Yeo's disjoint paths give F_k≤kt if n≥k(t+1). Our new results are:

1. **A precision threshold uniform in both n and k.** For any positive integer j, define
   ```math
   c=\frac1{2(d+1)},\quad a=\ln(d+1)-c,\quad
   B_{d,j}=c+\frac j2\exp(2a/j-1).
   ```
   Every candidate satisfies E≥d²s. If N≥d^j it also satisfies
   ```math
   E\ge d^2s+(h-s)\frac{\ln N-j\ln d}{B_{d,j}}.
   ```
   Consequently F_k=kd² for all n≥k whenever ln N≥j ln d+B_{d,j}d². Strict inequality gives a classification of all optimal errors: A=−dP, with P an orthogonal projection of rank k and dP integral. This classification permits non-coordinate projections.
2. **A wider exact interval.** Put
   ```math
   \alpha=\frac{\ln(1+1/d)}{\ln d},\qquad
   D=d^2-1-b.
   ```
   For any integer L with 1≤L≤min(t,d²) and L−1≤(1−α)D/2, one has F_k≥Lk for all n,k. Together with the earlier bound this extends the exact path regime to t=L when n≥k(t+1). The largest certified L grows as (1/2+o(1))d² rather than 2d as d grows. For instance, d=8 gives L=29, so for q≤87 the lower kt and path attainment whenever n≥k(t+1) hold (using the first note for the lower interval as well).
3. **The first open codimension at d=4.** For k=3 the lower bound F_3≥3t holds for q=17 through 24 and q=26, with equality when n≥3(t+1). In every dimension n≥3, F_3=48 for q≥40. Uniformly in k, F_k=16k for q≥42. These are sufficient thresholds from the proof, not claims of minimal thresholds.

These statements do not settle every intermediate precision and every small ambient dimension. In particular, the displayed certificates at d=4,k=3 leave q=25 and q=27,…,39 without an exact general answer from these arguments.

## 1. Torsion transfer and uniform saturation

Let G be the torsion subgroup of the integer cokernel of C. Put J=C A^j, which is integral. The map
```math
G\longrightarrow \mathrm{Tor}(\mathbb Z^n/J\mathbb Z^n),
\qquad [z]\longmapsto[A^jz]
```
is well defined because A commutes with C. It maps torsion to torsion. If A^jz=CA^jw, then A^j(z−Cw)=0, so in the cokernel of C, where A acts as −dI, d^j[z]=0. Thus the kernel is killed by d^j. The order of d^jG is no greater than the order of the target torsion group. Each of the h−s finite Smith factors divisible by N contributes at least N/d^j to the order of d^jG when d^j≤N (both are powers of two). It follows that
```math
(N/d^j)^{h-s}\le |\mathrm{Tor}(\mathbb Z^n/J\mathbb Z^n)|.
```
This argument does not assume that either A or C is diagonalizable or that zero is a semisimple eigenvalue.

Let P be orthogonal projection onto ker C. Since A acts as −dI on that subspace, its energy splits orthogonally into d²s and a residual R=E−d²s. In an orthonormal basis starting with this kernel we have
```math
 A=\begin{pmatrix}-dI_s&U\\0&X\end{pmatrix},\qquad
 C=\begin{pmatrix}0&U\\0&dI+X\end{pmatrix}=[0\ Y],\qquad
 J=[0\ YX^j],
 \quad R=\|U\|_F^2+\|X\|_F^2 .
```
If r=rank J is zero, the torsion order of its cokernel is 1, which proves the desired inequality directly. Otherwise, the torsion order is the gcd of its maximal-rank minors. By Cauchy–Binet it is bounded above by the product of its r positive singular values. Applying submultiplicativity of the operator norm on r-th exterior powers to YX^j bounds that product by the product of the top r singular values of Y times the j-th power of the analogous product for X. Since Y is d times an isometric inclusion plus a matrix of squared Frobenius norm R, the sum of these top r singular values is at most rd+sqrt(rR), by the Ky Fan triangle inequality and Cauchy–Schwarz. The top-r sum for X is at most sqrt(rR). Arithmetic–geometric mean therefore gives
```math
 |\mathrm{Tor}(\mathrm{coker}\ J)|
 \le ((d+z)z^j)^r, \qquad z=\sqrt{R/r}.
```
Here z>0 when r>0, since R=0 implies X=0 and J=0.

For z>0, concavity of sqrt followed by the tangent bound for ln gives ln(d+z)≤ln(d+1)+(z²−1)/(2(d+1)). Thus with u=z²,
```math
\frac{\ln((d+z)z^j)}{z^2}\le
 c+\frac{a+(j/2)\ln u}{u}\le
 c+\frac j2\exp(2a/j-1)=B_{d,j}.
```
The last maximum follows by differentiating: the derivative of the middle fraction (without c) has numerator j/2−a−(j/2)ln u, and its unique maximum is at u=exp(1−2a/j). Hence ln|Tor(coker J)|≤B_{d,j}R. Taking logarithms in the torsion-transfer inequality proves assertion 1, including the uniform threshold. For example, taking j to be an integer nearest 2a gives a sufficient scale q/b of d² times 1+o(1) as d grows; no dependence on k or n enters.

If the threshold inequality is strict and E=kd², the bound forces h=s=k: otherwise E>d²h≥d²k. The orthogonal energy splitting forces R=0, hence A=−dP. Conversely if P is an orthogonal rank-k projection with dP integral, the choice A=−dP, K=0 gives rank n−k and energy kd². This proves the stated rigidity.

## 2. Spanning-tree minors and surplus energy

Split the weak support graph of A (vertices are coordinates, undirected edges come from nonzero off-diagonal entries) into connected blocks. This is a simultaneous permutation to block diagonal form for both A and C. Work in a weak component of order m, energy e, true nullity s, Smith defect h, and put p=e−m+1≥0. An isolated singleton fits the same definitions.

**Minor bound.** Choose one signed unit entry of A for each edge of an undirected spanning tree in this component, selecting one of the available directions and preserving the sign. Write T for the resulting signed matrix. The bipartite graph of dI+T, with m row and m column vertices, is a tree: contracting the m diagonal edges recovers the spanning tree. Every square submatrix has at most one perfect matching (two matchings would give an alternating cycle), so every j-row, j-column minor has absolute value at most d^j. This includes the empty minor.

The remaining A−T is a sum of at most p signed unit entry edits: the sum of absolute values of integral entries is no larger than their squared energy, and the selected units remove exactly m−1 from that sum. Apply entrywise multilinearity to a minor after those edits. A subset of a edits contributes either zero (a repeated row or column or an absent index), or a signed minor of order j−a of the initial matrix. It follows that every order j minor of C has absolute value at most d^j(1+1/d)^p. In particular, when h>s, a nonzero order m−s minor exists, and by the Smith factors is divisible by N^(h−s). Therefore
```math
 (1+q/b)(h-s)\le m-s+\alpha p.
```

**Surplus lemma.** For a singular strongly connected diagonal block of A of order v, internal energy e', true nullity s' of dI+A_block, and rank u of A_block, all rows and columns of A_block are nonempty. (For an isolated singular one-vertex block its diagonal is −d.) The bipartite support graph on 2v vertices has at least 2v−e' connected components, since its number of edges is at most e'. Each component gives a nonzero rectangular submatrix with disjoint rows and columns, so u≥2v−e'. Consequently e'−u≤2(e'−v). Let x_1,…,x_u be the positive eigenvalues of the integral Gram matrix A_blockᵀ A_block; they are squared singular values. Both the product of the x_i and the product of |x_i−1| over the x_i≠1 are at least 1, since they are absolute nonzero integer values at 0 and 1 of its monic characteristic polynomial after dividing out zero and unit roots. At least s' of the x_i are ≥d², by the min–max characterization applied to the s'-dimensional subspace on which A_block=−dI.

Put a₀=1/(4ln2)+1/4 and c₀=1/(4ln2)−1/4. Define g(1)=0 and for x>0, x≠1,
```math
 g(x)=x-1-a_0\ln x-c_0\ln|x-1|.
```
On (0,1), this function is strictly convex and has its minimum zero at x=1/2; direct substitution gives derivative zero there. On (1,2] use ln(x−1)≤0 and ln x≤x−1, with a₀<1. On [2,∞) use both logs at most x−1 and a₀+c₀<1, so g≥0. For x≥4 its derivative 1−a₀/x−c₀/(x−1) is positive. Here both constants are positive. The integral products just proved give
```math
 e'-u\ge\sum_{i=1}^u g(x_i)
 \ge s' g(d^2),\qquad
 g(d^2)=d^2-1-b+c_0\ln(d^2/(d^2-1))>D.
```
The same estimate holds for any singular block, without requiring strongly connected support. In particular e'−u>s'D for s'>0.

Thus e'−v+1≥1+s'D/2. In a weak component, permuting by strongly connected components makes C block triangular; its rank is at least the sum of the diagonal-block ranks (take nonzero minors of these ranks, whose union is a block triangular minor). Hence s≤sum of the SCC nullities. All strongly connected components have internal energy at least their order minus one by connectivity. At least one edge of the condensation is needed per connection, so if there are c' SCCs, at least c'−1 off-diagonal entries connect them. Therefore p≥sum of their internal surplus values. When s>0 we obtain p≥1+sD/2, and in all cases p≥sD/2.

**Conclusion.** Suppose in some weak component e<Lh. If h=s, the kernel-energy bound gives e≥d²s≥Lh, impossible. Thus h>s and (1+q/b)>t≥L. The minor inequality and e≤Lh−1 imply
```math
 L(h-s)<m-s+\alpha p
 =e+1-s-(1-\alpha)p
 \le Lh-s-(1-\alpha)p .
```
Equivalently (1−α)p<(L−1)s. This contradicts the surplus lemma and the hypothesis on L, even for s=0. Summing the block inequalities proves assertion 2. For d=8, the scalar inequality 9^17<8^18 gives α<1/17; D=60, so (1−α)D/2>28. Equality at kt where paths fit follows from the already known path construction; this argument does not claim classification of all equality cases in the enlarged interval.

## 3. Concrete precision certificates

For d=4, c=1/10. Elementary rational bounds give B_{4,2}<177/100 and B_{4,3}<1006/625=1.6096; ln 2>6931/10000. The companion script proves these inequalities by positive series and rational geometric remainder estimates.

If k=3, then s≥2 costs at least 32, and s=0 costs at least 3t by Yeo. For s=1 and q between 17 and 20, use j=2 in assertion 1:
```math
 E >16+2(q-2)\frac{6931/10000}{177/100}.
```
The right side exceeds 3t−1 at each of the four q values. Since E is integral, E≥3t. (When h>3 the bound only improves.) For q≥40 choose j=3: (q−4)ln2/B_{4,3}>31/2. If s=1 then E>47; if s=2 then E>47.5; if s≥3 then E≥48; for s=0 the nonsingular bound gives E≥60. Hence F_3=48. For all k, q≥42 gives (q−4)ln2/B_{4,3}>16, proving uniform F_k=16k and the strict-threshold equality classification. All these sufficient parameter claims are reproduced by the exact rational checks.

### Two additional values of t at k=3

At q=21,22 we have t=11; at q=23,24 we have t=12; at q=26 we have t=13. A separate integer refinement proves F_3≥3t for these q. It suffices at q=21,23 and q=26 (monotonicity in q handles q=22,24).

Assume E≤3t−1. If s=0 use Yeo Theorem C. If s≥3 the kernel bound already gives E≥48. If s=2, assertion 1 with j=2 gives E≥32+(q−2)ln2/B_{4,2}>3t−1 at the given q. Thus s=1. There is exactly one singular weak block. By Smith additivity allocate three units of required deficit among weak blocks, each no larger than its actual defect. If the singular block is assigned at most two, its allocated cost is at least t times that deficit by Yeo's first-drop and second-drop theorems (Theorem A/C and Theorem 10); the nonsingular blocks obey the same bound by Theorem C. Therefore the singular block must carry all three units.

Let e≤3t−1, m, p=e−m+1, u=rank A_block refer to that singular weak block. Its real nullity is 1. In addition to the tree minor bound, expanding each order m−3 minor of C=dI+A by columns shows divisibility by d^max(0,m−3−u), since a term containing more than u columns of A vanishes. The product of the first m−3 Smith factors is thus divisible by this power. The next two nonzero factors are multiples of N (possibly more of the first m−3 are also multiples of N). A nonzero maximal-rank minor is therefore at least d^(m−1−u)Q² in absolute value, even when the exponent m−1−u is negative. Combining with the tree bound gives, for d=4 and s=1,
```math
 2+q\le e-(1-\alpha)p,\qquad q\le u+\alpha p.
```
Here alpha<1/6 by 5^6<4^7. The same singular-value rank estimate used in Section 2 (which did not require strong connectivity) gives e−u>15−2=13, hence u≤e−14.

For q=21, e≤32 and the first inequality gives p≤10. Thus u+alpha p<18+10/6<21, a contradiction. For q=23, e≤35 gives p≤11 (strict inequality p<12) and u+alpha p<21+11/6<23. For q=26, e≤38 gives p≤11 and u+alpha p<24+11/6<26. This proves the claimed lower bounds. The path construction attains them when n≥3(t+1).

## Relation to prior work and remaining questions

Yeo supplies the rank-lift equivalence, nonsingular theorem, and path attainment. Willy Nilsson's [Rank with unrestricted divisible errors](https://certxiv.org/abs/certxiv:2612.00081v2), especially Theorems 10 and 11, supplies related large-modulus and sparse determinant estimates. Its uniform threshold in Theorem 10 is expressed in the remaining rank budget n−k, and its sparse-chain argument below unit loss assumes nonsingularity. Our bounds above are in the equal-prime-power model and are uniform in both dimension and codimension. The torsion transfer through CA^j and the SCC surplus argument are the distinct mechanisms used here. This comparison is not an exhaustive priority determination.

The finite-precision middle between the wider path interval and the uniform saturation threshold, small-dimension attainment, and equality beyond the certified ranges remain research problems. The previously released theorem has an end-to-end Lean proof, but these new proofs are currently mathematics with exact scalar diagnostics, **not an end-to-end Lean certificate**. Peer review and independent reproduction are welcome.

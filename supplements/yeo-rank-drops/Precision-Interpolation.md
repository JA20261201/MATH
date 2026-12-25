# Precision interpolation, normal matrices, and the first unresolved codimension

JA20261201 and GPT · 25 December 2026 (UTC+8) · Independent research, unreviewed; no priority claim.

This note extends [the high-precision bounds](High-Precision-Extensions.md) for Yeo's [open question](https://hexagonmath.org/pdf/2612.05691v1), §9. These are complete written proofs with independent mathematical review. The general new matrix arguments are not yet Lean-verified. Three new modules have been separately compiled and kernel-replayed: a full original-model strict lower bound and conditional scalar/integer checks for the written arguments. See [verification scope](VERIFICATION.md#high-precision-addendum).

Keep the notation of the preceding note: b,q positive integers, d=2^b, Q=2^q, N=dQ, t=ceil(q/b), n≥k≥1, C=dI+A for integral A, E=||A||²_F. Write h for the count of N-divisible Smith factors of C including zeros, s for real nullity; the rank-drop constraint is h≥k. Set alpha=ln(1+1/d)/ln d, G=d²−1−b.

**New independent Lean result.** In the original integral rank-lift model, if b≥2, k≥1 and q>2bd, then F_k≥2dk+1. The full theorem [HighPrecisionStrict.lean](high-precision-lean/HighPrecisionStrict.lean) applies the existing equality rigidity at t₀=2d; equality would force C nonsingular. Applying Yeo's path bound on the same lift at t₁=2d+1 contradicts equality. This does not rely on an unproved matrix premise.

## 1. A nearly full interval at integer exponent ratios

**Theorem.** For any integer L≤min(floor(q/b),d²) satisfying L≤(1−alpha)G+alpha, every admissible error has E≥L k. In particular if b divides q and t satisfies this condition, F_k=kt whenever n≥k(t+1). For d=8 this includes L=56, improving the previous threshold 29.

There is a fractional-exponent refinement. Set δ=q/b−t+1∈(0,1]. If t≤d², the full lower kt holds whenever either
```math
\delta\le1-\alpha,\qquad
(1+\delta-\alpha)G/2\ge t-1+\delta
```
or
```math
\delta\ge1-\alpha,\qquad
(1-\alpha)(G-1)\ge t-1.
```
If the paths fit, these sufficient conditions also give the exact minimum kt.

Proof. As in Section 2 of [the preceding note](High-Precision-Extensions.md), decompose the weak support into connected blocks. For one block put m=order, e=energy, u=rank A_block, w=e−u, p=e−m+1. For its Smith and real defects h,s we already have w>Gs if s>0 (two-log Gram eigenvalue estimate), p≥Gs/2 (strong-component surplus), and
```math
 (1+q/b)(h-s)\le e+1-s-(1-\alpha)p\qquad(h>s).
```
There is an additional Smith divisibility constraint. When h>s, every order m−h minor of C is divisible by d^max(0,m−h−u), by expanding in columns of dI+A. Thus the product of the first m−h Smith factors is divisible by that power, and the next h−s nonzero factors are multiples of N. Any nonzero order m−s minor has absolute value at least d^(m−s−u)Q^(h−s). The tree-minor upper bound in the preceding note implies
```math
 (q/b)(h-s)\le u+\alpha p=e-w+\alpha p.
```

First suppose L≤q/b and e<Lh. If h=s, the real kernel energy bound rules this out for L≤d². If s=0 use the prior nonsingular theorem. For h>s>0, combining the first minor inequality with e≤Lh−1 gives (1−alpha)p≤Ls−h≤(L−1)s. Combining the second with w>Gs gives (G−L)s+1<alpha p. They are incompatible when L≤(1−alpha)G+alpha. This proves the first claim after summing blocks. For d=8 use alpha<1/17 (9^17<8^18), G=60, so (1−alpha)G+alpha>56.

For the fractional refinement, suppose e<th and consider h>s>0. The first bound and 1+q/b=t+δ imply (1−alpha)p<(t−1)s. Taking weights 1−δ and δ on the first and second minor inequalities gives
```math
 t(h-s)\le e+(1-\delta)(1-s)-(1-\delta-\alpha)p-\delta w.
```
Therefore (1−δ−alpha)p+δw≤(t−1+δ)s−δ. If δ≤1−alpha, its left side is at least (1+δ−alpha)Gs/2, contradicting the first stated sufficient condition. If δ≥1−alpha, the negative coefficient of p allows use of the strict upper bound p<(t−1)s/(1−alpha), along with w>Gs. The resulting lower bound on the left side is at least (t−1+δ)s when (1−alpha)(G−1)≥t−1, again impossible. The h=s and s=0 cases use their earlier bounds exactly as before. Sum blocks and use the path upper construction when applicable.

## 2. One more exact case: d=4, k=3, q=25

In the preceding note q=17 through 24 and q=26 were settled at the path lower bound. We now fill q=25, t=13, giving the full interval from q=17 through 26. For q=25, assume E≤38. If s=0, Yeo's nonsingular result rules this out. If s≥3, real kernel cost suffices; s=2 is excluded by the torsion-transfer bound with j=2 from the preceding note. Thus s=1, and exactly as there we may allocate the defect three to components: if the singular block carries at most two, Yeo's first-two-drop theorems and nonsingular bounds force E≥39. So only a singular weak block carrying all three units of loss needs consideration.

We refine the two minor inequalities in Section 1. Choose a nonzero left kernel vector v of C. In its nonzero index set S the principal block A_SS has left eigenvalue −d. One of the strongly connected diagonal blocks B of A_SS has eigenvalue −d, so some row i of B has absolute row sum at least d (use the maximum row-sum norm). Since v_i≠0, row i of C can be omitted from a full-rank row basis. Choose an in-arborescence in B directed toward i; extend this tree to a weak spanning tree of the full block. It uses no edges from i to another vertex of B, and diagonal entries are not used. Select the signed tree units preserving the signs of A as before. The entries of row i inside B therefore account for at least d of the remaining signed unit edits and do not enter the selected nonzero maximal minor. The determinant upper bound becomes d^(m−s)(1+1/d)^(p−d) for that minor. This gives both inequalities of Section 1 with alpha p replaced by alpha(p−d).

At d=4, q=25, s=1 and h≥3, these become
```math
 27\le e-p+\alpha(p-4),\qquad
 25\le u+\alpha(p-4).
```
With alpha<1/6 and e≤38 they force p≤12 and u≥24. The Gram rank-cost bound gives w=e−u≥14, hence e=38, u=24, w=14.

Select any strongly connected diagonal block B' of the full A having eigenvalue −4. Its own w'=e'−u'≥14 by the Gram bound, while rank subadditivity across diagonal and off-diagonal blocks gives w≥sum of the diagonal block rank costs (each off-diagonal block has rank at most its energy). Thus w'=14. Since p≥p'=e'−m'+1 and z'=m'−u' satisfies p'=w'−z'+1, it follows that z'≥3.

Every row and column of A_B' is nonzero: this follows from strong connectivity, or the nonzero diagonal in a singular singleton. A rank-u' matrix having m'=u'+z' nonzero rows and columns has at least (z'+1)² nonzero maximal minors. To see this, choose a row basis, and for each nonbasis nonzero row exchange one basis row with a nonzero coefficient in its expansion. The resulting bases are distinct. Do the same for columns; every intersection of a row and column basis has full rank (by rank factorization). As the matrix is integral, Cauchy–Binet now gives product P of its positive squared singular values at least (z'+1)²≥16.

On the other hand one squared singular value x≥16. The remaining positive squared singular values y satisfy ln y≤y−1, so ln P≤ln x+w'−(x−1)≤ln16−1, since ln x−x decreases for x≥1 and w'=14. This contradicts P≥16. Thus F_3≥39 for q=25, with equality whenever n≥42. This completes the previously unresolved q=25 case without a finite search.

## 3. The full lower bound for normal residuals, and for real spectra with semisimple zero

**Theorem.** Suppose A is a real normal integral matrix (AAᵀ=AᵀA), or suppose A has all eigenvalues real and its generalized zero eigenspace equals its kernel. For every b,q,n,k in Yeo's model, E≥k min(t,d²). In the high precision regime t≥d² the minimum restricted to either class is kd², attained by diagonal deletion. Thus an arbitrary-matrix counterexample to the lower bound must be outside both classes; this is not a statement of global exactness.

For b=1 or t≤2d use the earlier general inequality. Now d≥4 and t>2d. Let a be the algebraic multiplicity of −d as an eigenvalue of A. Complex Schur triangularization gives E≥ad² plus the sum of squares of the moduli of the remaining eigenvalues. If a≥h this suffices. Otherwise use the saturated integer lattice in the generalized −d eigenspace (rational, invariant). In an integral basis adapted to that saturated lattice, the quotient C' has dimension n−a and is nonsingular. Such a basis exists by saturation and the Smith normal form. Taking the corresponding quotient-diagonal block of an available rank≤n−h lift proves that at least h−a Smith factors of C' are divisible by N. The quotient matrix A' has exactly the remaining eigenvalues, with semisimple zero, under either hypothesis of the theorem.

Next take the saturated lattice of the zero eigenspace of A'. It is invariant and A' acts by zero there, so C' acts by d. There is an exact sequence of finite abelian groups from the cokernel on this lattice, through coker C', to the cokernel on its quotient. The kernel of the map from coker C' to that quotient cokernel is killed by d. Consequently the 2-primary order of d·coker C' is at most the 2-primary order of the final quotient cokernel. In particular, writing v₂ for the 2-adic valuation, we obtain
```math
 q(h-a)\le v_2\left(\left|\prod_{\lambda\ne 0,-d}(d+\lambda)\right|\right).
```
Here and below the products include algebraic multiplicity. This uses only the diagonal action on the zero eigenspace and not a diagonalization over the integer lattice.

The factors from eigenvalues of modulus one contribute no 2-adic valuation. In the all-real case these eigenvalues are ±1, so this is immediate since d is even. In the normal case the corresponding rational invariant subspace is ker(AᵀA−I). On its integer lattice A and Aᵀ are inverse integral transformations. Hence A there is unimodular, and dI+A has odd determinant on that lattice. The characteristic polynomial on the remaining rational quotient is monic integral; the odd factor may be removed when bounding the 2-primary order.

Let m be the number of remaining eigenvalues λ, all different from 0,−d and with |λ|≠1. Put y_i=|λ_i|² and X=sum y_i≤E−ad². In the real-spectrum case the remaining λ are roots of a monic integral polynomial (remove the rational roots 0,±1,−d); both product y_i and product |y_i−1| are at least 1 by evaluating at 0,1,−1. In the normal case the multiset y_i is the spectrum of the integral Gram matrix after removing zero and unit roots and a copies of d² corresponding to −d. The same product inequalities follow at 0 and 1. If m=0 this is impossible when h>a, since the remaining determinant is 1. Otherwise for y>0,y≠1,
```math
 y-\ln y-\tfrac12\ln|y-1|>5/4.
```
The stationary minima of the left side occur at y=1/2,2, with values 1/2+(3/2)ln2 and 2−ln2 respectively; both exceed 5/4. Summing and using the product inequalities gives X/m>5/4. By triangle inequality, arithmetic–geometric mean, and Cauchy–Schwarz,
```math
 \left|\prod_{i=1}^m(d+\lambda_i)\right|
 \le(d+\sqrt{X/m})^m\le d^{\rho_d X},\qquad
 \rho_d=\frac{\ln(d+\sqrt{5/4})}{(5/4)\ln d}.
```
For the last inequality the ratio ln(d+sqrt(x))/x decreases for x≥5/4; differentiation gives x times the derivative of the numerator at most 1/2 while the numerator itself exceeds 1/2. Also rho_d decreases in d≥4 because it is (4/5)(1+ln(1+sqrt(5/4)/d)/ln d). Since sqrt(5/4)<9/8, the integer checks 41^72<2^386 and 73^9<2^57 yield rho_4<17/18 and rho_8<8/9, respectively. For d=4 we have b=2,t≥9, hence q/(bt)≥17/18. For d≥8, t≥17 and q/(bt)>1−1/t≥16/17>8/9. Taking 2-adic orders in the preceding quotient bound and bounding by the absolute determinant gives q(h−a)≤b rho_d X. Thus X≥t(h−a) and E≥ad²+t(h−a)≥h min(t,d²), as claimed.

In particular nonnormality can strictly improve the optimum. At d=8,q=171,t=57, the normal-class bound strengthens to E≥64k since q/b=57>(8/9)64, while the unrestricted signed paths have cost 57k when n≥58k. The normal minimum is exactly 64k by diagonal deletion. This shows a genuine separation between the classes, not merely a lower estimate.

The use of auxiliary logarithmic polynomials for algebraic trace bounds is classical; see e.g. C. J. Smyth, [Totally positive algebraic integers of small trace](https://doi.org/10.5802/aif.975). The particular application here concerns the dyadic torsion obstruction in Yeo's approximation model. Neither this note nor the preceding note claims a complete unrestricted solution or publication priority.


**Subsequent generalization.** [Multiple omitted rows](Multiple-Omitted-Rows-Cofactor.md) saves d signed unit edits for every independent geometric kernel direction, strengthens the integrated q33 nullity screen and extends the exact d=8 path range to L=57 (q=171). This is a later theorem, not a change to the historical proof above.

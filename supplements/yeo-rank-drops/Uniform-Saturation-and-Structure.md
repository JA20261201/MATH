# A stronger uniform saturation threshold and structural reductions

JA20261201 and GPT · 25 December 2026 (UTC+8) · Independent research · Unreviewed, no priority claim.

After closing the quarter-grid three-drop case in [the preceding work](Q31-Closure.md), we return to the full open question, following the same integral rank-lift model of [Yeo §9](https://hexagonmath.org/pdf/2612.05691v1). Write d=2^b, b,q positive, N=d·2^q, t=ceil(q/b), C=dI+A, E=||A||², h=number of N-divisible Smith factors including zeros, s=real nullity. The proposed full lower bound is E≥h min(t,d²). This note does not settle it in all parameters. It gives an improved **unconditional dimension- and codimension-uniform threshold at d=4** (all q≥39 rather than 42), and structural classes that satisfy substantially stronger bounds.

## 1. Adaptive polynomial transfer: uniform q≥40 for d=4

Recall the orthogonal block decomposition from [High-Precision-Extensions](High-Precision-Extensions.md), starting with the kernel of C:
```math
 A=\begin{pmatrix}-dI_s&U\\0&X\end{pmatrix},\qquad
 C=[0\ Y],\quad Y=\binom{U}{dI+X},\quad R=E-d^2s.
```
Thus R=||U||²+||X||², Y has full column rank, and powers of A induce powers of X on the complementary quotient. For an integer polynomial p, multiplication by p(A) induces a torsion-group map from coker C to coker(Cp(A)) whose kernel is killed by p(−d), by the polynomial factor identity p(A)−p(−d)I=C R_p. In particular for p(x)=x^j or p(x)=x^j(x−1), the 2-adic valuation of p(−d) is bj because d+1 is odd. For either choice, when q>(j−1)b,
```math
 |\mathrm{Tor}(\mathrm{coker}\ Cp(A))|\ge
 2^{(q-(j-1)b)(h-s)}.
```
The matrix polynomial factor and kernel implication have been separately verified in [Lean](high-precision-lean/TorsionKernel.lean); the finite-group order argument is written mathematics.

Fix j≥1 and 0<η<1. Let W=im X^j, r=dim W, M=X|W, and D=||M−I_W||². The subspace W is invariant. If r=0 the first transfer matrix has rank zero and torsion order 1, so we may assume r>0. Consider two cases.

**Case D≥ηR.** The trace identity 2tr M=||M||²+r−D≤(1−η)R+r implies
```math
 \|Y|_W\|_F^2
 = d^2r+2d\mathrm{tr}M+\|X|_W\|_F^2+\|U|_W\|_F^2
 \le (d^2+d)r+[1+d(1-\eta)]R.
```
Use the first polynomial J₁=CA^j=[0,YX^j]. The product of its r positive singular values is the product of r-volume of Y|W times the r-volume of X^j onto W; it is bounded by the product of the corresponding exterior operator norms. The r-volume of X^j is at most (R/r)^(jr/2) by exterior submultiplicativity and arithmetic–geometric mean on the largest r squared singular values of X. The torsion order, the gcd of all rank-size minors, is no larger than the product of the positive singular values by Cauchy–Binet. Put z=R/r and g=1+d(1−η). Then the log torsion bound per unit R is at most
```math
 \frac{\tfrac12\ln(d^2+d+gz)+(j/2)\ln z}{z}.
```
If R=0 the matrix is zero in this branch. For R>0, use the tangent to the first logarithm at z=1. Set L₁=d²+d+g, c₁=g/(2L₁), a₁=(ln L₁)/2−c₁. Maximizing the remaining scalar ratio gives
```math
 B_1=c_1+\frac j2\exp(2a_1/j-1).
```
The scalar maximization follows from the elementary log tangent as in [TorsionScalar.lean](high-precision-lean/TorsionScalar.lean).

**Case D≤ηR.** Use J₂=CA^j(A−I)=[0,Y|_W(M−I)X^j]. Let r' be its rank. If r'=0 the torsion order is 1 as above. Otherwise bound the r'-volume of the three factors by their Frobenius top-r' estimates: Y|W contributes at most (d+sqrt(R/r'))^r', by the Ky Fan inequality; M−I contributes at most (ηR/r')^(r'/2); X^j contributes at most (R/r')^(jr'/2). Thus for z=R/r' the log torsion per unit R is bounded by
```math
 \frac{\ln(d+\sqrt z)+\tfrac12\ln\eta+\tfrac{j+1}{2}\ln z}{z}.
```
The tangent ln(d+sqrt z)≤ln(d+1)+(z−1)/(2(d+1)) gives c₂=1/(2(d+1)), a₂=ln(d+1)−c₂+(ln η)/2 and
```math
 B_2=c_2+\frac{j+1}{2}\exp(2a_2/(j+1)-1).
```
Both cases therefore imply the unconditional estimate
```math
 (q-(j-1)b)(h-s)\ln2\le \max(B_1,B_2)(E-d^2s).
```
A sufficient uniform saturation threshold is q≥(j−1)b+d² max(B₁,B₂)/ln2. This is independent of n and k and requires no diagonalizability.

At d=4 choose η=3/4 and j=3. The exact bounds in [adaptive_scalar.py](evidence/adaptive_scalar.py) give B₁<1.547 and B₂<1.557<36 ln2/16. Consequently for every q≥40, every k and n≥k,
```math
 F_k(n;2,q)=16k .
```
The lower bound is strict when h>s and E=16h would otherwise hold; thus every exact minimizer at this threshold is A=−4P for an orthogonal rank-k projection P with 4P integral. Conversely these are minimizers by ordinary diagonal deletion or projection. The previously established all-k threshold q≥42 is improved by two bits; this proof does not assert q≥31 for all k. The same symbolic argument and exact root/Taylor comparisons in the script give unconditional sufficient thresholds q≥209 at d=8 (j=4, η=86/100) and q≥1060 at d=16 (j=5, η=97/100), improving 213 and 1069 respectively. They are sufficient, not claimed minimal.

### A left multiplier saving one modulus power

The polynomial map can also be followed by a noncommuting left factor. For integer j≥1, take B=AᵀA^j. Its kernel equals ker A^j, since im A^j⊆im A and Aᵀ is injective on im A (over the reals, ker Aᵀ=(im A)^⊥). The cokernel map induced by B from C to BC has kernel killed by d^j: if B(z−Cw)=0, then A^j(z−Cw)=0 and the polynomial factor identity applies. Thus it has the same torsion-transfer cost as A^j, not A^{j+1}.

In the above orthogonal decomposition put V=[U;X]. The formula
```math
 A^T Y=d\binom{-U}{X^T}+\binom{0}{V^TV}
```
shows by the Ky Fan triangle inequality that the sum of the top r singular values of AᵀY is at most d sqrt(rR)+R (the first summand has squared Frobenius norm d²R and the second has nuclear norm R). For r=rank BC>0, the top-r product is therefore at most [(d+z)z]^r for z=sqrt(R/r). Since BC=Aᵀ C A^j=[0,AᵀYX^j], the exterior volume of BC is at most [(d+z)z^{j+1}]^r. The same scalar inequality as in [our original uniform threshold](High-Precision-Extensions.md) gives a bound B_{d,j+1}R on its logarithmic torsion. In particular
```math
 (q-(j-1)b)(h-s)\ln2\le B_{d,j+1}R.
```
This saves exactly b in the sufficient precision threshold relative to the previous A^{j+1} argument, wherever j≥1 and the transfer exponent is positive. It independently gives d=4,j=2,q≥40; the adaptive theorem provides stronger certified d=8 and 16 examples. This argument uses no normality and no assumption about the elementary divisors of A.

### Sharper quarter-grid threshold: q≥39

For d=4 the left multiplier can be combined with the adaptive split to save one further bit. Use B=AᵀA², or B'=AᵀA²(A−I); their kernels equal the kernels of the respective polynomials without Aᵀ, since those images lie in im A. The torsion-transfer loss is two powers of 4 in either case, so the target lower torsion order is 2^((q−2)(h−s)). Assume R>0 and h>s; zero rank of either transfer matrix in its case is impossible for q>2. Set η=||U||²/R∈[0,1], W=im X², M=X|W, D=||M−I||². In the unfiltered case the target rank r is dim W: Y injective and im CA²⊆im A, on which Aᵀ is injective. In the filtered case let r be the rank of the filtered matrix. Write z=R/r.

If η≥7/1000, the top-r product of AᵀY is bounded by [(4+sqrt z)sqrt z]^r as above; X² has top-r product at most [(1−η)z]^r. Thus log torsion per R is bounded by
```math
 [\ln(4+\sqrt z)+(3/2)\ln z+\ln(993/1000)]/z .
```
By the earlier log tangent its maximum is at most B₁=1/10+(3/2)exp(2(ln5−1/10+ln(.993))/3−1)<1.6028.

If η<.007 and D≤.85R, use the filtered matrix B'C. The product upper bound is [(4+sqrt z)z²sqrt(.85)]^r; the argument is exterior submultiplicativity through X², (M−I)|W and AᵀY. Its log bound is at most B₂=1/10+2exp((2ln5−.2+ln(.85))/4−1)<1.6028.

Finally η<.007, D>.85R. Write T=tr M. Since ||M||²≤(1−η)R,
```math
 2T\le(0.15-\eta)R+r.
```
On W,
```math
 A^TY|_W=\binom0{X^T}(4I+M)+\binom{-4I}{U^T}U|_W .
```
For the first summand the nuclear norm is at most ||Xᵀ|W||_F ||4I+M||_F ≤ sqrt((1−η)R(20r+(1.6−5η)R)). For the second, the triangle inequality, Cauchy–Schwarz on singular values and the Frobenius product bound give at most 4sqrt(rηR)+ηR. Dividing their sum by r sqrt z thus gives an upper bound
```math
 S(\eta,z)=\sqrt{(1-\eta)(20+(1.6-5\eta)z)}+4\sqrt\eta+\eta\sqrt z.
```
The unfiltered transfer has log bound per R at most [ln F(η,z)+(3/2)ln z]/z, F=(1−η)S. If z≥2 the original simpler bound [ln(4+sqrt z)+(3/2)ln z]/z is decreasing there and at 2 is less than 1.375. For 0<z≤2, F is increasing in η over [0,.007]: write its first term as (1−η)^(3/2) sqrt(20+(1.6−5η)z). The magnitude of that term's negative derivative is below 9, the derivative of 4(1−η)sqrt η is above 23 for 0<η≤.007, and the remaining derivative is nonnegative. Consequently F≤F(.007,z), a positive concave function of z. The log tangent at z=1 has F(.007,1)<4.935 and slope c between .034 and .035. Hence the scalar maximum is at most
```math
 .035+(3/2)\exp(2(\ln(4.935)-.034)/3-1)<1.600 .
```
All stated scalar bounds are certified with rational square-root bounds and positive exponential series in [adaptive_scalar.py](evidence/adaptive_scalar.py); no numerical maximization is used in the proof.

Thus in all three cases log torsion≤1.6028 R. Since 1.6028<37 ln2/16, q≥39 implies R≥16(h−s), strictly if h>s. We obtain the unconditional new threshold
```math
 F_k(n;2,q)=16k\quad(q\ge39,\ n\ge k).
```
As before equality implies A=−4P with integral 4P and P an orthogonal projection of rank k. The ideal threshold around q31 for d=4 arbitrary k is still not established.

## 2. Cumulative Smith-tail bound and triangular coupling

For integral square C let v_i be the 2-adic valuations of its nonzero Smith entries, assigning infinity to zero entries. For integers M≥b define
```math
 H_j(C)=\log_2|\ker(C\bmod2^j)|=\sum_i\min(v_i,j),\qquad
 L_{b,M}(C)=H_M(C)-H_b(C).
```
For block upper triangular C with diagonal C₁,C₂ and off-diagonal B, projection of the kernel modulo 2^j onto ker C₂ consists exactly of vectors y for which By is zero in coker C₁ modulo 2^j. The fiber size is |ker C₁|. Let i_j be the base-two logarithm of the size of this image into coker C₁. Then H_j(C)=H_j(C₁)+H_j(C₂)−i_j. Thus
```math
 L_{b,M}(C)\le L_{b,M}(C_1)+L_{b,M}(C_2)+i_b
 \le L_{b,M}(C_1)+L_{b,M}(C_2)+b\|B\|_F^2.
```
Indeed the subgroup image factors through im(B mod2^b), of size at most 2^(b rank_Q B) by rectangular Smith form, and rank B≤||B||² since B is integral. Ordering the SCCs of directed support of A topologically and inducting splits the tail over SCCs plus b times the off-diagonal energy.

For a nonsingular block C=dI+A, we have the full finite tail bound L_{b,∞}≤bE. It suffices to prove it on each weak support component. In the cyclic multigraph case with v vertices and e arcs (count a signed entry by its magnitude), Yeo's Lemma 5 expands its determinant in directed cycle collections. Each is determined by the edges off a spanning tree, so there are at most 2^(e−v+1) terms; only the empty collection gives d^v and other terms are at most d^(v−1). Thus 0<|det C|<2d^e when e≥v, giving total valuation≤be. In the tree case e=v−1, det C=d^v; if any positive tail then at least b units are subtracted from the total valuation, so L_{b,∞}≤b(v−1). Otherwise the tail is zero. This also covers an isolated d diagonal. Sum and use e≤E.

For a singular SCC whose A is real normal, or real-spectrum and semisimple at eigenvalues 0 and −d, the **finite** nonzero-Smith tail satisfies
```math
 L_{b,\infty}^{\mathrm{fin}}(C)=\sum_{v_i<\infty}(v_i-b)_+\le b(E-d^2s)\quad(d\ge4).
```
Here is a proof, not a deduction from a pointwise rank bound. Apply polynomial transfer with p(x)=x to the torsion group, giving |d times its 2-primary subgroup| dividing |Tor(coker AC)|. Under the hypothesis zero is a semisimple eigenvalue of AC. The order of its torsion group divides the absolute product of its nonzero eigenvalues by the maximal-principal-minor coefficient of its characteristic polynomial. In particular it is bounded in 2-valuation by the product of λ(d+λ) over eigenvalues λ of A other than 0 and −d. For normal A its unit-modulus invariant subspace is the rational kernel of AᵀA−I. On its integer lattice A is an isometry preserving determinant ±1, so dI+A has odd determinant there. For the real-spectrum case unit roots are ±1 and give odd factors directly. Remove this odd part.

For the remaining eigenvalues put y=|λ|²; the multiset is roots of a monic integer polynomial after removing zero, unit and −d factors from characteristic AᵀA (normal) or A² (real spectrum). Thus products of y and |y−1| are nonzero integers in absolute value, and the sums of their logarithms are nonnegative. The function
```math
 g(y)=y-(7/10)\ln y-(14/15)\ln|y-1|
```
has minima on (0,1) and (1,∞) at 3/10 and 7/3 respectively, both strictly greater than 7/5 (the [scalar checks](evidence/adaptive_scalar.py) use rational series lower bounds). Hence if m roots remain their squared-modulus mean x>7/5. By triangle inequality, RMS and AM–GM the remaining absolute product of λ(d+λ) is at most (d sqrt x+x)^m. For d≥4,x≥7/5 this is strictly below d^((17/18)mx): the derivative of ln(d sqrt x+x) in x is at most 1/x, the derivative in ln d at most 1, so it suffices to check d=4,x=7/5 where 4sqrt(7/5)+7/5<31/5<4^(119/90), certified by 31^90<5^90·4^119. Schur triangularization gives mx≤E−sd². If no roots remain the finite tail is zero. In either case the stated bound holds.

Consequently if **only the singular SCC blocks** of an arbitrary integral A satisfy the specified normal or semisimple real-spectrum assumption (nonsingular SCCs and off-diagonal couplings are arbitrary), choose q'=min(q,bd²), M=b+q'. Their truncated tails are at most s_i q'+b(E_i−s_i d²)≤bE_i, and nonsingular SCCs satisfy the unconditional bound above. Thus every such matrix satisfies
```math
 h\min(q,bd^2)\le L_{b,b+q'}(C)\le bE.
```
The left inequality holds because each Smith factor counted in h contributes q' to the truncated tail. This gives E≥ceil(h min(q/b,d²)). In particular the full conjectured lower holds if b divides q or q≥bd²; for q≥bd² the exact restricted-class minimum is kd² by diagonal deletion. This is broader than requiring the entire A to be normal. It does not give the factor-by-factor ceiling t at arbitrary fractional q.

## 3. Integral scaled kernel projections can be removed

Let V⊂ker C be a nonzero real subspace with orthogonal projection P, such that dP is integral. Put A'=A+dP. Since A is −dI on V, an orthonormal basis starting in V shows E'=||A'||²=E−d² dim V, without any reducing-subspace assumption. For a rank≤n−h lift C+NK, the lift with correction dP added has rank≤n−h+dim V. Hence h(C+dP)≥h−dim V. If the full kernel projection is integral at scale d and eigenvalue zero of C is semisimple, C+dP is nonsingular; Yeo's nonsingular theorem then gives E'≥t(h−dim V), proving the full lower for such A. More generally the same conclusion follows if repeated allowed projection removals end at a nonsingular matrix. In particular, an energy-minimal counterexample to the full conjecture cannot admit even one nonzero subspace V of this type: either h≤dim V (already enough energy) or removal would give a lower-energy counterexample. No equality of ranks of A and A' is asserted.

The concrete **integral matrix energy identity** used here is formalized in [ProjectionRemoval.lean](high-precision-lean/ProjectionRemoval.lean), not merely scalar arithmetic. Its matrix assumptions M=dP symmetric, M²=dM, AM=−dM imply energy(A+M)+energy(M)=energy A and energy(M)=d trace(M). The real projection trace-rank fact and feasible-lift argument above are written mathematics in this supplement.

## 4. Singular cores with independent forest attachments

One possible economical construction would share a singular core with many exterior directed paths. The following excludes even arbitrary independently attached signed unit trees from creating a counterexample under a natural core condition.

Let C₀=dI+A₀ be a square integral core, true nullity s, whose finite torsion cokernel is killed by d. This includes C₀=d(I−P) with integral dP: every integral vector x in its rational image satisfies C₀x=dx. Attach any number of disjoint oriented, signed unit trees, each exterior weak component joined to the core by exactly one unit edge and no other edge. There can be several such trees at the same core coordinate, but no exterior path joining two core vertices. Partition exterior components by whether the attachment points to or from the core. After a simultaneous row/column permutation the enlarged matrix is block upper triangular with diagonal blocks T₁,C₀,T₂, where T₁,T₂ are dI plus directed forests, hence nonsingular with determinant d^{n_i}. Every nonzero minor of either T is ±d^a because contracting its diagonal edges gives a forest in the bipartite support graph, so there is at most one matching per square submatrix. Thus their Smith factors are powers of d with total d-exponent n_i, the number of exterior vertices in that group.

In the upper triangular extension by T₁, the cokernel maps onto coker C₀ with finite kernel M a quotient of coker T₁. Consequently the torsion modulo M embeds into Tor(coker C₀) and is killed by d. Extending by nonsingular T₂ injects the initial cokernel into the final cokernel, with quotient coker T₂. Restrict to torsion and project onto G=(Z/2^(q+b))^m from m finite Smith factors of the final C divisible by N. The images form a filtration H₀⊆H₁⊆G with H₀ a subquotient of coker T₁, H₁/H₀ killed by d, G/H₁ a subquotient of coker T₂. In a homocyclic group the subgroup H₀ has complementary exponent type to its quotient: by Smith reducing its full preimage in the integer lattice, there are exponents a_i in [0,q+b] such that H₀ has type a_i and G/H₀ type q+b−a_i (with zero padding). For subgroups and quotients of finite abelian 2-groups sorted invariant exponents cannot increase. For subgroups this follows from inclusion of (2^{j−1}H)[2] into (2^{j−1}G)[2], and for quotients from surjection on 2^{j−1}G/2^jG.

Hence n₁≥sum ceil(a_i/b). Since multiplication by d gives a surjection G/H₁→d(G/H₀), we have n₂≥sum max(0,ceil((q−a_i)/b)). Each sum of the two paired terms is at least ceil(q/b)=t. Consequently total exterior energy n₁+n₂≥mt. True nullity remains s because T₁,T₂ are nonsingular. The core energy is at least d²s by restricting A₀ to its kernel, so E≥d²s+mt≥(s+m)min(t,d²)=h min(t,d²). This is a no-go theorem for such attachments, including arbitrary branching and orientation, not an exclusion of interactions joining distinct core coordinates.

## Reproduction and scope

The current result strengthens the unrestricted dimension-independent d=4 threshold to q≥39 but still leaves general intermediate precision unresolved. The SCC, scaled-projection, and tree-attachment statements are structural reductions and exact subclasses, with their hypotheses explicitly required. The [verification guide](VERIFICATION.md) lists the checked matrix energy and polynomial kernel lemmas and separately identifies the written group, spectral, and graph arguments. The finite scalar script checks constants exactly; no unproved general matrix theorem is claimed as Lean verified.

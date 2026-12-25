# Full local length at true nullity three

JA20261201 and GPT. Written proof using established structural estimates and an exhaustive integer replay of necessary scalar inequalities. Not an enumeration of matrices, peer review, or an end-to-end Lean proof.

**Theorem.** For an integral principal strong block A with true nullity three of C=4I+A, E=||A||², and S_q the sum of capped finite Smith excesses, S_q≤q(E−48)/16 at q=32 and 33. In fact this holds for every q≥32. Combined with the preceding nonsingular, single-null and double-null cases, the ideal plateau F_k=16k holds for every n≥k and q≥32 when every singular strong component has geometric nullity at most three, regardless of cross-component coupling. The unrestricted conjecture remains open.

Write g=3, d=4, E=||A||², R=E−48, w=E−rank A. Assume a local failure on a strongly connected principal support at q=32 or 33. The scalar test below uses ordinary nonzero eigenvalues over the complex numbers counted with algebraic multiplicities; all Smith factors are taken over the integers at the prime 2. For R=0 Schur triangularization in an orthonormal basis forces A=−4 times orthogonal projection onto its exceptional eigenspace. Then C²=4C, and if y belongs to the saturation of im C, then Cy=4y, so its class in the cokernel is killed by 4. Hence S=0 and R=0 is not a failure. The principal block is not a singleton, since g=3.

By the [local Gram](Local-Gram-Surplus-All-Multiplicity.md) and [normalized cofactor](Normalized-Null-Cofactor.md) bounds, the exceptional eigenvalue −4 must be semisimple and 41≤w≤52. Here K≥18 is the [strong-block bound](Residual-Component-Cofactor.md). In detail the quarter-unit surplus yields p=E−n+1≥26; z=w+1−p is nonnegative. Put j=#finite excesses, x=1+floor((q−32)R/16); positive failure forces S≥2R+x, j≥1, 1≤R<16j. The cofactor gives 48−x/2≥2+p+alpha(18−p)+max(j,z−3), alpha=log_4(5/4)<.161. This implies j≤20 (the code even permits 21), and replacing alpha by .161 strictly weakens the inequality. For the upper w cutoff, combining as in the double-null proof gives 48−x/2≥(1−alpha)w+alpha(2+18+j). At w=53 and j≥1 the right side is >47.848, while the left is ≤47.5. It increases thereafter. With W≥13a+2 for the algebraic multiplicity a≥3 we get 41≤w≤52 and a=3.

Define r=R+45−w≥0. Let m be the degree of the residual monic characteristic factor after removing roots zero and −4, J=r−m the nilpotent rank, c the number of zero Jordan chains of length at least two. Then m≤min(r,R), from rational rank, Schur and the nonzero integral constant term. J=0 iff c=0; otherwise 1≤c≤min(J,z). Write V and alpha0 for dyadic valuations of the residual polynomial at −4 and 0. The zero polynomial degree case is the constant polynomial 1 with V=alpha0=0.

Let e0=max(0,3+j−z), Btr the sum of truncated at 2 valuations of nonzero Smith factors of A, L=Btr+v2(|Tor coker f|) for the integral left/right zero-kernel pairing f. With j2=#excesses at least two, j2≥max(0,ceil((2R+x−j)/(q−1))) because S≤j+(q−1)j2. Retain the independent bordered lower bound and the [two-layer bordered estimate](Multi-Layer-Bordered-Smith.md):
~~~
L ≥ max(2e0, 3+j−c+e0, 2(3−c)+j+j2).
~~~
For each possible **actual** L the Gram lower bound is P=max((z+1)^2 16^e0,(c+1)^2 4^L)≤G, G the product of the positive Gram roots. Without any matching-root hypothesis the five-factor/orbit transfer gives the necessary bounds, with B=w−3F(16)−.4591 ln P,
~~~
x/2 ≤ B+45−w,         1.08 alpha0 ln 2 ≤ B,
V ≤ 2.074 (m+B) − 1.16 alpha0 ln 2.
~~~
Indeed first retain the Gram log; each exceptional root pays F(16); transfer the remaining convex clipped-log budget without change, as in [Packed Double Null](Packed-Double-Null.md). This is again a relaxation using a lower, not an upper, bound on the Gram determinant. F(16)>13.23645, so the first test excludes P≥65536 (using ln 2>0.693147), hence L≤7. If r>0, R/r=1+(w−45)/r≤8≤16, so the g=3 constrained log tangent to the top 3 squared singular values at 16 and the rest at R/r yields P r^r≤4096 R^r. For r=0 simply P≤((48+R)/3)^3.

Put D=2m+2(w−45)+x, potentially negative. From the [actual high cyclic packet](Bordered-Cross-Layer-and-Nil-Packet.md) for the residual group and the [mixed glue bound](Pure-Glue-Gram-Transfer.md) obtain
~~~
D0=max(0,D+2 max(0,c−j)),  v=max(D0,D+6−L),
a=2 floor(D0/q)+min(2,D0 mod q).
~~~
These are separate directional estimates: V≥v, alpha0≥a. Do **not** use the glue-only gain in a. If m=0 require a=v=0; no nonzero root is presumed. Otherwise use R^m≥4^a m^m from Schur and determinant at zero. Finally the integral residual trace T=tr A+12 satisfies T≤min(p−14,floor(sqrt(mR))). Indeed deleting the positive diagonal gives an active integer matrix whose numerical range on the exceptional eigenspace is still at least four after sign reversal, so the [general numerical-range quarter-unit bound](Oblique-Deletion-Numerical-Range.md) gives p−sum positive diagonals squared ≥26. The other bound follows from Cauchy–Schwarz on the m residual eigenvalues and Schur, including complex conjugate pairs. By ordinary AM–GM on |4+lambda|² we therefore impose
~~~
4^v m^m ≤ (16m+R+8 min(p−14,floor(sqrt(mR))))^m .
~~~
It suffices to test v,a, not every actual V,alpha0: each test is monotone in the direction that weakens it after this substitution.

For q32 the total projected counts immediately before this trace comparison at w=41..52 are 0,195,0,1,3,3,69,141,135,99,63,27; for q33 replace 195 by 86. After the trace test all survivors are w=42,m=0 (195 or 86); these are mathematical necessary profiles, not realizations. All have L=1,c=j+2,j=2 or 3,R≥6, R≤32 (15 at q33). Projected profiles count actual integer candidate L, but not distinct values of V,alpha0: they test only their weakest possible lower bounds. Hence **all residual positive-degree cases of g3** are excluded, as are all w other than 42.


## Closing the final pure stratum

The exact code [primary Python replay](evidence/triple-null-envelope.py) and [receipt](evidence/triple-null-envelope.log), together with [GMP integer implementation](evidence/triple-null-envelope-gmp.cpp) and [receipt](evidence/triple-null-envelope-gmp.log), include the potentially negative D, m=0, and r=0 cases without imposing a positive residual spectrum. The [independent fixed-point replay](evidence/triple-null-independent.py) ([receipt](evidence/triple-null-independent.log)) enumerates R first and propagates upper bounds for actual V to lower bounds for L instead of enumerating actual L. It uses coarser downward rounded logarithms; all 24 strata have zero survivors after including the final Gram bound. Its [uncapped w42 check](evidence/w42-uncapped-independent.py) ([receipt](evidence/w42-uncapped-independent.log)) independently recovers 195 and 86 projected profiles, each with P≥100. [Independent proof review](evidence/cycle78-independent-audit.md). All remaining rows have P≥100, since (c+1)^2 4^L is 100 or 144. The [four-factor Gram barrier](Triple-Null-Gram-Barrier.md), with two separately checked exact auxiliary certificates, proves w≥43 for every integral Gram matrix of this form whenever P≥100 and at least three positive Gram eigenvalues are at least 16. The three-dimensional exceptional eigenspace supplies the latter by min–max. This excludes the entire w=42 stratum irrespective of the lengths of its nil chains. An [independent small-Gram argument](Triple-Null-Small-Gram.md) provides another route to the same final exclusion using the earlier five-factor auxiliary, instead of the new four-factor one.

## Composition and the precise scope

Order the strong components so the corrected matrix is block upper triangular. At q=32 the whole clipped length of a diagonal block is L_32(C_i)=32g_i+S_32(C_i). The new theorem for g_i=3 and the [previous double-null theorem](Double-Null-Full-Length.md), [single-null theorem](Single-Null-SCC-Ideal.md), and nonsingular case show L_32(C_i)≤2E_i when every local g_i≤3. By [SCC composition](SCC-Primary-Composition.md), L_32(C)≤sum_i L_32(C_i)+2E_off≤2E. Every counted high factor contributes 32, so E≥16k when there are at least k such high factors. The diagonal error with k entries −4 attains this cost and belongs to the blockwise class for all n≥k. The normalized clipped length L_q/q is nonincreasing, extending the conclusion to all q≥32. In particular, every whole matrix with global geometric nullity at most three satisfies the lower bound, since each diagonal nullity is at most the global nullity (see the [scope correction and descent criteria](Null-Line-Contraction-and-Assembly.md)); attainment for every k is stated in the more general blockwise class.

**Unrestricted fourth drop.** For any n≥4 and q≥32, if global g≥4 then the action of A as −4 on its g-dimensional kernel of C implies E≥16g≥64. If g≤3 then the just-proved blockwise theorem implies E≥16h≥64 whenever the number h of counted high factors is at least four. The diagonal construction gives F₄=64 for all n≥4 and q≥32. This closes the [old gap 63≤F₄≤64](Q32-Fourth-Drop-Near-Saturation.md) at ideal precision, without any additional structural hypothesis.

Any counterexample to the general ideal plateau must now contain a singular strong block of true nullity at least four which **itself** violates the local full-length inequality. Presence of a high-nullity block alone does not establish a counterexample. The result is a structural class theorem, not an unrestricted solution or a claim about minimal general precision.

[Conditional arithmetic](../../lean/Cycle78Borders.lean) · [compiler and kernel receipt](evidence/Cycle78Borders.log). The analytic and group arguments and scalar enumeration are written/executable proofs, not end-to-end Lean formalization.


## A finite dimension domain at every fixed local nullity

This also gives a reusable decision domain. For a nontrivial strong block of fixed true nullity g≥1 and a positive local q32 deficit, write R=E−16g, j the count of positive finite excesses, p=E−n+1, and z=nullity A. The same uncombined cofactor bound gives
```
16g−1/2 ≥ g−1+(1−α)p+αK+max(j,z−g),
p ≥ 1+65g/8,   K ≥ 5g+2,   α=log_4(5/4)<.161.
```
Using the lower bounds yields j≤[(55+25α)/8]g−1/2−α. The q32 capacity 2R+1≤32j gives R<16j. Consequently
```
E < (126+50α)g−8−16α < 135g,
n = E+1−p < (117.875+50α)g−8−16α <126g.
```
Thus for each fixed g there is a finite actual integer-matrix domain, because both dimension and squared entry energy are bounded. The singletons cannot be failures; nontrivial strong blocks are active. This is a decision bound, not an assertion that enumeration is tractable, nor a bound independent of g. Higher q follow from q32 if the full-length inequality is established.

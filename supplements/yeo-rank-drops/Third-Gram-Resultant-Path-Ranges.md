# Third integral Gram resultant: rank surplus and original Yeo path endpoints

JA20261201 and GPT · 25 December 2026 · Independent written proof and exact checks, not peer reviewed. No priority claim. Existing results cited: High-Precision-Extensions §2 (SCC surplus), Multiple-Omitted-Rows-Cofactor (cycle 67). The q33 problem is not solved.

## The global bound

Let A be any square integral matrix, d=2^b, b≥1, D=d², E=||A||_F², r=rank A, g=nullity of dI+A. For this auxiliary function only, set a=13/25, c=1/25, k=3/40 and

S(D)=D−1−a ln D−c ln(D−1)−k ln(2D−1).

Then E−r≥S(D)g. More precisely, if x_i runs over every positive Gram eigenvalue and f(1)=0, f(x)=x−1−a ln x−c ln|x−1|−k ln|2x−1| otherwise, then E−r≥Σf(x_i) and all summands are nonnegative. There is no Gram-invariance hypothesis.

Factor all 0 and 1 roots out of the characteristic polynomial of AᵀA, obtaining a monic integral polynomial P. The remaining positive roots are its roots, counted with multiplicity. |P(0)|, |P(1)| and |2^deg(P)P(1/2)| are nonzero integers (for the last assertion, 1/2 cannot be a root of a monic integer polynomial). The third is the new integral resource: it is exactly ∏|2x_i−1|. Thus ∑ f(x_i)≤∑(x_i−1)=E−r.

On the intervals (0,1/2),(1/2,1),(1,∞), f″(x)=a/x²+c/(x−1)²+4k/(2x−1)²>0. The unique minima are contained in [0.340,0.341],[0.695,0.696],[1.099,1.100], respectively, by the exact endpoint signs of f′(x)=1−a/x−c/(x−1)−2k/(2x−1). On each bracket [l,u] a lower bound is l−1−a ln u−c ln max(|l−1|,|u−1|)−k ln max(|2l−1|,|2u−1|). Rational bounds exceed 0.001532, 0.001185, 0.127867 respectively. x=1 is assigned f(1)=0 separately. This also shows f increases for x≥4. Exactly as in High-Precision-Extensions, min–max on the g-dimensional subspace on which A acts as −dI gives at least g squared singular values ≥D. This completes the bound.

Compared with G=D−1−b, we have S(D)−G=(1−1.27 ln2)b−(3/40)ln2−(1/25)ln(1−1/D)−(3/40)ln(1−1/(2D)). In particular the surplus improvement over G is unbounded linear in b, asymptotic slope about 0.11970. Even the old unrounded two-log bound was G+[1/(4ln2)−1/4] ln(D/(D−1)), which does not affect these examples.

## Consequences

In each weak mixed component the [signed cofactor construction](Multiple-Omitted-Rows-Cofactor.md) gave e≥(q/b+α)(h−g)+(1−α)w+α dg+α(g−1), α=ln(1+1/d)/ln d, w=e−rank A. Substitute w≥Sg; dropping only the nonnegative component α(g−1) gives e≥Lh for any integer L≤min(q/b,d²,(1−α)S+αd). Nonsingular and h=g components are covered respectively by Yeo and the actual kernel energy. Hence exact cost F_k=Lk for q=bL and n≥k(L+1). At d=16 b=4, the new mixed upper allowable L is between 246.279348 and 246.279349, old G version between 245.861558 and 245.861559: L=246, q=984 gives F_k=246k for n≥247k. At d=64 b=6 obtain 4074.658693 instead of 4073.994925: L=4074, q=24444 for n≥4075k. At d=128 b=7 obtain L=16350 instead of 16349 (q=114450, n≥16351k), and at d=256 b=8 obtain 65482 instead of 65481 (q=523856, n≥65483k). These are new endpoints of the stated sufficient criterion, not an external priority or optimal-range assertion. General q33 remains open.

For the q33 exclusion in cycle 67, simply substitute S≈13.192382816 for G=13, which improves the real upper ratio but does not alone change the integer threshold h≥8g. There is no point claiming it solves q33.

For a singular strongly connected diagonal block A', every row and column is nonzero, so r'≥2m'−e' from the components of its bipartite support as in High-Precision-Extensions §2. Thus e'−m'≥Sg'/2. Summing internal surpluses e'−m'+1 across SCCs (at least 1 for a singular block and at least 0 otherwise) and using g≤Σ g' gives p=e−m+1≥1+Sg/2 when the weak component is singular. In the [fractional cofactor bound](Fractional-Cofactor-Interpolation.md), replacing both G uses by S gives q/b≤(1+δ−α)S/2+αd, for the nonintegral dyadic residue δ=q/b−ceil(q/b)+1<1−α; together with t≤d² this proves unrestricted original E≥kt and equality in path-supporting dimension. Example d32 q3542, t709: q/b=708.4, prior G and dg criterion value 708.364801…, new S value 708.744997…; F_k=709k in n≥710k. Other verified new examples d64 q14269,18357,20404 (t=2379,3060,3401). Use as few examples as helpful.

## Rational verification

Use x=2^j y,1≤y≤2, z=(y−1)/(y+1), natural log y between 2Σ_{i=0}^{23} z^{2i+1}/(2i+1) and this plus 2z^49/[49(1−z²)], tracking interval direction for j<0. The [independent exact rational certificate](evidence/gram-fraction-exact.py), using rational logarithm enclosures and [its native receipt](evidence/gram-fraction-exact.log), checks the strict minima, monotonicity, all displayed integer endpoints, fractional d32 q3542, and a finite comparison of the refined cutoff at every residue for b=2,…,12 against the old unrounded Gram estimate. This finite comparison confirms gains in 56 residues, not an all-b enumeration theorem. All decimal bounds above are diagnostic/interval labels, not floating-point proofs.

The [spectrum-allocation companion](Gram-Entropy-Orbit-Allocation.md) uses this same new positive Gram resource for algebraic rather than only geometric multiplicities. All new general results remain written proofs; no Lean claim for the logarithmic inequality.

**Next improvement.** The [five-factor Gram result](Five-Factor-Gram-Resultant.md) strictly improves this surplus coefficient (unbounded logarithmic gain in d), and the [square-star support count](Square-Star-Surplus.md) now gives p≥1+d²g/2 instead of the prior S(D) coefficient. The stronger progress on q33 and on the original exact path ranges is documented there.

# Independent review: unrestricted H=3, R=47

The new relative-volume and split-volume pruning rules pass mathematical/code audit. This checks the new reductions and exact coverage, not a new derivation of inherited transfer predicates and not end-to-end Lean.

Let the real orthogonal true-kernel split of the integral A be A=[-4I,U;0,X]. Under semisimplicity of -4 write s=dim ker C, r=rank X>0, r2=rank X², c=r-r2, J the nil-primary rank, m=r-J, u=||U||²F=Rη. The radical dimension of the zero-kernel ordinary pairing is rank A-rank A²=c, since the -4 diagonal block is invertible. Let G be the product of positive squared singular values of A. Its image is K⊕im X, and the determinant of AAᵀ restricted to this image is G. Fischer on the diagonal blocks 16I+UUᵀ and XXᵀ|im X yields
```
G ≤ 16^s exp(u/16) det₊(XᵀX).
```
Indeed det(I+UUᵀ/16)≤exp(tr(UUᵀ)/16), with all eigenvalues nonnegative. Likewise XᵀX|ker(X)^⊥ is positive definite; split its input space into the nonzero part of the generalized zero space, M=(generalized zero space)∩ker(X)^⊥ (dimension J), and its orthogonal complement (dimension m). For v=||X|M||²/R, the exact diagonal compression traces are Rv and R-u-Rv. Both use the same nil energy variable as in the inherited LP. Fischer followed by separate AM–GM proves
```
G/16^s ≤ exp(u/16) (Rv/J)^J ((R-u-Rv)/m)^m
```
for J,m>0; if either is zero use unsplit cap. The base unsplit cap exp(u/16)((R-u)/r)^r follows directly; its log derivative 1/16-r/(R-u)<0 on u∈[0,R), since r>.7R.

The two reused exact mixed-glue inequalities require L=B₂(A)+v₂(D) with G≥4^L (radical height ≥1, no coordinate-axis assumption), and L≥2(s−c)+6 because exactly three or more finite high factors contribute to both mod-4 layers. The mixed determinant excess gives 96≤S+O≤2J+V−2s+L. Thus centered ν=L−2s must satisfy
```
ν≥max(2(3−c),96−2J−V), G/16^s≥4^ν.
```
A negative centered ν is permitted; nothing here substitutes ν≥0. α≥min(2,V) is the elementary congruence p(0)≡p(−4) mod4, and the earlier genuine packet bounds retain D1,D2. The residual p(−4) is nonzero and each root satisfies |4+λ|≤4+sqrt(47)<16, so V<4m for m>0; using ≤4m is exhaustive. When m=0, V=α=T=0. Lower test V=firstV is legitimate in stages 1,2 since all applied norm/valuation restrictions become no looser as V grows (including α bound). Stage 3 enumerates every V through 4m.

Code: the base r/R>0.7,r2/R>0.45,η<0.3 precheck is inherited; r≤69 follows from the established decreasing φ evaluated rigorously at 70/47, not a finite-dimension assumption. Lrel uses ηlo and directed logs/divisions, flooring the upper bound on integral ν. The fixed-point roots are genuine integer lower bounds of 4^(α/m), 4^(V/m). Stage 3 LP computes an interval enclosing true v, then unconstrained concave log product maximum at v=J(1−ηlo)/r; the code widens Lo/Hi by directed floor/ceil and clamps to the proper side of this maximizer or contains it by the two directed grid endpoints. Both individual log arguments are rounded upward. ηhi in the exp term is a valid upper choice independent of ηlo used for the remaining mass. This does not charge the coupling or nil energy twice. The two singleton m,J edge cases fall back to the unsplit cap. All new pruning rules are impossibility tests only.

The source freshly constructs all integer rank/trace roots with η=[0,.3], clamps only necessary rank/trace relations, splits into closed dyadic intervals, carries forward all pending boxes, and aborts if the third stage has any pending leaf. Independent Python coverage audit checks the 93,144-rank/trace count from an exact closed summation, exact normalized rank/trace recovery in every recorded pending box, η-domain clipping, no overlapping interiors among pending boxes, parent containment, and the three conservation identities. Recorded former three drivers: 114,974 nodes/10,915 splits/4,273 pending; then 4,835 nodes/281 splits/287 pending; then all 287 closed, no splits/pending. The merged release source uses identical branches and stages. A separate agent independently checked the split product with rational powers; this review does not rely on that numerical method.

## Independent Shifted-Root-Dimension review

The arithmetic angular improvement also passes. The quotient determinant valuation is at least 34H by the existing saturated semisimple injection. Omitting irreducible factors having valuation ≤2 degree leaves shifted log excess ≥(34H−2M)ln2. Every retained factor has constant divisible by 4; monic polynomials with unit constant have no such common factor, and the only non-unit-constant quadratic test has value 26 at -4 with valuation 1. Thus all resultants are positive in absolute value, integral, and their logs nonnegative. The test z contributes at least ln4 if any factors remain. Schur bounds the retained squared energy by R. Rearrangement proves n−h>(16−8β/ln2)H. If retained set empty the stronger 34H≤2M holds. Numeric bound >14.635 follows exactly from ln2>.6931; the strengthened H=3 and H=4 integer bounds also pass exact arithmetic. Outside radius4, Cauchy root bound≤3, weighted degree sum .254084<.26, log(1+r/4)≤r/4 and log(r+3)≤r/2 prove the strict tail bound.

In the accelerated rectangle verifier, interval Horner preserves enclosures; the log normalization/lower logarithm for negative exponents/tangent at the floor of the log mantissa mesh give upper logarithms. Gradient fallback uses lower modulus²>0 and upper/lower directed complex-quotient division, correctly signed Re F'/F and -Im F'/F. Both midpoint value and sup absolute gradient are enclosed; at all accepted levels grid midpoints are exact. The factor 2 in gradient comparison converts squared-modulus logarithms to modulus logarithms. Also the separate direct Horner verifier needs no gradient. Their logs have 6,853 nodes and 1,390,589 nodes respectively, exact 4-ary tree identity, and exact Kraft sum 1 for each layer histogram (no skipped boxes). Independent script checked all constants and counts.

Artifacts: h3-r47-independent-coverage.py and h3-r47-independent-coverage.log. No new Lean declaration or matrix construction asserted.

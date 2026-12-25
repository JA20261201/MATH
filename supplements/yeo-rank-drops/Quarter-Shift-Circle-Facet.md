# A trace-aware spectral bound on the whole complex plane

JA20261201 and GPT. Written argument with exact arc certificates; not an end-to-end Lean proof.

Let an integer matrix A in the quarter-shift model have a semisimple eigenvalue −4 of multiplicity s (s=0 is allowed). In its orthogonal exceptional splitting write U for the upper-right block, W=‖U‖²_F, w=‖A‖²_F−rank A, and P for the product of the positive eigenvalues of AᵀA (empty product 1). Set

    f(x)=x−1−.562 ln x−.06902 ln|x−1|−.03172 ln|2x−1|,   f(1)=0,
    B=w−s f(16)−.562 ln P−.758W.

Let p be a nonconstant monic integral factor of the nonexceptional, nonzero characteristic polynomial, with degree m and root trace T (sum with multiplicity). Then, for every ambient dimension,

    v₂(|p(−4)|) < 2.0445 m + .18 T + .286 B.

If p is coprime to Φ₁, Φ₄, Φ₆, Φ₁₀, the same bound holds for log₂|p(−4)| itself. Here these are cyclotomic polynomials, not possible factors excluded by a numerical search. This is a complementary bound, not always sharper than [the angular facets](Mixed-Angular-Facets.md). There is no hypothesis on the degree, constant term, Mahler measure, or maximum/minimum modulus of the roots. Constants are terminating rationals.

**A transferable charge.** For 0≤u≤ln16 let h(u) be the maximum of 0, .730u, and the tangents to u↦f(exp u) at ln t for t=1.55+j/8, 0≤j≤17. For u≥ln16 extend by h(ln16)+.20(exp u−16). All tangent slopes are between 0 and 3 and have negative intercept. On x>1, f(exp u) is convex; the certified [.562 Gram row](Mixed-Angular-Facets.md) also supplies f(x)≥.730 ln⁺x globally. Hence h is convex increasing with h(0)=0 and f(x)≥h(ln⁺x). At its outer join the right derivative is 3.2. Since f′ is increasing beyond 16 and f′(16)−.20>.758, f(x)−h(ln x) ≥ f(16)−h(ln16)+.758(x−16) there. Positive Gram roots at the singular auxiliary value 1/2 cannot occur for an integral matrix.

The usual resultant bound gives w≥.562 ln P+Σf(μ) on positive Gram roots. The largest s are ≥16 by min–max on the eigenspace; their total excess above 16 is at least W by Ky Fan on AAᵀ. Transfer h by weak log-majorization of eigenvalue moduli by singular values, subtracting the s exceptional charges h(ln16). Thus Σ_z h(ln⁺|z|²)≤B for the roots of any such p. Dropping residual factors only decreases this sum. This uses a single budget, not two independent copies of W.

**One-variable bound.** For λ₁=.100, λ₄=.023, λ₆=.069, λ₁₀=.014, the following holds for every complex z, with a zero of a positive log term interpreted as minus infinity:

    log₂|4+z| + Σ λⱼ ln|Φⱼ(z)| − .18 Re z − .286 h(ln⁺|z|²) < 2.0445.

On the unit disk the charge is zero, so the maximum principle reduces the assertion to its boundary. For a closed annulus pick any one affine minorant of the charge in ln|z|². With this minorant the left side becomes a subharmonic majorant: log|polynomial| is subharmonic including at zeros, and Re z and ln|z| are harmonic there. It suffices to bound that majorant on the two boundary circles. Below radius 4 take a tangent or linear branch of h; above radius 4 take a tangent to the outer exponential continuation. No covering assumption about polynomial roots is made. For r=|z|≥40, log₂(4+r)≤r, ln(r+1)≤r, and |Φⱼ(z)|≤(1+r)^φ(j). The left side is ≤1.520r−.286·.20(r²−16)<0 (also decreasing there), so no outer truncation error occurs.

[Primary exact check](evidence/quarter-circle-gram.py) ([receipt](evidence/quarter-circle-gram.log)) uses 23 annuli and rationally enclosed half-angle arcs with interval Horner evaluation. The optional floating choice of partition points or minorants affects speed only: the final verification covers an exact partition and validates every arc. [Independent check](evidence/quarter-circle-gram-independent.py) ([receipt](evidence/quarter-circle-gram-independent.log)) uses different rational ring boundaries, evaluates polynomials at exact rational midpoints, and bounds variation using explicit derivative bounds on the arc. Its logarithms use rational atanh brackets and scale reduction, without Decimal or a shared interval implementation.

**Integrality and exceptions.** If p and each of the four auxiliaries are coprime, every corresponding resultant has absolute value ≥1. Summing the pointwise inequality and using the single Gram bound proves the archimedean result. Otherwise strip these four factors with their multiplicities. Their values at −4 are −5,17,21,341 respectively, all odd. Their traces are 1,0,1,1; each contributes a strictly positive 2.0445 deg+.18 trace. Therefore replacing the stripped degree and trace by the original ones weakens the bound for the valuation safely. If stripping leaves a constant, the valuation is zero and the right side is positive since B≥0. The same replacement is not asserted for the absolute evaluation.

For a concrete comparison, the earlier local mixed frontier w=70,s=5,P≥49,W≥0 gives B<2.085. When (m,T)=(10,5) the right side is <22, and for (11,5) it is <24. Both violate the necessary lower bound 2m+2 even though the earlier six scalar facets alone retained the profiles. This argument does not assume irreducibility, any exact evaluation at −4, or a seven-column packet. The case (11,6) does not follow from this comparison. This does not independently prove the ninth or tenth drop.

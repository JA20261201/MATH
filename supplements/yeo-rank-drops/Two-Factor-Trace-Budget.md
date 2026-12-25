# A two-resultant mixed Gram certificate

Let A be integral, with semisimple eigenvalue −4 of multiplicity s. Write A in its orthogonal kernel splitting [−4I,U;0,X]; let P be the product of positive squared singular values, w its squared Frobenius norm minus rank, and α the 2-adic valuation of the constant coefficient of the residual nonzero characteristic factor (remove t and t+4). Then, with c=.64 and a=.68,

    w ≥ s f(16) + a ln P + 2c ln(2) α + .91 ||U||_F²,
    f(16)>12.95215.

Here f(x)=x−1−.68 ln x−.06 ln|x−1| for x>0, x≠1, and f(1)=0. For the integral monic Gram characteristic polynomial strip the zero and unit factors. The product of |μ−1| on the remaining roots is an absolute nonzero integer; the product of positive roots is P. Thus w≥a ln P + Σ f(μ), including positive unit roots with zero cost.

On (0,1) the convex function f has its unique minimum at a root in [.59269,.59270], where f>.0022. On (1,∞) instead f−c ln x is strictly convex and its unique minimum is at 3/2, with value >.0063. The derivative on the appropriate interval is 1−(a+c')/x−.06/(x−1), c'=0 or c. These checks give f(x)≥c ln⁺x. On x≥16 the derivative of f−c ln x is increasing and at 16 exceeds .91. Min-max on the true eigenspace gives at least s Gram roots ≥16. Their total excess above 16 is at least ||U||² by Ky Fan for AAᵀ. Retain the tangent surplus just on these s roots. Squared singular-value clipped logs weakly majorize the squared eigenvalue clipped logs, so the residual contribution is at least 2c ln M≥2c ln(2)α by the constant coefficient, M its Mahler measure. This proves the assertion without adding two separate resource inequalities.

For s=5, r₁=48, r₂=44, E=127, w=74. The two-layer pairing gives L≥16−2(r₁−r₂)=8 and P≥4^L. If α≥2, already with the cross charge discarded the right side exceeds 74.076. A complete domain certificate checks this alongside the preceding transfer facets, so neither a residual positive-α assumption nor an unverified real-interval search is needed. The proof is written mathematics with an exact rational scalar check, not end-to-end Lean.

[Exact scalar check](evidence/two-factor-gram.py) · [receipt](evidence/two-factor-gram.log) · [independent full s5 interval certificate](evidence/eighth-s5-independent.js) ([receipt](evidence/eighth-s5-independent.log)).

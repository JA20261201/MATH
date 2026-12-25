# Five-linear-factor Gram cost with a directional energy charge

Let the notation be that of [the cross-energy argument](Cross-Energy-Gram-Charge.md), including an arbitrary semisimple exceptional multiplicity s≥1 and the energy ||U||² of its off-diagonal block. Write P for the product of the positive Gram roots, w=E−rank A, and M for the Mahler measure of the nonzero residual characteristic polynomial. Excluding odd-constant irreducible factors is also valid since their individual Mahler measures are at least one. Put

    f(x)=x−1−.579930 ln x−.031700 ln|x−1|−.030985 ln|2x−1|
                        −.013106 ln|3x−2|−.001236 ln|5x−3|,    f(1)=0.

The previously certified [five-linear-factor Gram barrier](Four-Kernel-Gram-Barriers.md) gives w≥.579930 ln P+Σ f(μ) on positive Gram roots μ and f≥0. The existing proof strips unit factors; treating f(1)=0 does not subtract a fractional logarithmic residue there. The exact scalar comparisons below give f(16)>13.144298219, f(x)≥.60 ln⁺x on every allowed x≥0 (assign zero cost to zero roots), and f'(16)−.60/16>.92. For x>1, f−.60ln x is strictly convex since minus the log of each positive linear factor is convex. Rational bisection on its derivative isolates its only minimum; its value exceeds .001444. For x≤1 the original nonnegative auxiliary suffices.

The squared singular-value logs, clipped to their positive parts, weakly majorize their eigenvalue counterparts. The exceptional group has s Gram roots μ≥16 by min–max. On these roots the residual f−.60ln x pays at least f(16)−.60ln16+.92(x−16) by convexity. The Ky Fan excess Σ_top(μ−16) is at least ||U||². Sum and apply log majorization to the .60ln⁺ part. The desired necessary condition is

    w ≥ s f(16) + .579930 ln P + 1.20 ln M + .92 ||U||².

In particular ln M≥α ln2 if α is the 2-adic valuation of the residual constant. This is a separate budget from the earlier .4591-ln-P auxiliary; do not add its cost to that one. Testing both is legitimate.

For the ordinary angular-cost variant, the same f bounds h(u)=max(.54u,exp(u)−1−.76u) for u=ln⁺x. On [1,3/2], (x−1)/ln x≤.5/ln(3/2)<.60+.76. At x≥3/2 we have |x−1|≤x, 2x−1≤x², 3x−2≤x^(5/2), and 5x−3≤x⁴. The last two follow by exact comparison at 3/2, then monotonicity of x^(5/2)/(3x−2) and x⁴/(5x−3). Thus the total log coefficient is at most .711309<.76. In particular all the preceding h-based orbit and convex clipping arguments can use this new budget with their own certified slopes.

In fact the residual budget pays **h(u)+.06u** throughout. For x≤3/2, h(u)=.54u because .5/ln(3/2)<1.30. For 3/2≤x≤2 drop the nonpositive ln|x−1| term from the upper bound on the sum of logarithms, reducing its coefficient to .679609. For x≥2, use the sharper bounds 2x−1≤x^(8/5), 3x−2≤x², 5x−3≤x³; all hold at 2, and the left-to-right power ratios x^t/(ax+b) are increasing thereafter. The sum of the weighted logs is bounded above by .691126u, less than .70u. Together with the .60u bound this proves the claim across both branches of h.

Write B=w−s f(16)−.579930 ln P. Use the maximum of h+.06u and the tangent to f(exp u) at ln16 to transfer the exceptional payments; f(exp u) is convex for u>0, and its tangent has negative value at u=0, by the same positive real pole argument as [the norm-orbit transfer](Norm-Orbit-Transfer.md). Thus Σ_res(h(u)+.06u)≤B. The unchanged angular estimate from that source gives the independent necessary inequality **V ≤ 2.074m+2B−1.40 ln(2) α**: the extra 2×.06Σu equals .24 ln M on the retained even factors and ln M≥α ln2. The original angular estimate contributes a further 1.16 ln M. No angular charge is used in the new s5 direct facet.

[Exact scalar certificate](evidence/cross-linear-gram.py) · [receipt](evidence/cross-linear-gram.log). This is a written proof with exact rational scalar checks, not an end-to-end Lean formalization.

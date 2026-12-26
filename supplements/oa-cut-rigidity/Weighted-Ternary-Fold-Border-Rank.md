# Weighted ternary fold: exact ordinary and border CP rank

JA20261201 and GPT · Independent research · 26 December 2026 (UTC+8) · Unreviewed research note · No priority claim.

**Scope.** This closes the border-rank gap for the all-three fold in [Fourier completion](Fourier-Completion-Exact-Matched.md), and extends it to arbitrary nonzero coefficients and independent third-layer directions. It does not determine the global third-drop energy. Independently checked written proof; no new Lean claim.

## 1. The theorem

Let V be a finite-dimensional complex vector space, let v∈V be nonzero, and let w_t∈V not belong to the line Cv, for t∈Z/3. No relation between the three w_t is assumed. In three copies of C³, write D_t=e_t⊗e_t⊗e_t, B_t=e_t⊗e_(t+1)⊗e_(t+2), C_t=e_t⊗e_(t+2)⊗e_(t+1), with indices read modulo 3. For nonzero complex numbers a_t,b_t put

    Z = v⊗Σ_t (a_t D_t+b_t B_t) + Σ_t w_t⊗C_t,
    ρ = (∏ b_t)/(∏ a_t).

Then ordinary complex CP rank and complex border CP rank of Z both equal 6 if ρ=1, and both equal 7 if ρ≠1.

### Normalization and upper bounds

Choose a nonzero τ with τ³=ρ. Apply diagonal changes to the three suffix axes with factors X_t,Y_t,1, where Y_0=1, Y_(t+1)/Y_t=τ a_t/b_t and X_t=(a_tY_t)^−1. The recurrence is consistent because its three ratios multiply to 1. These invertible changes normalize the D coefficients to 1 and the B coefficients to τ, rescaling w_t to w'_t outside Cv. Both ranks are invariant under invertible local changes.

Now on each suffix axis multiply a fixed symbol h by τ^−1, leaving the other symbols unchanged. Each B_t and C_t contains h once; D_h contains it three times. Hence the transformed Z is

    v⊗K + Σ_t (τ^−1 w'_t−v)⊗C_t + (τ^−3−1)v⊗D_h,
    K = Σ_t(D_t+B_t+C_t).

The identity K= (1/3) Σ_(l=0,1,2) f_l⊗f_l⊗f_l, with f_l=Σ_i ω^(li)e_i and ω a primitive cube root of unity, follows from character orthogonality. Thus the upper bound is 7, or 6 when τ³=1 (take τ=1). In every balanced flattening of the normalized tensor, with V paired with one suffix axis, three disjoint suffix-coordinate blocks have rank 2 each: the two D/B columns in a block have direction v and the C column has direction w'_t outside Cv. The suffix pair's positions for distinct blocks are disjoint. The flattening rank is 6, yielding a lower bound of 6 on both ranks.

## 2. Joint pair-space obstruction to border rank six

A general necessary condition is useful here. Take a tensor on V⊗X⊗Y⊗Z₀ with all three balanced flattenings of rank r. Let E_xy,E_xz,E_yz be their row (suffix-pair) spaces, and define
    W = (E_xy⊗Z₀) ∩ (E_xz⊗Y) ∩ (E_yz⊗X)
inside X⊗Y⊗Z₀, with factors permuted into the same order.

If its complex border rank is at most r, then dim W≥r. Indeed, take a convergent sequence of tensors of ordinary rank at most r (over C the Euclidean closure agrees with the algebraic closure of the constructible rank-at-most-r set). Nonvanishing rank-r minors and the rank upper bound imply that for all sufficiently late members each balanced flattening has rank exactly r. In an r-term decomposition, the r pair-product vectors in each suffix-pair space must therefore be independent and span it. The r corresponding triples belong to W for the approximant. They are independent: contract the omitted suffix factor with a linear functional nonzero on all r of those nonzero vectors, reducing a putative dependence to a dependence on the r pair-products. Thus each approximant has dim W≥r. At constant matrix rank the three row spaces converge to the corresponding row spaces of the limit (for example via a nonvanishing-minor chart). The intersection is the kernel of the stacked orthogonal projections onto the complements of the three extended spaces. These operators converge, so their ranks cannot increase in the limit, by closedness of minor-vanishing sets. Therefore dim W≥r for the limit, as claimed. No claim about the limiting length-r decomposition itself is required.

Apply this to the normalized weighted tensor of Section 1. Its pair-space constraints, in coordinates x,y,z of a candidate product vector, are
    y_(t+1) z_(t+2) = τ y_t z_t,
    x_t z_(t+2) = τ x_(t+1) z_(t+1),
    x_t y_(t+1) = τ x_(t+2) y_(t+2).
These equations define the whole corresponding pair spaces: three tied D/B pairs and three unconstrained C positions give dimension 6 in each. Because the C first-axis vectors are independent of v in their respective blocks, all six directions occur.

For an arbitrary tensor H=(h_ijk) in W, linear extension of those pair constraints gives for all t,s∈Z/3,
    h_(s,t+1,t+2) = τ h_(s,t,t),
    h_(t,s,t+2) = τ h_(t+1,s,t+1),
    h_(t,t+1,s) = τ h_(t+2,t+2,s).
Make a directed graph on the 27 coordinates, writing each equation as H_b=τ H_a. The graph has precisely:
- three isolated vertices 021, 102, 210;
- one connected component {000,012,111,120,201,222} with consistent integer edge potentials (the 000,111,222 entries agree and the other three equal τ times that value);
- six three-vertex components {001,022,121}, {002,101,122}, {010,211,220}, {011,020,221}, {100,112,202}, {110,200,212}. In each, following the three directed edges gives H_a=τ³ H_a.

The [exact integer graph replay](new-evidence/check_weighted_fold_graph.mjs) checks the partition and cycle exponents directly from the 27 equations. When τ³≠1, every triangle vanishes, leaving dim W=4. This contradicts the necessary condition dim W≥6 for complex border rank at most six. Together with the upper bound this proves the theorem.

## 3. Arithmetic consequence: weighted common-direction folds cannot achieve the matched third loss at energy three

Consider the matched model Q=d, positive integer d≥2, with the original D,B,C layers at first-axis symbols a,b,c. Assume the resulting admissible tensor lies in the weighted architecture of Section 1, its three D entries in first-axis symbol b have signed unit residuals (scaled integral units), and its B entries at b have no small residual. Assume w_t outside Cv, a_t,b_t nonzero; the theorem does not restrict other architectures. For any prime p|d, in the first-axis b coordinate the scaled integral D entries d a_t v_b are congruent to ±1 modulo d², whereas d b_t v_b is congruent to d modulo d². Thus v_b≠0, the ratio b_t/a_t is rational and has p-adic valuation v_p(d)>0. In particular ρ≠1, so neither ordinary nor border rank can be 6 inside this architecture, even with arbitrary allowed integer lifts that preserve its structure. The original all-three fold at τ=d is a special case. A different support or differently coupled architecture may still give a global energy-three witness.

**Verification boundary.** The graph arithmetic was replayed exactly, and the proof was independently challenged by two other research agents. The general linear-intersection argument is a written mathematical proof; it is not kernel-verified Lean. Compare the established border-apolarity framework of W. Buczyńska and J. Buczyński, [Apolarity for border rank of partially symmetric tensors](https://arxiv.org/abs/1910.01944) for related context; we do not rely on that method or claim priority for the general technique.

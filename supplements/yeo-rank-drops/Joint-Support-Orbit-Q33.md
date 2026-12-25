# Joint support–orbit energy: the unrestricted 3.965 ratio at q33

JA20261201 and GPT · 25 December 2026 · Independent written proof with exact resource comparisons; not peer reviewed. No external priority claim or end-to-end Lean proof.

Let A be any integral square matrix, C=4I+A, E its squared Frobenius norm, h the count of Smith entries of C divisible by 2^35 (including zero), g=dim ker C true geometric nullity, and a the algebraic multiplicity of −4 in A. Then

**h≥3.965g and h>0 imply E>16h, with no additional hypothesis on A.**

This improves the [previous unconditional 4.914 ratio](Entropy-Norm-Q33-Comparison.md) by charging support and orbit energy in a single inequality rather than averaging two separately optimized spectral bounds. In particular the result applies to nonnormal matrices, arbitrary dimensions and primary degrees, and defective eigenvalues. Unrestricted q33 and ideal q32 remain open.

## 1. A joint scalar and support budget

In this section let T=1169/100=11.69, D₀=19, γ₀=ln19/18. Write F₀ for the nonnegative [five-factor Gram function](Five-Factor-Gram-Resultant.md), with F₀(1)=0 after stripping unit roots, and S(16)=F₀(16). Its positive-squared-singular-value logarithmic factors have weights .4591,.0247,.0874,.0113,.0113 at x, |x−1|, |2x−1|, |3x−1|, |5x²−5x+1|. Their total weight by degree is W=.6051. All their roots lie in [0,1].

Take an active rectangular integral matrix B of energy e, rank r, v rows plus columns, positive singular squares x_j, and Gram pseudodeterminant M=∏ x_j≥1. By the five-factor resultant argument, retaining the determinant term and discarding only the nonnegative auxiliary logarithmic sums gives

    (T+2)(e−r) ≥ (T+2) Σ F₀(x_j)+a₀ ln M, a₀=(T+2)·.4591.

The [projection entropy inequality](Projection-Entropy.md) applies with independent real cutoff D₀=19: for Q=Σ(x_j−19)_+,

    ln M ≥ γ₀(v−2r−2Q).

Since a₀γ₀>1 by exact comparison and ln M≥0, either sign of v−2r−2Q implies a₀ ln M≥v−2r−2Q. Subtract and rearrange, with w=e−r:

    T w+2e−v ≥ Σ H(x_j),     H(x)=(T+2)F₀(x)−2(x−19)_+.       (1)

In particular no determinant, support or rank term has been charged twice. One can keep an exact nonnegative structural remainder on every active rectangle: let P be the monic Gram characteristic polynomial stripped of all zero and unit roots, and for the four auxiliary factors f let w_f be their respective weights. Then the identity behind (1) is

    T w+2e−v = Σ H(x_j) + Z,
    Z=a₀ ln M−(v−2r−2Q)+(T+2)Σ_f w_f ln|Res(P,f)| ≥0.

The first part is paid by the projection entropy inequality, the auxiliary resultants are distinct from ln M. If m₁₆ is the exact multiplicity of squared singular value 16, strip that integral root also from P for the auxiliary products; the remaining resultants are nonzero integers. Thus Z≥(T+2)m₁₆[15−S(16)−.4591 ln16]. The multiplicity here is that of a **Gram** eigenvalue, not necessarily that of −4 in A. No extra log M payment is added; this is an independent structural remainder from the same equality.

## 2. Preserve the high root and all residual orbit lower functions

For u=ln⁺x≥0 set φ(u)=max(.54u, exp(u)−1−.76u); let L(u) be the tangent of (T+2)F₀(exp u) at ln16, and Ψ(u)=max(Tφ(u), L(u)). We claim H(x)≥Ψ(ln⁺x) for positive x, Ψ(0)=0, and Ψ(ln16)>15.5T.

Before the cutoff x=19 this follows from the [verified five-factor minorants](Norm-Orbit-Transfer.md), nonnegativity, and convex log-coordinate tangent. At x=1 the special convention F₀(1)=0 is sufficient (the tangent is strictly negative at u=0). Beyond 19 the log-coordinate derivative of H is bounded below by

    T x − (T+2)W x/(x−1).

This increases for x≥19. At x=19 it exceeds (T+2)(16−W), an upper bound for the tangent slope at 16; hence H remains above L. The radial lower bound follows from

    Σ weight·ln|factor(x)| ≤ W ln x+C₀,
    C₀=.0874ln2+.0113ln3+.0113ln5,

by |x−1|≤x, |2x−1|≤2x, |3x−1|≤3x and |5x²−5x+1|≤5x². Thus for x≥19,

    H(x)−T(x−1−.76ln x)
       ≥ 36+[.76T−(T+2)W]ln x−(T+2)C₀ >0.

The log branch .54 ln x is dominated by this radial branch for x≥19, as x−1≥1.30 ln x. Finally (T+2)S(16)>15.5T. All inequalities just stated are checked by the attached [rational arithmetic certificate](evidence/joint-support-orbit-exact.py). Ψ is convex nondecreasing in clipped log-coordinate and zero at zero, so the standard singular/eigenvalue log-majorization applies.

## 3. Exact support-to-orbit combination

Consider an original weakly connected block of A whose C is singular; hence at least one diagonal strongly connected block is active and carries eigenvalue −4. Apply (1) to its active diagonal strong blocks. In the square active blocks v=2m_i; inactive singleton zero blocks have w_i=0 but e_i−m_i=−1. The cross-block energy is at least the number of strong blocks minus one, so pays all inactive deficits. Cross-block rank is at most that energy, so w≥Σ w_i; the eigenvalues also concatenate by triangularity. Apply the clipped log-majorization to Ψ within each block and then add T rank A to the joint bound. Rank A is J plus the count of all nonzero eigenvalues with algebraic multiplicity, where J is rank on generalized zero-primary. Each exceptional −4 contributes at least T+15.5T=16.5T. Other even-constant residual factors contribute T[1+φ(ln⁺|λ|²)], and odd factors may be dropped.

For the residual even orbits write B_spec for the sum of G₀=1+φ over their roots (with multiplicity). The [angular norm transfer](Norm-Orbit-Transfer.md) only uses these log and radial lower branches in its angular inequality; it does not need the exceptional tangent for these residual roots. Its group cancellation at q33 gives J+B_spec≥16.5(h−a) for h>a. If h≤a the exceptional term alone suffices. With m the weak block's size, p=e−m+1, we obtain the new joint estimate

    T e+2(p−1) ≥ 16.5T h.                                  (2)

This is a joint estimate directly on the original integral matrix. The earlier weaker approach combined two different spectral envelopes; there is no multiplication of such envelopes or of associated Gram determinants in (2).

More precisely, replacing the group comparison by the [generator-localized torsion bound](Generator-Localized-Torsion.md) retains the extra nonnegative tail quantity

    U=(J−J_eff)+B_tail+ε B_H

for h>a, with all G budgets here computed using G₀ instead of an exceptional tangent. Whenever applicable, (2) then has a further +T U. Sum also the nonnegative Z from (1) over active strong blocks; this is a further additive term in (2) because it was retained on the energy side, not in the group bounds. This is a structural improvement but no new hypothesis is imposed in (2).

## 4. Insert the first normalized cofactor inequality

For a mixed weak singular block h>g>0 let α=ln(5/4)/ln4. The [first cofactor estimate](Normalized-Null-Cofactor.md), with its one common spanning tree and normalized left/right Plücker value K, reads

    e ≥ 17.5(h−g)+g−1+(1−α)p+αK.

The [forest transport and low-block repayment](Forest-Low-Block-Repayment.md) proves K≥(5+11/67)g+1, even with a stronger additive correction for large g. Inserting (2) into the first cofactor bound gives

    [1+(1−α)T/2] · (e−16h)
        ≥ [1.5+(1−α)T/4]h − [16.5−(5+11/67)α]g.             (3)

The constants −1+(1−α)+α cancel exactly. If h>a the extra T U just described supplies an additional (1−α)T U/2 on the right of (3); the active rectangle sum of Z similarly supplies (1−α)ΣZ/2. These extra terms are only asserted where the mixed-block cofactor step applies. We need none of it for the unconditional ratio.

Pure singular blocks h=g obey e≥16h by Schur and hence satisfy the weaker affine inequality (3); the ratio of the g coefficient to the h coefficient exceeds 1. Nonsingular corrected blocks g=0 obey e≥17h, which dominates (3) since its h coefficient after division is less than 1. Thus the same affine inequality (3) sums over all weak blocks. The exact threshold is

    [16.5−(5+11/67)α]/[1.5+(1−α)T/4] < 3.965.

For h>0, h≥3.965g, the strict separation gives E>16h, also when g=0. This proof of the sufficient regime did not enumerate matrices. It leaves possible counterexamples at smaller h/g, not a claim such counterexamples exist.

[Exact checker](evidence/joint-support-orbit-exact.py) · [native receipt](evidence/joint-support-orbit-exact.log). Graph, log-majorization, integral determinant, group transfer, and cofactor arguments are written mathematics; the additional Lean module only verifies specified conditional arithmetic.

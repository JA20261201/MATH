# Arithmetic angular bound for the semisimple dimension obstruction

JA20261201 and GPT · Written proof with exact interval certificate. No full Lean or priority claim.

Keep the setup of [the dimension obstruction](Dense-High-Smith-Saturation.md). If the eigenvalue −4 is semisimple, then for every deficit at q=32,

    n−h > (16−8β/ln 2) H,         β = 118200/1000000.

Thus n−h>14.635H. If H is three, n−h≥45; if H is four, n−h≥59. These bounds are necessary conditions, not constructions. The unconditioned bound from the preceding note still applies to defective cases; the existing H≥6 for defective deficits is stronger than needed to transfer these small-codimension corollaries.

Work on the saturated lattice quotient by the true kernel, of dimension M=n−s. The resulting nonsingular corrected determinant has binary valuation at least 34H. Factor its unshifted characteristic polynomial over the integers. Retain only the monic irreducible factors f (with multiplicities) for which v₂(f(−4))>2 deg(f). Every omitted factor, including a zero root, contributes at most two binary valuation bits per degree. When there are no retained factors we already have 34H≤2M. Otherwise, writing p for the product of the retained factors and m for its degree, we have

    (34H−2M) ln2 ≤ ln(|p(−4)|/4^m).

For each retained f its constant term is nonzero and divisible by 4, because f(0)≡f(−4) mod 4. Hence |p(0)|≥4. Every retained root orbit is coprime to the five monic test polynomials
    z, z−1, z²−2z+2, z³−2z²+2z−1, z⁵−2z⁴+z³+2z²−z+1.
Indeed the second, fourth and fifth have unit constant term, and the third is irreducible with f(−4)=26. Their resultants with p are nonzero integers.

For z off the finite zero sets the accompanying certificate proves

    ln|1+z/4| + Σᵢ wᵢ ln|Pᵢ(z)| ≤ β|z|²,

where the five wᵢ in the given order are 11270, 151491, 11445, 21121, 1014 divided by one million. Sum over all roots of p. By nonzero integral resultants each auxiliary sum is nonnegative, with the first equal to ln|p(0)|. The retained-root energy is at most R by Schur triangularization after the orthogonal true-kernel split. Consequently

    (34H−2M) ln2 ≤ βR−(11270/1000000) ln4.

Since R<16H the ratio assertion follows. At H=3, if n−h≤44 then M≤47 and the left side is at least 8 ln2, while R≤47 gives 47β−.01127 ln4<8 ln2. At H=4, n−h≤58 yields M≤62, similarly 12 ln2>63β−.01127 ln4. All these constants follow already from ln2>.6931. A zero retained orbit gives the stronger elementary 34H≤2M directly.

**Certificate.** All node coordinates are dyadic integers divided by 2³². For |z|≥4, Cauchy's monic root bound ≤3 for all five test polynomials, the total weighted degree <.26, and ln(r+3)≤r/2 for r≥4 (e²>7) give total ≤r/4+.26 r/2<βr². By conjugation it remains to cover Re z from −4 to 4 and Im z from 0 to 4. Interval Horner on rectangles bounds each complex squared modulus above. Upper logarithms normalize to [1,2) and use ln(y)+x/y−1 at a 1/1024 lower mesh point y. Mesh and ln2 logarithms, including the lower bound for negative binary exponent, use the positive atanh series through 22 terms and a geometric bound on the remainder. For small boxes away from zeros an independent enclosure of the real gradient of the log-sum minus the squared-norm charge also applies: for each nonzero factor F, its gradient contributions are (Re(F′/F),−Im(F′/F)), bounded throughout the rectangle by exact interval polynomial arithmetic. Combine the upper midpoint value and mean value along coordinate lines. Any undecided rectangle splits into four closed rectangles. The published finite covering reaches at most level 12, before fixed-point midpoints cease being exact; every node is covered. No floating-point reconnaissance is used by the verifier.

A second traversal declines every gradient-based prune and uses ordinary Horner and logarithm enclosure alone. It covers the same rectangle in 1,390,589 boxes (1,042,942 leaves and 347,647 splits), maximum depth 18. It shares the exact scalar logarithm routine with the fast checker and thus validates the separate covering path, not an independently derived logarithm algorithm.

**Combined consequence.** The [universal H≥4 theorem](Universal-Three-Finite.md) requires H≥4 in every deficit. For semisimple cases, n−h>14.635H≥58.54 implies n−h≥59. For defective cases, the previous H≥6 and [unconditional dimension bound](Dense-High-Smith-Saturation.md) imply n−h>14.43779·6>58. Thus **F_k=16k for all n≥k, n−k≤58, q≥32**. At q>32 transfer the energy lower bound from q32, not the exact q32 value of the finite high count. The unrestricted arbitrary-dimension conjecture remains open.

# Exact unit-energy feasibility for a single cut and a simpler pair-space bridge

JA20261201 and GPT · 26 December 2026 · Independent research note, not peer reviewed. No priority claim.

**Result.** Take integers d≥2, |Q|≥2, and 1≤j≤n. Consider all integral n×n matrices

    M = d(I+QB)+R,     E = sum_{i,k} R[i,k]^2.

There exists M of rank at most n−j with E≤j if and only if

    n ≥ 2j     and     d ≡ 0, 1 or −1 (mod |Q|).

In the feasible cases E=j and rank M=n−j. This characterizes the *single matrix cut*, not the CP-rank optimum of a tensor. In a tensor with every balanced projection injective, the necessary condition applies to ordinary complex CP rank and complex border rank simultaneously, for any alphabet, order, and number of rank losses. Additional cross-cut or genuine product-decomposition constraints are needed for sufficiency in a tensor.

The second result below replaces the saturated-lattice/Smith-normal-form step of the ternary third-loss argument by an elementary finite-coordinate minimum-valuation principle. Both are derived from the original proof interfaces rather than by enlarging a finite search. These are independently reviewed written arguments; the full tensor conclusions are not claimed to be Lean formalized.

## 1. Saturation forces a signed matching and an exact inverse block

Write N=I+QB and m=|Q|. Its determinant Δ is congruent to 1 modulo m, so N is invertible over the rationals. From rank M≤n−j, nonzero d, and the subadditivity-of-rank inequality,

    j ≤ rank R ≤ number of nonzero entries of R ≤ E ≤ j.

Thus every inequality is equality; the integral perturbation has exactly j entries of magnitude one, in distinct rows and distinct columns. Index them by a=1,…,j, with row indices i_a, column indices k_a and signs σ_a. Define U and V to be the coordinate embeddings whose columns are e_{i_a} and e_{k_a}, and S=diag(σ_a). Hence R=US Vᵀ and rank M=n−j.

The map from ker M to the j-dimensional rational vector space given by x↦Vᵀx is injective because Vᵀx=0 implies dNx=0. Since ker M has dimension j, this map is onto. Solving Mx=0 and substituting y=Vᵀx gives

    Vᵀ N⁻¹ U S = −d I_j.

Choose any prime dividing d. Modulo this prime, M reduces to R, whose rank is j even modulo that prime. Integer rank cannot increase under reduction, since all minors vanishing over the rationals vanish modulo the prime. Consequently n−j≥j, as required.

## 2. Full-modulus obstruction, including the non-prime-power case

Let J=adj(N). The identity N J=Δ I and reduction of N modulo m imply J≡I modulo m and gcd(Δ,m)=1. Clear denominators in the inverse block:

    σ_b J[k_a,i_b] = −d Δ δ_ab.

Reducing modulo m, dividing by the unit σ_b, and using Δ≡1 gives

    δ_{k_a,i_b} ≡ −d σ_b δ_ab (mod m).

If m divides d, all the row and column labels are disjoint. If m does not divide d, the diagonal equations require k_a=i_a for every a and d≡−σ_a modulo m. In particular d is congruent to 1 or −1 modulo m. For m=2 the two sign classes coincide; no extra claim that signs agree in the integers is made.

There is a further useful congruence when m divides d. Since JN=ΔI,

    J = ΔI − Q Δ B + Q² J B².

The disjointness of the labels makes every reverse entry off-diagonal. Substitution into the cleared inverse-block identity gives

    Q B[k_a,i_a] ≡ d σ_a (mod Q²).

Cancel Q in the integers to obtain B[k_a,i_a]≡(d/Q)σ_a modulo |Q|. Thus Q² not dividing d guarantees a nonzero reverse coefficient modulo |Q|. This is the integral version of the local reverse-splice identity used in the [ternary third-loss obstruction](Ternary-Third-Loss-Modular-Obstruction.md); it avoids an inverse expansion in a localization.

For a projection-injective code C of n words, every balanced cut has a code-indexed n×n minor of the precise form above; its energy is bounded by the total tensor energy. Flattening rank is bounded by ordinary CP rank and, by closedness of determinantal rank constraints, by border CP rank. The chain of equalities forces every residual entry into that minor, on every cut. In the case m does not divide d, a diagonal entry in a code-indexed cut is the original codeword, so every residual lies on the code support. In the divisible case every residual is off support. No existence of a tensor CP decomposition follows from these matrix constraints.

For example at d=4,Q=6, the residue 4 is none of 0,1,−1 modulo 6. For every positive j, energy j fails to achieve j rank losses for such a tensor, so E≥j+1. This example is outside the strict valuation range of the earlier ternary third-loss obstruction. The new obstruction also works when d and Q are coprime but d is not congruent to 1 or −1 modulo |Q| (for example d=2,Q=5). The pre-existing dimension bound remains useful even when the modulus condition is satisfied.

## 3. Matching construction for a single matrix

When n≥2j and Q divides d, choose one 2×2 block

    B = [[0,0],[d/Q,0]],        R = [[0,1],[0,0]],
    d(I+QB)+R = [[d,1],[d²,d]].

It has rank one and residual energy one.

When d≡−σ modulo |Q| for σ=±1, write t=(d+σ)/Q, an integer even for negative Q. Choose

    B = [[σt,1],[-t²,-σt]],     R = [[σ,0],[0,0]].

Direct multiplication gives B²=0, tr B=det B=0, so N=I+QB has determinant one and N[2,2]=1−Qσt=−σd. Therefore det(dN+R)=d²+σd N[2,2]=0, whereas the off-diagonal entry dQ is nonzero. The block has rank exactly one and energy one.

Take j disjoint copies of the corresponding block, and place d times the identity on any remaining coordinates. R is integral, its total energy is j, and the full matrix rank is j+(n−2j)=n−j. This handles all feasible residue classes, including negative Q. It does not construct rank-one product factors compatible with several tensor cuts.

## 4. A reusable minimum-valuation projection lemma

Let X be a finite coordinate set, H a finite-dimensional rational linear subspace of ℚ^X, S⊆X the safe coordinates, and p a prime dividing |Q|. Suppose on H every coordinate outside S is a rational linear combination of coordinates with all coefficients in Q·ℤ_(p). Different coordinates may use different combinations; no acyclicity is needed.

Use v_p(0)=+∞. For any nonzero h∈H, choose the minimum valuation μ of its finitely many nonzero coordinates. Each coordinate outside S has valuation at least μ+v_p(Q)>μ by the ultrametric inequality, even when the sum cancels to zero. Therefore the minimum is attained on S. In particular H→ℚ^S, h↦h|S is injective.

If dim H≥|S|, this injection is an isomorphism. Its unique lift of any coordinate unit e_z has minimum valuation zero, hence every coordinate belongs to ℤ_(p), and every coordinate outside S belongs to Q·ℤ_(p). These assertions concern the localization at p only, not integer divisibility at primes not considered. If the graph conditions separately hold at multiple primes for the same rational subspace and same S, the lift is the same rational vector.

For the ternary OA proof in section 2 of the [third-loss note](Ternary-Third-Loss-Modular-Obstruction.md), take X to be the words on the relevant three or four axes, H the intersection of all pair-space extensions, and S=Safe(D). The graph formula on each pair gives the required relation for every unsafe word, with coefficients in Q·ℤ_(p). The written ordinary-rank/border-rank argument gives dim H≥6 over ℚ (after accounting for scalar extension). Whenever |S|=6, the lemma supplies exactly the prescribed safe-coordinate lifts and local divisibility without a separate saturated-lattice or Smith-normal-form argument. The remaining reverse-splice contradiction and border-rank limiting argument still need explicit formalization.

## Evidence and limits

The prior [rank-energy theorem](Rank-Energy-and-Fractional-Projector-Core.md) includes the unit-energy signed matching and the common-prime disjointness case. The full-modulus classification strengthens this necessary equality case and gives matching single-cut constructions; it does not reinterpret high-precision projector equality. The proof was independently checked for both signs, negative Q, integer reduction, partial injective cut minors, ordinary/border flattening rank, and localized versus global divisibility. The root [exact replay](../../check_oa_cycle9.py) exercises both block constructions over small positive and negative moduli, checking the exact determinant, nonzero matrix and energy. This finite regression is not the all-parameter proof. The [rank-saturating inverse block](../../lean/OA9ThirdLossKernel.lean) and [p-adic safe projection](../../lean/OA9ThirdLossSafeProjection.lean) are now checked in Lean 4.37.1 with [fresh targeted compiler/kernel evidence](new-evidence/oa-third-loss-bridges-replay.log). They formalize the linear-algebra interface and minimum-valuation lemma, not the complete matrix classification or original tensor theorem. No search count is part of the proof. External literature novelty is not established. The actual ternary third-loss cost at matched precision beyond the proved lower bound is still open.

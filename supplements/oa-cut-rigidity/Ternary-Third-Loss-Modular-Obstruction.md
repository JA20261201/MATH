# Third rank loss cannot cost three units for a ternary orthogonal array

> **Update (28 December 2026):** the [matched energy-four endpoint](Matched-Third-Loss-Exact-Four.md) is now settled for every integer d=Q≥2, ordinary and border CP. Any statements below describing the matched optimum as open record this earlier research stage. Restricted-family and lower-bound statements remain unchanged.

JA20261201 and GPT · Independent research · 26 December 2026 (UTC+8) · Unreviewed research note · No priority claim.

**Result.** Let T be the indicator tensor of any ternary strength-two index-one orthogonal array on four columns (nine words). Take positive integer d≥2, integer |Q|≥2, and the admissible two-error model
    dA=dT+R+dQB,       E=Σ_x R_x²,       R,B integral.
If there is a prime p with 0<b=v_p(d)<2q, q=v_p(Q)>0, then E≤3 implies both ordinary complex CP rank(A) and complex border CP rank(A) are at least 7. Thus the minimum energy F₃ required for three rank losses is at least 4. In particular this holds for every matched integer Q=d≥2, and every prime-power d=p^b, Q=p^q with 0<b<2q. We do not determine whether energy four is attainable, or treat b≥2q or d,Q without a shared prime. The ordinary complex CP statement for the canonical array has now been formalized end to end in [CanonicalMatchedThird.lean](lean437/current/CanonicalMatchedThird.lean), with the original error norm and integral grid inputs. The [explicit OLS3 relabel transfer](lean437/current/CanonicalRelabelThird.lean) is also checked. Classification of all ternary full arrays up to relabeling and border-rank closure are independent written proofs; the numeric optimum at energy four is not established.

By the normalization in [Fourier completion](Fourier-Completion-Exact-Matched.md), all full ternary arrays are equivalent under independent symbol relabeling of their four coordinates to the array
    C={(s,t,s+t,2s+t): s,t∈F₃}.
Such relabeling preserves arithmetic feasibility, energy and both ranks. We therefore work with this canonical array.

## 1. Reduction to three signed units and a nonzero modular correction

Assume rank or border rank(A)≤6. The [general rank-energy bound](Rank-Energy-and-Fractional-Projector-Core.md) gives E≥3. Thus E=3, exactly three residual positions with signs ±1, and on every balanced cut the entire residual matrix F has three nonzero rows and three nonzero columns. Index each cut matrix by the nine codewords, using the unique row/column projections. Write
    M=dN+U S Vᵀ,  N=I+QB,
where B in this display denotes the integer correction *matrix* in the cut, U,V select the three distinct row indices I and column indices J in corresponding order, and S is diagonal with signs σ_i. M has rank exactly 6, since the clean principal submatrix has rank at least 6. Let O=Z_(p). N is invertible over O, and the kernel equation shows that the nullity of M equals the nullity of the three-by-three matrix I+(1/d)VᵀN⁻¹US over Q: a kernel vector x yields y=Vᵀx and x=−N⁻¹USy/d, with inverse y recovered by this equation. Nullity three therefore gives the exact identity
    VᵀN⁻¹U=−d S⁻¹.
Modulo p this forces I∩J=∅, since N⁻¹≡I and d≡0. If b<q, the off-diagonal entries of N⁻¹ belong to QO, contradicting this exact identity on each corresponding J_i,I_i. For q≤b<2q expand N⁻¹≡I−QB mod Q²O and divide by Q; then
    B[J_i,I_i] ≡ (d/Q) σ_i  (mod QO).
Each right-hand side is nonzero modulo QO because b−q<q. In particular, every residual position forces a nonzero modular *reverse* splice of its two codewords, independently of its sign.

## 2. Pair-space prolongation and reduction of its saturated lattice

For a pair of physical axes P, take the row space E_P on the pair side of the balanced flattening (rows indexed by complementary pair Pᶜ). Define F_P to be the three forbidden pair coordinates: the P-projections of the three codewords whose Pᶜ projections equal those of residual positions. Let L_P be the six remaining allowed pair coordinates. In codeword indexing, the corresponding rows are clean, so divided by d they form the six rows of N with indices L_P. On columns L_P they have invertible minor I+QB_LL over O. Thus the rational row space of rank six is a graph, for linear row coordinates h on P,
    h_F = h_L Q(I+QB_LL)⁻¹ B_LF.
In particular h_F∈QO for integral h_L, and reduction of the coefficient after division by Q is B_LF modulo QO.

For D equal to all four axes or any three axes, let W_D be the rational linear space of tensors on the coordinates in D that lie in the extensions of E_P along all pairs P⊆D. Under the rank or border rank hypothesis, dim W_D≥6. For exact rank-six decompositions their six projected products on D lie in the joint intersection and are independent, as their products on any one of its pairs are independent (contract the extra coordinate factors by generic functionals nonzero on all six). For border rank use a convergent sequence of actual rank≤6 tensors. All six balanced flattenings have rank exactly six eventually; their pair spaces converge in a constant-rank chart. The intersection dimension cannot decrease in the limit, since it is a kernel dimension of the stacked continuous complement projections. Rational and complex intersection dimensions agree for the rational limit tensor.

The O-lattice Λ=W_D∩O^(3^|D|) is saturated: if p v∈Λ with v integral then v∈Λ. As O is a discrete valuation ring, a saturated submodule of this finite free module is a free direct summand (equivalently use Smith normal form); its reduction modulo p has dimension dim_Q W_D. Every lattice vector has h_w∈QO if any pair projection w_P lies in F_P by the graph formula on the corresponding fiber. Thus its reduction is supported on the safe words
    Safe(D)={z: z_P∈L_P for every pair P⊆D}.
If |Safe(D)|=6, we have dim W_D=6 and the reduction onto these six coordinate positions is an isomorphism. In a basis of Λ the six-coordinate projection matrix has determinant a unit of O. Thus for each safe word z there exists h∈Λ with those six coordinates equal to e_z *exactly* over O. All remaining coordinates belong to QO.

For such h, consider any word w with w_P forbidden. Holding the other coordinates of a fiber fixed in the graph formula, divide h_w by Q and reduce modulo QO. If w agrees with z on D\P, the only allowed-pair coordinate that can contribute modulo QO is z_P, giving
    h_w/Q ≡ B[mix(w_P, c(z_P)_(Pᶜ))] (mod QO),
where c(z_P) is the unique codeword with the indicated P-projection and mix uses w on P, c on its complement in the *full* four-coordinate array. If w disagrees with z on D\P, all relevant coordinates of h vanish modulo QO, so h_w/Q≡0. This is valid even when D is a triple: the omitted coordinate is supplied by the codeword in the integer correction matrix, not by the suffix word.

A certificate rejecting a residual support is therefore: find a D with exactly six safe words, a safe z, a word w, and two pairs P,P'⊆D at which w is forbidden. Require z,w agree on D\P, disagree on D\P', and the cell mix(w_P,c(z_P)_(Pᶜ)) be one of the reverse splices forced nonzero in Section 1. The two equations for the same h_w/Q then contradict one another. No bounded search over signs, B, d or Q is involved.

## 3. Complete support replay

There are choose(81,3)=85,320 unsigned three-position supports. For each, loop over the three unordered balanced cuts (take their pair side containing physical axis 0). Find the unique codeword for each projected residual pair on either side. The disjoint row/column condition is exactly that the union of these two three-index sets has size six for every cut. This leaves 168 supports. For each surviving support, compute the three reverse-splice cells on each cut and the forbidden pair coordinates for all six physical pairs. Examine all four three-axis subsets and the complete four-axis set, calculate their safe words, and whenever exactly six survive, apply the local contradiction criterion of Section 2. The independently written [exact JavaScript replay](new-evidence/check_ternary_third_loss.mjs) checks the following full counts:

| Sorted number of symbols appearing on each axis of the residual | Surviving preliminary cut test | Direct modular contradiction |
|---|---:|---:|
| 1333 | 24 | 24 |
| 2223 | 72 | 72 |
| 2333 | 72 | 72 |
| Total | 168 | 168 |

All other supports were excluded by the cut test. The certificate uses only finite integer tuples and equality tests; it requires no solver or numerical tolerance. A separate [Python reference implementation](new-evidence/check_ternary_third_loss.py) expresses the same criterion. Two independent JavaScript implementations and the release replay agreed. A clean separate Python replay and Node replay of the published blobs also agreed; [the root exact CI entry](../../check_oa_cycle9.py) now directly invokes both support checkers and the weighted-fold graph. There are no remaining supports. This proves the theorem exactly, for arbitrary correction tensor B and sign choices, ordinary and border CP rank alike.

## 4. Finite support certificate in Lean

[OA9ThirdLossFinite.lean](../../lean/OA9ThirdLossFinite.lean) uses Lean 4.37.1 and the standard library. The theorem `OA9Third.finite_support_certificate` universally quantifies ordered supports a<b<c<81: if the six canonical codeword labels are pairwise distinct for each balanced cut, there exists a witness satisfying the checked contradiction criterion. The projection lookup tables are proved correct against the base-three arithmetic specification (`OA9Third.project_exact`); the codeword lookup is checked against the canonical code, and `OA9Third.triangle_count` proves exactly 168 candidate triples. The source uses kernel-reduced `decide`, not external computation as an axiom. Compilation reports only [propext, Classical.choice, Quot.sound] for the certificate and projection theorems and no axioms for the count.

To reproduce with the pinned Lean toolchain: `lean lean/OA9ThirdLossFinite.lean`. The existing repository `verify_lean.py` also includes this source in its fresh-module compilation and axiom audit. The finite theorem alone verifies the certificate after the six-label premise. The new [terminal theorem](lean437/current/CanonicalThirdObstruction.lean) connects the original ordinary CP grid model to exact rank constraints, p-adic graph equations, rational prolongation dimension, safe coordinate lift, and the same finite certificate, without assuming any of them. The [valuation wrapper](lean437/current/CanonicalMatchedThird.lean) discharges the arithmetic norm premises. The two standard OLS3 conventions and supplied relabeling are checked, while classification of arbitrary arrays and border-rank continuity are not formalized here.

**Limitations.** The result raises the global third-loss lower bound from 3 to 4 in the stated precision regime; it does not establish F₃=4 or the whole spectrum. The weighted common-direction theorem is independent and needs no finite support enumeration. No priority claim or peer-review claim is made.

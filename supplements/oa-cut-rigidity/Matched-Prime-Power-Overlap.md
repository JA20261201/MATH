# A five-to-four rational CP trade in matched orthogonal-array tensors

**Status.** Written proof and symbolic and finite verification; not peer reviewed. This note concerns ordinary CP rank (over the rationals or complexes), not merely flattening ranks. No unrestricted optimality or priority claim is made.

**Later refinement.** [Fourier completion](Fourier-Completion-Exact-Matched.md) proves the global matched ternary OA exact first and second losses, including the energy-one witness which was open in the initial version below; the five-word constant-coefficient fold gives exact complex CP and border rank 7. The original rational four-product block proof and restricted local rank obstruction below remain valid. [Strict intermediate constructions](Intermediate-Precision-Fold.md) extend the fold to Q=2d; they were not covered in the initial note.

## 1. Model and local theorem

Let C be a finite set of distinct words in A₁×A₂×A₃×A₄; every pair of coordinate projections is jointly injective on C. Write n=|C|, T=Σ_{c∈C} e_c for its indicator tensor, using unit coordinate tensors. An admissible tensor is X=T+QB+R/d with B,R integral arrays; residual energy is E=Σ R_w². Here Q≥2, d>0 are integers and Q divides d. The matched setting is d=Q. Rank means ordinary CP rank; an explicit rational decomposition works over both ℚ and ℂ. The exact rank of T is n, because any 2|2 flattening is a partial permutation with n ones and the coordinate expansion attains n.

**Five-word trade.** Suppose, after independent symbol relabelings, C contains precisely the following required words (additional words are allowed):
- (a,t,t,t), t=0,1;
- (b,t,t+1,t+2), t=0,1,2, with the last three coordinates' symbols indexed cyclically modulo 3 and a≠b.

Then an X of rank at most n−1 exists with E=2(d/Q)². Its corrections are entirely off C. In particular E=2 in the matched model, including every matched prime power Q=d.

**Proof.** Add Q on the three a-layer clones (a,t,t+1,t+2) by choosing B=1 there. Add 1/Q on the two b-layer clones (b,t,t,t) by choosing R=d/Q there. Set B=R=0 elsewhere. Each clone differs from its source word only in coordinate one, and therefore cannot already be in C by pair injectivity. The affected original coordinate terms plus their clones factor exactly as

    (e_a + Q⁻¹ e_b) ⊗ H,
    H = sum_{t=0,1} e_t⊗e_t⊗e_t + Q sum_{t=0,1,2} e_t⊗e_{t+1}⊗e_{t+2}.

The contraction of H in its first factor against (x,y,z) is

    M(x,y,z) = [ x   Qz  0  ]
               [ 0   y   Qx ]
               [ Qy  0   0  ].

Write e₀,e₁,e₂ for standard 3-vectors. The following identity exhibits four rational simple tensors:

    M(x,y,z) =  x e₁ (−e₀/Q − e₁ + Qe₂)ᵀ
             + y (−e₀ − e₁/Q + Qe₂) e₀ᵀ
             + (x+y) (e₀+e₁/Q)(e₀+Qe₁)ᵀ
             + Q(z−x−y)e₀e₁ᵀ.

It follows by multiplying out the four matrices. The identity holds for all x,y,z, so it is an identity of 3-tensors. Tensor on the left by the common first-coordinate factor and keep the other n−5 original atoms. This proves the claimed rank and energy, with no special field extensions or limiting argument. ∎

**Independent conceptual check.** The determinant of M is Q³xyz. The matrix U=M(1,1,1) is invertible, and V=M(0,1,2) has det(V−λU)=Q³(−λ)(1−λ)(2−λ). Thus VU⁻¹ has three distinct rational eigenvalues. If P_i are its spectral projectors, U and V lie in the span of the three rational rank-one matrices P_i U. Finally W=M(0,0,1) has rank one; U,V,W span the three-dimensional slice space. This independently establishes the same four-term upper bound.

**Exact local rank, not global sharpness.** The rank of H is exactly four over ℂ (even the border rank is four). If a three-slice 3×3×3 tensor with invertible slice U has rank three, its factorization writes all slice ratios M U⁻¹ simultaneously diagonal in one basis. In particular they commute. The same necessary condition holds on the border-rank-at-most-three locus, since the corresponding commutator with U⁻¹ replaced by adj(U) has polynomial entries and the invertible-slice chart is open. For the V,W above,

    [VU⁻¹,WU⁻¹] = [ 0    0     1/Q  ]
                   [ 1/Q  0    −1/Q² ]
                   [ 0    0     0    ].

This proves the local lower bound. Rank cannot simply be added to that of the n−5 unchanged atoms, so no global lower bound n−1 follows.

## 2. Why every full ternary order-four OA contains the trade

An index-one strength-two orthogonal array with four columns on three symbols has nine words; any two coordinates give all 3×3 possible pairs. Fix two distinct first-coordinate values a and b. In the a-layer, each of the three remaining columns is a permutation of the symbols. Relabel them independently so that the a-layer consists of the three triples (t,t,t). In the b-layer write the triples as (t,f(t),g(t)). The maps f,g are permutations, by the paired projections which include coordinate one. By paired projections on the remaining three coordinates, t, f(t) and g(t) are mutually distinct for each t (otherwise that pair repeats a diagonal pair from the a-layer). Thus f and g are the two opposite 3-cycles. Choose the simultaneous numbering of the symbols so f(t)=t+1 and g(t)=t+2. Keeping only two old-layer diagonal atoms and all three b-layer atoms gives exactly Section 1. Consequently for every such array the unperturbed rank is 9 and some admissible X has rank ≤8 at E=2(d/Q)². For example the usual OLS₃ words (s,j,s+j,s+2j) acquire this form at a=0,b=1 upon multiplying the fourth coordinate by 2 modulo 3.

## 3. Positive-density rank savings in a single indecomposed ambient array

Let G be the m-dimensional vector space over the three-element field, m≥1, h=|G|=3ᵐ. On four copies of G take the full array

    C_G = {(s,j,s+j,2s+j): s,j∈G}.

Every two-coordinate map (s,j) to the chosen two entries has nonzero determinant in the three-element field, so it is bijective. In particular the array is full and its unperturbed rank is h².

Pair floor(h/2) disjoint first-coordinate values arbitrarily, leaving one unpaired. For any pair choose an orientation a,b and write δ=b−a. Its additive subgroup D={0,δ,2δ} has order three. Partition the j-symbols into its h/3 cosets. On the coset J=j₀+D, label the j-axis by j₀+tδ, the third axis by a+j₀+tδ and the fourth by 2a+j₀+tδ (t modulo three). The a- and b-layer triples on these axes are exactly (t,t,t) and (t,t+1,t+2). This gives one Section 1 trade on J. The sets of entries touched by distinct trades are disjoint: either the first-coordinate pair or the second-coordinate coset distinguishes them. The potentially differing local symbol labels require no global relabeling; each is just a naming of its own factor vectors.

For every integer 0≤j≤floor(h/2)h/3, perform j of these trades. Their n−5j unaffected original atoms and 4j product terms yield

    rank_CP(X) ≤ h²−j,       E=2j(d/Q)².

Since floor(h/2)h/3=h(h−1)/6, this produces savings approaching one sixth of the rank of *one full additive OA family*, not merely a disjoint direct sum of separately constructed arrays. No lower bound matching this attainable rank–energy curve is asserted.

## 4. Sharpness of the two-clone mechanism within a restricted template

Why retain two diagonal atoms rather than one? Let h≥3 and Δ_h=Σ_t e_t⊗e_t⊗e_t. After normalizing an entire new layer to Δ_h, a single old atom has mutually distinct normalized coordinates i,j,k (by pair injectivity). The compressed three-tensor QΔ_h+e_i⊗e_j⊗e_k has CP and border rank exactly h+1; thus this *specific* attempt with a single small clone cannot save rank. Indeed, M(x)=Q diag(x)+x_i E_{jk}. For U=M(1,…,1) the ratio is
    M(x)U⁻¹ = diag(x)+(x_i−x_j)E_{jk}/Q.
The ratios obtained with x=e_i and x=e_k have commutator E_{jk}/Q≠0. If the rank or border rank were ≤h the ratios would commute, by the same diagonal-factor argument as above, now in dimension h. The h+1 displayed coordinate atoms attain this bound. This argument does not exclude other tensor designs, simultaneous interactions using the other untouched atoms, or rank savings at E=1 in the original general model.

## 5. Scope

The trade addresses the ordinary-CP-overlap caveat in the cycle-6 prime-power restrictions on *disjoint* coordinate-block replacements (starting revision 6f1093c6472a7526b0b57f11e25d3d4255d5f695). It concerns four tensor factors, and in the divisibility form Q|d. In particular it yields no general q>b conclusion when Q=p^q and d=p^b. It does not prove an optimal global energy, exact minimum CP rank, priority, nor a result for arbitrary higher order. The examples change T modulo QB in three entries deliberately; this is essential since the small residual alone is not the full perturbation. The script included with this note checks the four-term identity symbolically over the rational function field, the nonzero commutator, and sparse entrywise reconstruction of representative full arrays and packed trades. Finite tests are cross-checks, not the proof. The general packing and counting arguments here are written mathematics. The canonical ternary matched case at every integer d≥2 is separately [formalized in Lean](lean437/current/MatchedLayerWitness.lean), including actual eight-product decomposition and energy 2.


## 6. A counting obstruction to lifting the same local trade to more factors

Let k≥2 and let C be an order-2k code for which every projection onto k coordinates is injective. Select s words in one first-coordinate layer and t in another. Erase the first symbol and denote by H their sum of coordinate tensors on the remaining 2k−1 factors, with arbitrary nonzero complex weights. Then

    border-rank(H) ≥ s+t−floor(st / binom(2k−1,k−1)).

In particular any j units saved against these s+t coordinate atoms require st≥j binom(2k−1,k−1). This is about the folded block, not a lower bound for the whole tensor in the presence of other atoms.

**Proof.** For a (k−1)-subset I of the remaining coordinate positions, its k-element complement separates all selected words by the hypothesis. Within either layer the projection onto I is injective, because coordinate one together with I has size k. Thus each repeated projected row on I comes from exactly one cross-layer pair. Let c_I count such pairs. Distinct nonzero rows of the I|Iᶜ flattening have disjoint nonempty column supports, even with arbitrary nonzero weights, so this flattening has exact rank s+t−c_I. Each cross-layer pair agrees on at most k−1 coordinates (else k positions would not separate it); therefore the pair can contribute to at most one of the c_I. Summing gives Σ_I c_I≤st. Some c_I≤floor(st/binom(2k−1,k−1)). Flattening rank lower-bounds even border rank, proving the claim. ∎

For s=2, t=3 and k≥3, st=6<binom(2k−1,k−1), so the folded five-term block has rank exactly five: this particular four-factor construction cannot be lifted unchanged to any higher even order with k-projection injectivity. This obstruction is structural and does not exclude more elaborate trades.

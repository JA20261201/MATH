# Exact border rank of the weighted ternary pencil

JA20261201 and GPT · 29 December 2026. Written proof, independently reviewed, with exact finite diagnostics; not peer reviewed and no priority claim. This is a continuous weighting extension of the previous ternary signed example, not a classification of all OA residuals.

Let indices be in Z/3Z. Write D_i=e_i⊗e_i⊗e_i, E_i=e_i⊗e_{i+1}⊗e_{i-1}, and O_i=e_i⊗e_{i-1}⊗e_{i+1}; the output vectors φ,ψ are independent. For nonzero complex coefficients d_i,b_i,c_i, define

    T = φ ⊗ Σ_i d_i D_i + ψ ⊗ Σ_i (b_i E_i+c_i O_i),
    B = ∏_i b_i, C = ∏_i c_i.

**Theorem.** All three balanced flattenings and all six three-way regroupings have ordinary and complex border rank 6. The genuine four-way ordinary and complex border ranks are both 6 if B=C and both 7 otherwise.

## Pair-image and normalization lemmas

In each balanced cut the image on the two ordinary slots has three independent diagonal units and three off-diagonal paired generators, one for each unordered pair {i,j}. The latter have two nonzero coefficients u,v on E_ij,E_ji. The opposite image is the full six-dimensional ordinary-slot-by-span{φ,ψ} space. Each side therefore admits a basis of six decomposable vectors: on the ordinary pair, replace uE_ij+vE_ji by (e_i+e_j)⊗(v e_i+u e_j), whose diagonal additions are in the image. Each opposite image has the coordinate basis. Thus using either side as the two singleton factors of its three-way regrouping gives an expression with six simple regrouped terms. The corresponding balanced cut gives the lower bound 6, also for border rank.

Over C, diagonal invertible changes in the three ordinary slots can normalize the coefficient lists to constants d,b,c. Choose d³=∏d_i, b³=B, c³=C. Logarithms of each ratio may be chosen with class sum zero, since its product is one. The linear map from the three lists of diagonal logarithms to the nine log ratios has kernel exactly the constant lists whose three constants sum to zero. Indeed the zero diagonal equations give f_i=−g_i−h_i; comparing the two cyclic equations gives g−h constant, and the cyclic second-difference equations then make g,h constant. The kernel dimension is two; its image is the dimension-seven space of triples of lists with equal class sums. This contains the chosen zero-class-sum logarithms. Exponentiating the solution gives the required diagonal changes. If B=C choose b=c.

## Exact upper bounds

Put D=Σ D_i, E=Σ E_i and O=Σ O_i. The normalized tensor is

    (dφ−bψ)⊗D + ψ⊗(bD+bE+cO).

The first summand takes three terms. By a cyclic shift in the labels of the second and third ordinary slots in the second summand, its inner tensor is equivalent to cD+b(E+O). Fix ω a primitive complex cube root, u³=c, and x=b/u². Define v_j=x e0+u ω^j e1+u ω^(−j)e2. Then

    cD+b(E+O) = (1/3) Σ_{j=0}² v_j⊗v_j⊗v_j + (c−x³)e0⊗e0⊗e0.

For each triple of distinct labels the surviving coefficient is xu²=b; for three equal labels the coefficients are x³,u³,u³; all other coefficients vanish by the cube-root sum. The remainder vanishes exactly when b³=c³. Hence ordinary rank is at most 7, or 6 if B=C.

## Closed lower bound for B≠C

Apply the [triple-image compatibility test](Ternary-Prolongation-Obstruction.md) to the three ordinary pair images. For a normalized pencil their three equations on every unused slot label impose weighted transposition relations between triples of the same multiset. The three equal-letter vertices are isolated. The six all-distinct vertices form K3,3, with ratios fixed by parity, so this component always contributes one degree of freedom. For each of the six multisets {a,a,b}, the three vertices form a triangle, with monodromy (b/c)^3 or its inverse. The latter components contribute one dimension each exactly when B=C, and zero each otherwise. Thus the intersection dimension is 10 or 4, respectively. Under border rank ≤6, the three balanced ranks are saturated and the closed intersection condition requires dimension at least 6. This proves border rank ≥7 in the unbalanced case, and the upper bounds finish the theorem. The general closed incidence principle is a special case of multigraded border apolarity; see Buczyńska–Buczyński, [Apolarity, border rank and multigraded Hilbert scheme](https://arxiv.org/abs/1910.01944), Theorem 3.15. We make no novelty claim for that general technique.

## Integral lifts: a uniform effective sufficient gate

Work in the coordinate output basis φ=e0, ψ=e1 (allow further zero output coordinates), with nonzero integer weights, Δ=B−C≠0, and L=lcm of the absolute nine weights. For every positive integer Q **not dividing** |Δ|L², the minimum complex ordinary and border rank over all integer lifts T+QX equals 7. In particular all Q>|Δ|L² suffice. The gate is sufficient, not a characterization of the excluded moduli.

Choose p|Q with V=v_p(Q)>v_p(Δ)+2v_p(L). More sharply write s=max(max_i v_p(d_i), min(max_i v_p(b_i),max_i v_p(c_i))), m=max_i(v_p(b_i),v_p(c_i)); it suffices that V>s+max(v_p(Δ),m). In each ordinary-pair balanced cut choose one column from each of the six disjointly supported blocks at T, then one pivot row in each. Divide each selected column by its pivot coefficient in Q_p, choosing the smaller-valuation coefficient in a two-entry block. The resulting pivot submatrix is I modulo p^(V−s), and the baseline normalized columns are integral. Under border rank ≤6 of the lifted tensor, these six columns span its image and the corresponding Cramer annihilators are integral over Z_p and agree with the baseline normalized equations modulo p^(V−s).

Take a square minor of the combined equations using three rows/vertices from each of the six triangle components and five tree edges/nonroot vertices of the K3,3 component. Its order is 23. For a triangle, the two determinant terms in the original weighted equations are ±B and ∓C: the two oriented cyclic paths use each b_i and c_j exactly once. Normalizing by the three pivots divides by their product, and all normalized entries are integral. The inverse of a triangle block therefore has denominator with p-valuation at most v_p(Δ). For the K3,3 component, let the vertex weights be b_i on even permutations and c_j on odd permutations. The equation on each edge is the equality of the two coordinates after division by these weights. Choose a root of globally least valuation and join every vertex on the other side to it. Then join the other two vertices of the root's side to the opposite vertex of least valuation. Each tree edge is normalized by the smaller valuation coefficient. Root removal gives a triangular system: first-layer pivots are units, and the possible denominator loss from one additional layer is at most m. Thus the 23×23 baseline block has inverse denominator with valuation at most max(v_p(Δ),m). Since V−s is strictly larger, multiplying the perturbed block by the baseline inverse yields an identity modulo p. It stays nonsingular over Q_p and hence over C. The triple-image dimension is at most 4, excluding border rank ≤6. The zero lift attains rank 7 by the theorem. When all weights are p-units this local sufficient condition simplifies to V>v_p(Δ).

[Independent checker](check_weighted_ternary_pencil.py) tests all six oriented balanced cut ranks and the exact weighted graph dimensions across 145 integer examples, including both product regimes and modular specializations, as well as 119,745 unit congruence lift identities. The finite checks are not proofs of the complex GL normalization, incidence limit argument, or general lift theorem.

## Exact congruence classification when every weight is a unit

If Q≥2 and all nine weights are coprime to Q, the minimum ordinary rank and minimum complex border rank over T+QX are both **6 when B≡C mod Q and 7 otherwise**. For the second case choose p^V exactly dividing Q with V>v_p(B−C); the refined gate above applies (s=m=0). For the first case, choose a nonzero integer t representing b₂/(c₀c₁)≡c₂/(b₀b₁) modulo Q. Keep the other seven weights and replace b₂,c₂ by c₀c₁t,b₀b₁t. This is an integer congruence lift with nine nonzero weights and exactly equal products. The zero-lift theorem yields rank 6 for it. All lifts have balanced cut rank at least 6, since reducing modulo any prime dividing Q preserves six disjoint nonzero pivots of the original cut. This proves the exact two-valued answer without any restriction on how large Q is. It does not apply to nonunit weights, in particular the diagonal weight 2 at the even modulus of the original signed example.

[Lean evidence](../../lean/Cycle20WeightedIdentities.lean) verifies six named algebraic/finite declarations: triangle holonomy and forced vanishing, oriented edge graph and partition, cyclic Fourier projector and four-term polynomial identity coefficient by coefficient. The normalization, complex border geometry and integral-lift theorem are written mathematics, not end-to-end Lean.

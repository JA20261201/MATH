# A matrix multiplication slice forces binary high-loss rigidity

Research note, JA20261201 and GPT, 29 December 2026. Written proof using published secant equations, with a finite reconstruction checker; no peer-review or priority claim.

## Statement

Use the setup of [the even-characteristic cut-onset theorem](Even-Characteristic-Onset.md): the alphabet is a finite field k of characteristic two, q=|k|, λ≠0,1, n=q², the array words are (x,y,x+y,x+λy), T is their 0–1 indicator, and X=2T+R+2QB has integer R,B and positive integer Q. Rank and border rank of coefficient tensors are over **the complex numbers**. Write r=n−j, the permitted surviving rank, and suppose R attains energy 4j at the stated high-precision gate
`2Q>(2+2√(j/(r+1)))^(r+1)`. Then, if the binary degree s=[F₂(λ):F₂] is greater than two, every optimal ordinary-CP or border-CP residual with r≤6 is a coordinate deletion. Equivalently, a noncoordinate optimum requires r≥7. This separates the true CP models from the three balanced cuts at each r=4,5,6: start with the eight-label cut swap from the cited theorem, and additionally delete n−r−4 of the n−8 unaffected words.

This does not settle the *first* CP onset at small j or exhibit a noncoordinate CP minimizer at r=7. The key improvement is that at the **same explicit gate**, the bound applies to all integer lifts B, not just B=0 or an unspecified eventual precision.

## 1. All higher-degree orbits have size eight

For each nonzero syndrome (u,v), the three transposes from the cited cut theorem act by translations. Write α=1/(λ+1), w=(u+v,u+v/λ), t=(u,v/λ). The orbit is a coset of span₂{w,αw,t}; its first two generators are independent because w≠0 and α∉F₂. If its size were four, t would be on the field line k w. Taking a determinant forces u²+v²/λ=0. Thus u≠0 and v=βu, where β²=λ. Then t=a w, α=a² for a=1/(1+β). Four elements would require a∈{0,1,a²,1+a²}; since a∉F₂ this implies a²+a+1=0. Consequently a, β and λ lie in F₄, contrary to s>2.

Let m count the −2 deleted words and N the number of occupied offword orbits. The matching from the projector theorem identifies offwords bijectively with fractional words; hence j=m+4N and m+8N≤n, or r≥4N. A noncoordinate minimizer with r<8 has exactly one orbit. In this case the same eight fractional labels must occur in all balanced cuts, which by the one-orbit classification in the cited note forces u=0, v=0, v=u, or v=λu. These are exactly the four single-symbol directions: for instance v=u arises by changing just the first symbol of a word and v=λu by changing just the second. The offword sign σ∈{+1,−1} is constant along the orbit by transpose symmetry.

## 2. Extracting the actual 2-by-2 matrix multiplication tensor

Permute axes to put the changed symbol fourth. Reparameterize the independent coordinate forms and rescale the symbols to put the array back in the form (x,y,x+y,x+λ'y); the six cross-ratio transforms of λ generate the same binary subfield and we rename λ' as λ. Translate by a codeword and scale the nonzero symbol increment to 1. The syndrome is now (0,1). With S=span₂{1,α}, the eight affected bases are
`(z,(z+ε)/λ), z∈S, ε∈F₂`.
Indeed w=(1,1/λ) and t=(0,1/λ). Their word fourth symbol is ε, and their third symbol is (λ+1)(z+αε)/λ. For each there is also the offword at that same base and the opposite fourth symbol.

In 2T+R, fix the fourth coordinate at zero. Restrict to first symbols S, second symbols S/λ and third symbols (λ+1)S/λ. Every word with first symbol in S and fourth symbol zero *already* lies among the four fractional words with ε=0: no other unmodified or deleted codeword can contaminate the slice. The only possible offword contributions here have ε=1. After relabeling the restricted sets we get exactly the eight entries
`(z,z+ε,z+αε) ↦ σ^ε`.
Write z=i+jα, k=i+j+ε (binary bits). Relabel first axis (i,j) unchanged; on the second axis send a+bα to (b,a+b); on the third send a+bα to (a+b,a). The positions become (ij,jk,ki), and σ^ε=σ^(i+j+k). The signs are removed by diagonal sign changes on the three axes, one factor σ^i, σ^j, σ^k. These transformations are signed permutations over the integers. Thus the restriction of **X** is integrally congruent modulo 2Q to M₂=Σ e_ij ⊗ e_jk ⊗ e_ki. Permuting the output basis by transpose, if required, is integral as well.

## 3. Transferring the known secant equations without assuming good reduction

By Landsberg's [border-rank-seven theorem](https://arxiv.org/abs/math/0407224) the unlifted restricted tensor already excludes border rank six. To handle *arbitrary* lifts at the given explicit precision we use the two specific integer-coefficient polynomials f₁₉ and f₂₀ from Bläser–Christandl–Zuiddam, [The border support rank of two-by-two matrix multiplication is seven](https://arxiv.org/abs/1705.09652), §§3.2–3.3, especially Definition 5 and the evaluation formulas in the proof of Theorem 2. In their notation the parameter of the perturbed multiplication tensor equals **one** for M₂ (it is not our q). Both polynomials vanish on the complex sixth secant cone. The coordinate polynomials are integral: each basis evaluation is contraction of the integral wedge forms against a tensor power, equivalently sums of products of determinants (§3.2); symmetrization does not change this evaluation on equal tensor powers. The displayed linear combinations have integer coefficients. The published evaluations, with their normalizations, are
`f₁₉(M₂)=5·69332245782016022615247261570208505413020193878724712262`, and
`f₂₀(M₂)=−2·730140480`. Their gcd in absolute value is 270.

If X had border rank at most six, both polynomials would vanish on the signed-and-reindexed restriction over ℂ. Congruence of its integer entries to M₂ modulo 2Q would force 2Q to divide both evaluations, hence 270. This gives an obstruction whenever 2Q does not divide 270; for dyadic Q≥2, already 4 does not divide 270. For general Q at the stated gate, r<4 was impossible by orbit counting. For r=4,5,6, since n≥64, j/(r+1)≥58/7>4, so 2Q>6^(r+1)>270. This rules out all r≤6 as claimed. The argument uses congruence of a *specific integer polynomial*, not a blanket assertion that border rank descends modulo a prime.

One may independently recover the weaker r≥6 using only a degree-bounded commutator test modulo 2. Contracting the M₂ slices with the matrices I₂, E₁₂, E₂₁ gives the identity and the two left multiplication operators on 2-by-2 matrices, up to fixed reindexing. The commutator of the latter two is invertible modulo 2 since E₁₂E₂₁−E₂₁E₁₂=diag(1,−1). Thus for the lifted tensor the normalizing slice H and the polynomial commutator B adj(H) C adj(H)−C adj(H) B adj(H) have nonzero determinants over ℂ. Strassen's standard inequality from the [odd global-tail proof](Odd-Characteristic-Global-Tail.md) then gives 4≤2(r−4). The stronger seventh unit comes from the two published equations above, whose evaluation and ideal-membership theorem are cited, not recomputed in Lean.

## 4. A degree-two corollary (excluding surviving ranks below six)

If s=2, a noncoordinate optimum in either CP model still requires r≥6. This does **not** exclude r=6 at a quadratic slope. Here q may be larger than 4; the argument does not assume the full alphabet equals the slope subfield.

Let f denote the number of offword cells, or equivalently fractional codewords. Since j=m+f/2 and m+f≤n, f≤2r. At a four-cell (short) orbit the determinant computation gives v=βu, u≠0, with β²=λ and β≠1. The linear functional g(x,y)=y+x/β vanishes on its translation space: the two entries of w are in ratio 1:1/β. Thus g takes a single value gᵢ on each short orbit in cut A. The left labels in B and C respectively shift that orbit by (0,uᵢ) and (0,vᵢ/λ); their g-values translate by uᵢ and uᵢ/β. Because the left labels in each cut are matchings on precisely the same fractional words, their g-multisets agree.

For r≤5 we have f≤10, so the only possible nonempty orbit patterns are 8, 4, or 4+4. For the single eight-cell orbit, the one-symbol classification and the slice argument above apply without change and already the elementary commutator gives r≥6. A single short is impossible since g₁+u₁≠g₁. For two short orbits, equality of multisets {g₁,g₂}={g₁+u₁,g₂+u₂} (cancel the common multiplicity four) forces g₁≠g₂ and u₁=u₂=g₁+g₂: the only possible permutation swaps the two entries. The same conclusion for the third cut gives u₁/β=g₁+g₂=u₁, contradicting β≠1. Signs are immaterial for this obstruction.

## Reproducibility and scope

[Integer reconstruction checks](check-binary-tail.js) directly decode the actual three transposes, test sizes and the matching classification, and compare all 64 entries of the signed restricted slice with the M₂ support for both signs and several independently generated affine shifts. They also check the gcd of the *published* evaluations; these finite tests do not establish arbitrary extension degree or independently recompute the secant equations. The source of the new rank obstruction is identifying the multiplication tensor inside the equality orbit.

[Cycle19BinarySlice](../../lean/Cycle19BinarySlice.lean) checks the finite bit-index identity, coverage, sign factorization and gcd of the published evaluation integers. The orbit geometry and cited secant equation membership are written and not Lean-verified.

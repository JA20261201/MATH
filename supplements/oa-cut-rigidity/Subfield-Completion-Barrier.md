# Sharp subfield barrier for one-common-vector swap completions

**Research note.** Written mathematics, not an end-to-end Lean proof or a claim of priority. Tensor ranks in this note are over the complex numbers, not over the finite alphabet. Compare the [positive subfield construction](Characteristic-Onset.md), [odd swap](Odd-Characteristic-Cut-Onset.md), and [binary swap](Even-Characteristic-Onset.md).

## The completion question

Let k be a finite field of characteristic p, λ∈k outside {0,1}, K=F_p(λ), and c=λ/(λ−1). Thus c and 1−c are both nonzero. After separate coordinate relabelings, projecting the affine four-column array onto its first three columns gives the ternary relation

    z = c x + (1−c)y,       equivalently       y = λx + (1−λ)z.

In the fourth column take the normalized fiber label x−y. Fix a nonempty footprint S⊆k. The two mandatory sets of triples, at fourth letters 0 and 1, are

    (y,y,y),       (y+1,y,y+c)           for every y∈S.

Each set has |S| elements and they are disjoint. Let L be **any complex three-tensor** supported on the ternary relation, with nonzero coefficients on both mandatory sets. It may be reweighted arbitrarily or padded with any other triples of the relation anywhere in the alphabet.

**Theorem.** If the complex border rank of L is at most |S|, then S contains a full affine coset a+K. In fact the support of the contraction coefficients giving any nonzero rank-one middle slice is a coset of a K-linear subspace containing K (when no other middle symbols are active). Consequently the smallest possible footprint size is exactly |K| if one may choose S and the weights. A further phase test is given below.

### Proof

Because every pair (x,z) determines at most one y, the middle slices are supported on disjoint cells. Every active middle slice is nonzero and the active slices are linearly independent. At least the |S| mandatory slices are active. Flattening rank never exceeds border rank, so under the hypothesis exactly the symbols of S are active and the middle slice space has dimension |S|. A complex tensor of border rank at most r with an r-dimensional slice space must have a projective rank-one point in that space: take a convergent sequence of rank-at-most-r tensors. Their flattenings eventually have rank exactly r and their slice spaces are spans of r rank-one matrices. Limits of these r-planes give the original space; projective compactness of the rank-one variety supplies the desired point. (For the usual complex Zariski definition, the constructible rank-at-most-r locus has the same Euclidean and Zariski closure.)

Write this matrix as M=Σ_y a_y L_y, and A={y:a_y≠0}⊆S. Disjointness of the slice supports prevents cancellation at mandatory cells. Thus its nonzero row support contains A and A+1 and its nonzero column support contains A and A+c. A rank-one support is a Cartesian product. For any x∈A∪(A+1), z∈A∪(A+c), the unique decoded middle symbol y=λx+(1−λ)z must therefore belong to A. In particular λA+(1−λ)A⊆A. For fixed b∈(1−λ)A the translate λA+b has size |A|, so it equals A. The stabilizer H={h:A+h=A} is an additive subgroup. Fixing a₀∈A and subtracting pairs of translates gives (1−λ)(A−a₀)⊆H. Their sizes force |H|≥|A|, while a₀+H⊆A forces |H|≤|A|. Hence A=a₀+H. Substituting this in the sumset inclusion yields λH⊆H, and hence λH=H. An additive subgroup of a finite field stable under multiplication by λ is a K-linear subspace, since K=F_p[λ]. Finally use the second set of rows: λ(A+1)+(1−λ)A=A+λ⊆A, so λ∈H. By K-linearity H contains 1 and all of K. Thus A contains a₀+K.

Conversely S=K attains the bound. On K³ take L to be the indicator of the full ternary relation, zero elsewhere; all mandatory entries equal 1. Its standard additive-character formula
`1[z=cx+(1−c)y]=|K|⁻¹ Σ_χ χ(cx)χ((1−c)y)conj(χ(z))`
uses exactly |K| product terms; the middle flattening has rank |K|. Thus the ordinary and border completion thresholds are both sharp when the footprint may be chosen. The necessity “contains a coset of K” is not asserted sufficient for an arbitrary prescribed S or weighting.

### Signed refinement

Let each mandatory quotient L(y+1,y,y+c)/L(y,y,y) equal a fixed complex number σ. If M=u⊗v is as above, then for all y∈A this quotient equals u(y+1)v(y+c)/(u(y)v(y)). Since A is invariant under the translations 1 and c in K, the product of these quotients over A is 1. Hence σ^|A|=1. If p is odd and σ=−1, this is impossible: every such A has cardinality a power of the odd prime p. For that sign there is **no** border-rank-|S| completion at any footprint size, even with arbitrary weights on the other admissible triples.

### Implication for an actual construction, not for arbitrary four-way decompositions

For the canonical single orbit take S=span over F_p of {1,(λ−1)⁻¹}. It has size p or p² in odd characteristic according as λ is or is not in F_p, and size 4 in the binary case. The common-vector construction extracts (e₀+σe₁)⊗L and leaves at most one product correction at each *other* codeword. More precisely the two mandatory fourth vectors are e₀+σe₁ and σ(e₀+σe₁); subtracting the matching weighted L from the unchanged fourth-vector coefficients still leaves one product at each remaining codeword. With all n−2|S| positions budgeted as individual terms, the target n−|S| requires brank(L)≤|S|. The theorem precludes this entire completion certificate for degree [K:F_p]>2, even if one optimizes the padding and coefficients. It does **not** exclude saving extra ranks by grouping other codewords, using several independent common vectors, introducing arbitrary integer lifts, or taking an unrelated border degeneration of the full four-way tensor. In particular the general positive-sign CP onset is not settled.


[Exact support diagnostic](check-fusion.py) checks finite rectangles, signed propagation graphs and the binomial coefficient identities; it does not search all decompositions.

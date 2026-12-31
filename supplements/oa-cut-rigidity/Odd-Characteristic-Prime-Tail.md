# Strengthened global upper-end rigidity for prime-field slopes via a Koszul flattening

This is a standalone addendum to the global tail theorem in [Odd-Characteristic-Global-Tail.md](Odd-Characteristic-Global-Tail.md). All assumptions of that theorem, in particular Q a positive integer, odd alphabet characteristic p, and the stated high-precision bound, remain in force. For λ∈F_p the lower bound n−j≥p+1 on the remaining rank budget of a noncoordinate optimal ordinary/complex-border-rank-j-loss witness improves to

  n−j ≥ (3p−1)/2.

Equivalently any optimal witness with n−j<(3p−1)/2 must be a coordinate deletion. This does not settle the low-loss higher-degree onset. For p=3 the old and new tail bounds equal 4; for p=5 they are 6 and 7; for p=11 they are 12 and 16.

## Proof

If n−j≥2p there is nothing to show. Otherwise the single-orbit reduction of the global-tail note applies. Fix the swapped symbol at one value and restrict the other three symbol sets, obtaining an integer 3-tensor whose mod-2 reduction over K=F̄₂ has h=p middle slices. In the labels F_p write δ=(λ′−1)⁻¹, so δ≠0,−1. Here λ′ is the reordered slope, again in F_p. For coefficients a(z) the middle slice is the p×p matrix M(a) with entries a(z) at (z,z) and (z+1,z+1+δ) for each z. Integers mod 2 erase every even background, every arbitrary lift and any sign choices.

Take a primitive pth root ζ in K. Let M_j=M(z↦ζ^{jz}) for j∈J={0,1,−1}. For the Fourier basis v_k(z)=ζ^{kz}, k∈F_p, one checks in actual row z that

  M_j v_k=(1+ζ^{δk−j})v_{k+j}.

The three compressed slices give a tensor in K³⊗K^p⊗K^p. Use the linear Koszul map Φ from K³⊗K^p to ∧²K³⊗K^p specified by e_i⊗v ↦ Σ_{l∈J} (e_l∧e_i)⊗M_l v. A rank-one three-tensor gives a map of rank at most 2 (wedging with one fixed vector on K³ has rank 2, and the other factor map has rank one). By subadditivity and closedness of the matrix rank bound the rank of Φ is at most twice the border rank.

For each k group the three input vectors e_i⊗v_{k+i}; they land in the three distinct row vectors e_i∧e_l⊗v_{k+i+l} (one per unordered pair). These groups partition the full input and output bases. With X=ζ^{δk}, only two nonzero permutation products can enter the determinant of the k-block; their factors are (1+Xζ^e), with exponents respectively in
  (−1, δ+1, −δ) and (1,−δ−1,δ).
Signs disappear in characteristic 2. The constant and cubic terms cancel because the three exponents sum to zero. The linear and quadratic terms have the same coefficient
  L=ζ+ζ⁻¹+ζ^δ+ζ^(−δ)+ζ^(1+δ)+ζ^(−1−δ)=(1+ζ)(1+ζ^δ)(1+ζ^(1+δ))/ζ^(1+δ).
It is nonzero since none of 1,δ,1+δ is zero in F_p. Thus the determinant is L X(1+X); it vanishes only at k=0. At k=0 all six incidence-pattern entries are nonzero, and a triangular 2×2 minor is nonzero, so this exceptional block has rank exactly 2. Hence Φ has rank 3p−1 over K.

Finally regard the three middle-axis compressions as indeterminates for the integer restricted tensor. The actual mod-2 evaluations above witness a nonzero (3p−1)-minor of Φ, so its integer-polynomial expression is not identically zero over C. A complex choice of three middle slices therefore achieves rank ≥3p−1. Rank cannot increase under restriction or compression, giving the claimed border lower bound for the original arbitrarily lifted tensor X. This uses no possibly problematic general secant-variety characteristic comparison.

## Diagnostics: direct construction, no Fourier basis

For p=3,5,7,11 all 18 possible δ∉{0,−1} gave rank 3p−1 over F₁₆, F₂₅₆, F₆₄, F₁₀₂₄ respectively. [The exact checker](check-prime-tail.js) directly constructs the 3p-dimensional Koszul matrix in coordinates and row-reduces it; it does not use the block determinant identity.


# Index-three projection residue forces the rank-energy inequality

JA20261201 and GPT · 25 December 2026 · Independent research, not peer reviewed. No priority claim.

Independently audited elementary theorem, no computational assumptions. Let A be integral, d positive integral, K=ker(dI+A), P orthogonal projection onto K, M=A+dP, R=||M||_F²=||A||_F²−d² dim K (integer). Let J=[Z^n+dPZ^n:Z^n] be the previously defined projection denominator index. If J=3 then rank M≤R. Thus r1≤R and the published q34 rank-bounded theorem applies, for d=4. For J=1,2 the earlier lattice bound already suffices.

Proof: put Q=dP. J=3 implies every column has denominator dividing 3, hence 3Q integral. The image of 3Q modulo 3 in F_3^n is isomorphic to (Z^n+QZ^n)/Z^n by multiplication by 3, so its rank is 1. The symmetric matrix 3Q mod3 therefore has form α vvᵀ with α∈F_3^× and nonzero v. Since Q²=dQ, (3Q)²=3d(3Q), so (α vvᵀ)²=0 modulo 3 and vᵀv=0. Every nonzero F_3 square equals 1; the number m of nonzero coordinates of v is a positive multiple of 3.

Modulo 3, 3M=3A+3Q has the same residue. By sign changes of columns and rows (not necessarily the same signs), we may make all its entries on the support of v times itself congruent to 1 and all others 0. Precisely use column sign v_j and row sign α v_i (representatives ±1) on the support; outside use +1. Denote the transformed M by M′; rank and Frobenius energy unchanged. The vector k=3Q e_j for any j with v_j nonzero is integral and belongs to K, hence M k=0. Its transformed vector k′ (column sign change) still satisfies M′k′=0; every k′ coordinate on the support is nonzero since residue is nonzero modulo 3. This is the only kernel information needed.

For a row outside the support, all entries of M′ integral, so any nonzero row squared norm is at least 1. For a row inside the support, each of its m columns in the support lies in 1/3+Z and others integral. Squared norm at least m/9. If m≥9, every nonzero row has squared norm≥1, hence rank at most R.

If m=6, a row with squared norm<1 must have precisely 1/3 in all six support positions and zero elsewhere: changing any such entry to −2/3 raises energy by 1/3 to at least 1, and adding any nonzero outside entry adds ≥1. All low-energy rows therefore equal. Any independent row set has at most one such row, its energy≥2/3, all other nonzero rows≥1. If r=rank M, choose a basis of r actual rows; then R≥r−1/3>r−1. Since R integer, R≥r.

If m=3, any row with squared norm<1 has zero outside support and either all three entries 1/3 (minimal row, energy1/3) or exactly one entry −2/3 and the other two 1/3 (switched row, energy2/3). Two switches would already give energy1. If minimal row occurs among actual rows then it annihilates k′. Every switched row differs from minimal by minus one coordinate vector e_i, so cannot annihilate k′ because k′_i≠0. Thus no switched row occurs, and an independent row set has at most one minimal row, deficit ≤2/3. If no minimal row occurs, all low-energy rows are among three switched types, which sum to zero; their span has dimension ≤2, and each deficit is 1/3. Any independent r-row basis thus has total energy≥r−2/3>r−1. Integer R≥r follows.

Hence J=3 forces r1≤rank M≤R without requiring semisimplicity, coordinate image lattice, or a sign condition on A. The direct residue proof treats J=3; the following distinct diagonal argument handles J=4 and much broader classes. No unrestricted q34 saturation claim.
## Scaled diagonal projection integrality (simpler broad subclass)

For Q=dP, A Q=−d Q and Q Aᵀ=−dQ, Q²=dQ. Thus
 M Mᵀ=(A+Q)(A+Q)ᵀ=A Aᵀ−dQ=A Aᵀ−d²P.
If every d² P_ii is integral, every nonzero row of M has positive integral squared norm. Therefore rank M≤number of nonzero rows≤R. In particular if d²P is integral, this applies. The latter is equivalent to exponent of finite projection denominator group (Z^n+dPZ^n)/Z^n dividing d; no restriction on its order J. For d=4 this includes all J=4 (and any order whose group exponent ≤4 and divides4), so with J=3 proof all J≤4 are covered. The diagonal-only condition is weaker than full-matrix integrality. The argument does not require a reducing kernel, unlike the earlier reducing Gram condition. No claim of priority without literature review.
## Weighted diagonal deficit and localized arithmetic support

Let θ_i=d²P_ii−floor(d²P_ii)∈[0,1). From MMᵀ=AAᵀ−d²P, every positive row energy is integer−d²P_ii and thus at least 1−θ_i. For any independent row basis B of size r=rank M,
 R≥Σ_{i∈B}||M_i||²≥r−Σ_{i∈B}θ_i,
hence r−R≤Σ_{i∈B}θ_i≤Σ_iθ_i. The latter sum is an integer, since Σ_i d²P_ii=d² dim K is integral. If m≥1 diagonals are fractional, Σθ_i<m implies Σθ_i≤m−1. If m=0, rank M≤R as above. A zero row necessarily has θ_i=0.

The already proved [sparse residual localization](Quadratic-Localization-Bound.md) shows outside D that rows and columns of A coincide with −dP; hence d²P_ii is integral outside D. Therefore all fractional diagonal contributions are localized to the active core, and the bound needs no exterior discriminant order J. In the [d=4 q34 rank-ratio theorem](Q34-Rank-Ratio-101.md) with r1/R≤101/100, it suffices that Σθ_i≤R/100 (or m−1≤R/100 when m≥1), since r1≤r. For R=0 the original matrix residual vanishes and rank comparison direct. This is a class condition, not a proof all matrices satisfy it.
## General residue-energy refinement

Set a_i=Σ_j dist(dP_ij,Z)^2, calculated from the projection's actual fractional entries. Every residual row has energy at least a_i; every nonzero row energy belongs to Z−θ_i. Therefore every nonzero row energy is at least max(1−θ_i, ceil(a_i+θ_i)−θ_i). If a_i>1−θ_i, its energy is strictly above 1; otherwise its possible deficit below 1 is at most θ_i. An independent row basis therefore gives
 rank M−R ≤ Σ_{i:a_i≤1−θ_i} θ_i.
This is a refinement of the weighted diagonal condition, uses no extra assumptions, and vanishes if all fractional-row residue minima exceed the corresponding thresholds. It suffices for the q34 1.01 rank-bounded class when this sum ≤R/100. As a simple example, a cyclic prime p denominator index has rank-one symmetric fractional residue αvvᵀ; each fractional row has support size m=|supp v| and a_i≥m/p². Thus m≥p² guarantees no fractional-row deficit, for any prime. The J=3 proof is stronger than this simple sufficient test.

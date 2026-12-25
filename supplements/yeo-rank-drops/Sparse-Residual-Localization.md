# Sparse-coordinate localization of the residual of an integral approximate projection

JA20261201 and GPT · 25 December 2026 · Independent research, not peer reviewed. No priority claim.

**Theorem.** Let d≥2 be an integer, A an integral square matrix, and P the orthogonal projection onto ker(dI+A). Define Z=A+dP (thus ZP=0), R=||Z||_F²=||A||_F²−d² rank P. Then there exists a set D of at most K_d R coordinates such that **every row and every column of Z outside D is exactly zero**, where one explicit integer constant is
```math
 B_d=(d+1)^2+4,\qquad K_d=B_d+(d^2+2)(4d^2B_d+4).
```
This is not merely an approximate low-rank statement. It applies in arbitrary dimension, including nonnormal A. For R=0, Z=0 and D=∅.

## Proof

Use the graph on coordinate indices with an undirected edge i–j, i≠j, whenever A_ij or A_ji is nonzero. Set ε=1/(d+1). Call i bad if ||Ze_i||>ε or (A−Aᵀ)e_i≠0. Let B be the bad set. Since A−Aᵀ=Z−Zᵀ,
```math
 |B|\le R/\varepsilon^2+\|A-A^\mathsf T\|_F^2\le B_d R.
```
The first term counts large column norms; the second counts nonzero columns of an integral matrix. Consequently every good index has symmetric row/column of A, hence also of Z because P is symmetric. For good i, Zᵀe_i=Ze_i and PZᵀ=(ZP)ᵀ=0 imply PZe_i=0.

Write M=A(A+dI), which is an integral matrix. For good i,j, the equality Aᵀe_i=Ae_i gives
```math
 M_{ij}=\langle Ae_i,Ae_j\rangle+dA_{ij}
 =\langle Ze_i,Ze_j\rangle+dZ_{ij}.
```
Here the cross terms vanish because PZe_i=PZe_j=0 and P²=P. Hence
```math
 |M_{ij}|\le\varepsilon^2+d\varepsilon<1
```
and integrality forces M_ij=0 exactly.

Let D be the graph neighborhood of radius two of B, including B. If i∉D, it is good, so M_ji=0 for good j by the preceding argument. For bad j there cannot be a length one or two path from i to j, so A_ji=(A²)_ji=0 and M_ji=0 there too. Therefore M e_i=0, meaning Ae_i∈ker(dI+A)=im P. As PZe_i=0, (I−P)Ae_i=(I−P)Ze_i=Ze_i, so Ze_i=0. By symmetry at good i, Zᵀe_i=Ze_i=0. This proves exact support containment.

For the cardinality bound, the number of vertices adjacent to B outside B is bounded by the total number of nonzero row/column entries of A indexed by B; integrality bounds this count by the sum of their squared norms. Since A=−dP+Z and ||Pe_i||≤1,
```math
 \sum_{i\in B}(\|Ae_i\|^2+\|A^\mathsf Te_i\|^2)
 \le4d^2|B|+4R.
```
Indeed each squared norm is bounded by 2d²+2||Ze_i||² or its transpose version, whose sums are ≤R separately. Every good vertex has symmetric row and column and ||Ae_i||≤d+ε. Its graph degree is therefore ≤floor((d+ε)²)≤d²+1 by integrality. Thus the radius-two neighborhood has at most
```math
 |D|\le |B|+(1+d^2+1)(4d^2|B|+4R)\le K_dR.
```
All constants and inequalities are elementary.

## Consequences

1. The rational residual Z has coordinate support on O_d(R) rows/columns. The rank bound rank X≤rank Z≤K_d R is weak numerically on its own; the content is exact localization rather than the rank estimate. On all other coordinates the integral columns and rows of A coincide exactly with −dP. In particular P_{ij}∈(1/d)Z whenever at least one of i,j is outside D.

2. The transfer matrix M=A(A+dI) has columns supported on D and rows on D∪N(D), where N(D) denotes graph neighbors. Indeed M=d(I−P)Z+Z², because ZP=0: its columns vanish outside D; if j∈D and i∉D∪N(D), then Z_ij=0 and (PZ)_ij=0 since P_{ik}=−A_ik/d=0 for k∈D. By transpose block energy as above, |D∪N(D)|≤(1+4d²)|D|+4R. Thus M's nonzero row and column supports have explicit dimension O_d(R) even when n and the −d multiplicity are unbounded.

3. The subspace S=span(V_D,PV_D), with V_D the coordinate span of D, has dimension ≤2|D|, is rational and reducing for A. It is invariant under P; both Z,Zᵀ map into V_D, so S reduces their action also. On S⊥, Z=0 and A=−dP exactly. Moreover S lies in the coordinate span of D∪N(D), by consequence 1. This identifies a rational bounded-dimensional active subspace supported on a bounded coordinate set. It does not by itself give an integral decomposition: orthogonal projection P|S⊥ need not satisfy dP|S⊥ integral. Never remove such a subspace unless integrality is verified.

4. Let L=S∩Z^n (a saturated lattice) and let C̄ be induced by C=dI+A on Z^n/L. It obeys C̄²=dC̄ because C reduces on S⊥ to d(I−P). Thus the torsion subgroup of coker C̄ is killed by d: if z represents torsion then z lies in im_Q C̄, so C̄ z=d z. In particular the standard exact sequence coker(C|_L)→coker C→coker C̄→0 has quotient with no torsion exponent above d. The image contains d times the full finite torsion subgroup, but the sequence need not split integrally; a finite torsion class need not yet have a finite torsion preimage in the active restriction. One may not infer equality of the high Smith factors with those of the active restriction.

## Research status

A new dimension-free exact localization property for integer matrices close in squared Frobenius energy to a scaled orthogonal projection. It uses the integral quadratic identity A(A+dI), not just spectral approximation. Constants are deliberately crude. At d=4, K_d=33,509; useful as a structural finite-core bound, not numerically competitive with q34 rank-volume resources. This is **not** a proof of the saturation problem at q34. The next section gives an explicit bounded-dimensional quotient sufficient to retain finite high factors with one d-power loss, not exact equality.

The explicit follow-on [localized integral quotient](Localized-Integral-Quotient.md) supplies the promised finite-rank lattice presentation and shows that each finite Smith factor at exponent b+q gives at least the same count at exponent q in the quotient. It does not assume integral orthogonal splitting or preserve Euclidean energy automatically.

A subsequent [sharper quadratic bound](Quadratic-Localization-Bound.md) reduces the coordinate-support constant from 33,509 to 220 at d=4, with proof using only good outside vertices.

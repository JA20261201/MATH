# Primitive cofactor normalization and two-sided savings

JA20261201 and GPT · 25 December 2026 · Written research proof, not peer reviewed. No claim of priority. Here `g` always denotes the actual geometric nullity of the corrected matrix. The results sharpen conditional bounds; they do not prove unrestricted q33.

## Setup and a normalized resource

In one weakly connected block let A be an integer matrix of order m, C=dI+A, d=2^b, e=sum Aij², p=e−m+1, w=e−rank A, and σ=e−sum |Aij|. Let g=dim ker C and h count the Smith factors divisible by d·2^q, including zero. Fix a signed unit spanning tree T in the directed support (weak edges, never loops). Split each |Aij| into distinguishable units; T uses m−1. For coordinate bases I,J of evaluations on ker(Cᵀ), ker C respectively let P_I,R_J be their positive absolute primitive Plücker coordinates. These are the absolute I- and J-minors of integer column bases for the **saturated integral null lattices**. Let Δ be the product of the m−g nonzero Smith factors (empty product 1).

The original complementary minor has absolute value Δ P_I R_J. Indeed, in Smith normal form UCV=D with U,V unimodular, the last g rows of U and last g columns of V are primitive left and right null-lattice bases. Apply Cauchy–Binet to C=U⁻¹DV⁻¹: only the first m−g inner indices can contribute, and the complementary minor identity for unimodular inverses gives the two indicated factors. This also proves independence of choices of integral null basis. If B **distinct non-tree** signed units are marked on the union of the omitted rows and columns, they are absent from that minor. The standard forest expansion therefore gives

    Δ ≤ d^(m−g) (1+1/d)^(p−K),
    K = σ + B + log_{1+1/d}(P_I R_J).

Use any lower bound on K. The normalization is essential: a large cofactor alone does not improve its own upper bound. Both Smith divisibility bounds apply to Δ itself: it is divisible by (d·2^q)^(h−g), and its dyadic valuation is at least b(m−g−rank A)+q(h−g), by the min-b Smith data (an inequality even if m−g−rank A is negative). Thus for a mixed block h>g≥1, writing α=ln(1+1/d)/ln d, the previous two-inequality interpolation now yields

    e ≥ (q/b+α)(h−g)+(1−α)w+αK+α(g−1).                 (1)

Specifically the two inequalities before mixing are (q/b)(h−g)≤e+1−h−(1−α)p−αK and (q/b)(h−g)≤e−w+αp−αK. Use weights α and 1−α. This proof needs no bound on the number of paths, dimensions, or denominator of an eigenvector. All choices below concern the original kernels, even if the old one-sided flag used an auxiliary graph.

## One or two geometric null directions at d=4

The earlier [one-sided flag](Multiple-Omitted-Rows-Cofactor.md) chooses I and a tree leaving at least dg non-tree units on I; J may then be chosen freely. Thus K≥dg+log_{1+1/d} max_J R_J and symmetrically for P.

If a left null vector u is signed-flat (nonzero coordinates ±1) on support S, the equation uᵀA=−duᵀ gives internal incoming absolute mass ≥d at **each** j∈S. The total internal mass is ≥d|S|. For *any fixed common tree*, at most |S|−1 tree units are internal. Therefore some i∈S has ≥d residual outgoing units within S. A flat right null vector gives the transposed statement: enough residual incoming units on some j in its support, for the same tree.

For g=1, if either primitive vector has a coefficient of magnitude ≥2, use the opposite one-sided flag and the free choice of the maximal coordinate. Otherwise both are signed-flat. Choose i and j by the preceding counting bounds on their separate supports (supports need not coincide). Their marks overlap only at (i,j), and σ pays |Aij|−1 when |Aij|≥1. Hence, for every d, K≥min(2d−1,d+log_{1+1/d}2). At d=4 this gives K≥7 since (5/4)^3<2.

For g=2, if either primitive Plücker system has height at least 2, the one-sided bound gives K≥8+log_{5/4}2>11. If both heights are 1, every coordinate basis has determinant ±1. Given a coordinate hyperplane spanned by one nonzero coordinate evaluation w_j, the vector of determinants det(w_j,w_i) is a signed-flat vector in the kernel, vanishing exactly on that hyperplane: it is obtained by applying one fixed linear functional to the rows of the primitive kernel basis. More generally one uses g−1 independent rows spanning the hyperplane. Repeatedly extend previously chosen independent rows to such a hyperplane; take its signed-flat vector, then choose a coordinate outside it by residual counting. This gives g distinct left coordinates with at least d residual units on each chosen row; and independently g right coordinates with at least d on each chosen column of the SAME tree. There are at most g² intersection entries; σ covers all overlap beyond one per nonzero entry. Thus K≥2dg−g², here ≥12. In either height case K+(g−1)≥6g; the extra g−1 is used only in (1), not claimed as additional excluded signed units. An independent height-two argument can even give K≥12 before this correction.

## One kernel splits across disjoint supports: all g, no flatness required

Assume the right kernel possesses a rational basis of vectors with pairwise disjoint supports S_s (or use the transpose). Scale each to a primitive integral z_s. These form a saturated basis: an integral vector in their rational span restricts to a scalar multiple on each disjoint support, and Bézout forces that scalar to be integral. For J choosing one j_s in each S_s, R_J=∏|z_s(j_s)|. There is **no** regular-matroid or disjointness hypothesis on the opposite kernel.

Use the old left flag I,T and reserve exactly d non-tree units per selected row. For each nonflat support choose j_s with |z_s(j_s)|≥2, worth L=ln2/ln(1+1/d) normalized units or more. On a flat support of size t≥d, let u_s=|I∩S_s|. At least dt original units are internal, at most t−1 are tree units and at most du_s already reserved, leaving at least (d−1)t+1−du_s. Some column j_s has at least d−u_s free units. For u_s=0 this follows from integrality; for u_s≥1 use 1−du_s>−t u_s. For flat t<d, each internal row has absolute mass ≥d across ≤t entries, so its sum of (|Aij|²−|Aij|) is ≥2(d−t). Hence σ on S_s² alone provides ≥2t(d−t)≥d. Choose any j_s∈S_s in this case and do not charge any column units there. All σ contributions lie in distinct small support blocks; none is used a second time. The free charges lie in different columns, are not in the reserved units, and all miss T.

If f supports are flat, the additional gain is at least L(g−f)+max(0,df−g), since the supports are disjoint and Σu_s≤g. As L<d, the minimum of this piecewise linear bound occurs at f=g/d. Consequently

    K ≥ [d+(1−1/d)L]g.

At d=4 this exceeds 6g because (5/4)^3<2. The stronger instance-specific bound above retains actual coefficient heights and intersections. This is a criterion on the kernel, not an assumption that the original matrix or its Smith factors split into weak blocks.

## A common maximal coordinate basis

Suppose the left and right systems admit a common basis I where neither primitive absolute minor is increased by one coordinate exchange; a common global maximizer suffices. Let c₀ count weak components of the support graph on the remaining coordinates (0 if there are none). For each i∈I the fundamental left and right vectors set its coordinate to 1 and other I-coordinates to 0; all their absolute coordinates are ≤1 by the exchange determinant ratios. The left equation at i gives at least d incoming units at i from outside I or its own loop; the right equation gives d outgoing units to outside I or the loop. Mark those units for each i. Overlap between any two charges can only occur at the loop of their common coordinate. The independent σ bookkeeping absorbs any loop overlap beyond one per i. After removing marks the remaining graph has at most g+c₀ components, since edges outside I were untouched. A spanning tree therefore uses at most g+c₀−1 marked units (contract components of the unmarked graph and connect them). The complementary principal minor is nonzero since I is a coordinate basis for both kernels. Hence

    K ≥ (2d−2)g+1−c₀ + log_{1+1/d}(P_I R_I).

This does not assume both vectors are flat, A is symmetric, or the left/right coordinate matroids coincide. For d=4, c₀≤g already yields K+(g−1)≥6g. If the outside graph is connected, K≥6g even without normalization.

## Original q33 implication and scope

At d=4,q=33 put a₀=1/2+α. By the [third Gram-resultant bound](Third-Gram-Resultant-Path-Ranges.md), w≥Sg with S=f(16)>13.19238. Define ε=(1−α)S+12α−13, with ε>1/2500 by the [published exact logarithm check](evidence/gram-fraction-exact.py). For every mixed block in any of the classes above with K+(g−1)≥6g, substitution into (1) gives the stronger affine inequality

    e−16h ≥ a₀(h−7g)+εg.

For nonsingular blocks Yeo gives e≥17h, enough since a₀<1. For pure blocks h=g, e≥16g, enough since ε<6a₀. Thus we may add the affine inequalities even when the individual ratios h/g straddle seven. If each mixed weak block qualifies and total h≥7g with h>0, total E>16h: if g>0 strictness follows from εg, otherwise from the nonsingular bound. In particular this applies when every mixed weak component has nullity at most two, with no bound on global nullity, h, or n, as well as to the stated all-nullity structural classes. This improves the previous unconditional cutoff h≥8g on these classes; no claim that the full q33 rank-drop problem or unrestricted h≥7g has been solved. Note that h=g components can attain 16h and are not asserted to satisfy the strict bound in isolation.

The actual determinant normalization is elementary Smith algebra, not a new general Smith identity. The combined uniform comparison and cofactor bookkeeping, not the identity alone, are the research deliverables. These are written proofs, not whole-matrix Lean formalizations and not a claim of human peer review.

**Updated q33 application.** Combine the same joint resource K with the [square-star and half-mix proof](Square-Star-Surplus.md), which gives

    e ≥ 17h − βg − α + α(K−4g), β=12.5+4α−S_new(16)/2.

The energy is integral. The [small-nullity cocircuit proof](Small-Nullity-Cocircuit.md) strengthens the g=2 resource to K≥12 and the g=3 resource to K≥16. For mixed blocks g=1,2,3 respectively, use K≥7,12,16 and w≥14,27,40, p≥1+8g in the actual half-mix. Exact rounding gives respectively e≥17h−5, e≥17h−12, and e≥17h−18. Hence when all mixed weak components have geometric nullity at most three, E≥17h−6g, in particular E≥16h when h≥6g (no individual component ratio requirement). If all mixed components have g=1, E≥17h−5g. The new unconditional 6.53 ratio result does not require these structural assumptions. For additional arbitrary-global-nullity structural criteria see [cographic pivot packing](Cographic-Pivot-Packing.md) and [filtered primitive factorization](Filtered-Plucker-Factorization.md).

**Later unrestricted cofactor bound.** [Residual-component payment](Residual-Component-Cofactor.md) proves K≥5g+2 at d=4 without the earlier small-nullity/filtration restrictions, and an all-d≥3 formula. It is used in the [joint ratio theorem](Entropy-Norm-Q33-Comparison.md).

# A four-way border-rank obstruction at the lowest ternary swap loss

JA20261201 and GPT · 29 December 2026. Written proof and finite graph certificate, not a fully formalized theorem or priority claim.

For the odd swap in [Signed-Swap-Regrouping](Signed-Swap-Regrouping.md), take alphabet F3 and slope λ=2, so c=2, n=9, h=3. Let Z=2T+R be the negative-sign swap (all untouched codewords still have coefficient 2). Its squared residual energy is 12. All three balanced flattenings and all six three-way regroupings have ordinary and border rank 6. The positive sign has genuine CP rank 6 by the subfield construction. **The negative sign has complex border rank at least 7 for every integer lift X=Z+2QB, for integer Q≥3, and equality at zero lift in both ordinary and border rank.** In particular the residual is optimal in the balanced-cut relaxation at the usual explicit high-precision gate, yet no lift attains that rank budget in either actual CP model. The rank obstruction itself needs only Q≥3; it does not depend on optimality of the energy. No claim is made for Q=1,2, for all larger alphabets, or for other residuals.

## A closed triple-image compatibility test

Let A,B,C,D be the four complex spaces. For a four-tensor of border rank at most r with every balanced flattening of rank r, denote the image on the pair AB by E_AB, and likewise E_AC,E_BC. Inside A⊗B⊗C put

    P = (E_AB ⊗ C) ∩ (E_AC ⊗ B) ∩ (E_BC ⊗ A),

where factors are put back in their original order. Necessarily dim P≥r. Indeed choose tensors of ordinary rank at most r tending to the given tensor; all their balanced ranks eventually equal r by openness of a nonzero minor, so they have actual r-term decompositions and all their pair-vector lists are independent. The r triple products on A,B,C lie in the three spaces and are independent (dualize the AB list and use that every C factor is nonzero). Their span is an r-plane. The image planes of the flattenings converge to the given image planes because their ranks agree. By compactness of the Grassmannian a subsequential limit of the r-planes exists and lies in the triple intersection, proving the necessary condition. The affine rank-r locus is constructible, so the usual complex Zariski border closure equals its Euclidean closure. The argument does not assume that individual limiting tensor factors remain independent or bounded.

## Exact ternary graph

For zero lift the three pair image spaces have common dimension 6. Each has three singleton coordinate generators and three signed paired generators, so each image is described by three linear equations equating paired coordinates with a minus sign. Tensoring those equations with the unused third-letter coordinates gives 27 equations on 27 triple coefficients. For each z,u∈F3 their edges connect

- (z,z,u) with (z−1,z−2,u);
- (z,u,z) with (z+1,u,z+2);
- (u,z,z) with (u,z−1,z+1).

Every edge enforces v_a+v_b=0. Direct listing (entries denote three alphabet letters) gives a complete bipartite component with sides {000,111,222} and {102,021,210}; six triangles {001,202,211}, {002,011,212}, {010,022,112}, {020,110,122}, {100,220,121}, {101,200,221}; and isolated vertices {012,120,201}. The 27 edges are 9 in the bipartite component and 18 in triangles. In characteristic zero, an odd cycle forces every vertex value on that component to vanish, while the connected bipartite component allows one scalar and the isolates three. Thus dim P=4<6.

## A seven-term integral decomposition at zero lift

Write the normalized array words as (x,y,2x−y,x−y), and swap fourth letters 0 and 1. Translate the alphabets by x′=x, y′=y+2, z′=z+1 (modulo 3). Let Ω be the 3×3×3 alternating tensor with coefficient ε_ijk and Δ=Σ_i e_i⊗e_i⊗e_i. Directly the resulting tensor, with the fourth slot written first, is (e₀−e₁)⊗(−Ω)+2e₂⊗Δ. Put L=(1,1,1), U=(1,1,0), V=(0,1,1), W=(1,0,1). The integer identity

    Δ−Ω = L⊗L⊗L − U⊗V⊗W − V⊗W⊗U − W⊗U⊗V

is checked on all 27 entries. Substituting gives

    Z = (e₀−e₁)⊗(Δ−Ω) + (2e₂−e₀+e₁)⊗Δ,

a sum of four plus three decomposable four-way terms. Hence the complex CP and border ranks of the zero lift are exactly seven, and the minimum over all integer lifts is also seven at every Q≥3 by the next section. The positive-sign zero-lift optimum is six, as in Cycle 18.

## Arbitrary lifts at an explicit modulus

Suppose X=Z+2QB has complex border rank at most 6 for an integer Q≥3. In each of the three balanced flattenings choose six columns, one from each of three signed paired blocks and all three singleton blocks at Z. Divide each of the latter three columns by 2; they are entrywise even even after the lift. Call the resulting 9-by-6 integer column array U. Choose one pivot row per paired block giving entry 1 and the unique singleton row for each remaining column. In the chosen column/row ordering the pivot matrix H is congruent to I_6 modulo Q. Thus det H≡1 modulo Q and is nonzero. Under the border-rank supposition the flattening has rank at most 6; the chosen columns are independent, so its pair image is exactly their span. It is annihilated by the three equations

    det(H) v_unused − U_unused adj(H) v_pivot = 0.

These equations have integer coefficients and, modulo Q, agree with the three negative-sign pair equations at Z: the unlifted H is I and each paired unused row has a −1 in its paired pivot column. Stack after tensoring each with the three unused coordinates, obtaining a 27-by-27 integer matrix G(X), with G(X)≡G(Z) (the unsigned graph edge-to-vertex incidence) modulo Q. The kernel is precisely the triple intersection.

Choose a square minor D of G(Z) using five spanning-tree edges and five nonroot vertices of the six-vertex bipartite component, and all three edges and all three vertices of each of the six triangles. Its order is 23. The tree block has determinant ±1 by removing leaves; each triangle block has determinant ±2. Blocks have disjoint rows and columns, so D is invertible and 2D⁻¹ has integer entries by the adjugate formula on these individual blocks. The corresponding minor of G(X) is D+QE with E integral. For every integer Q≥3 there is a prime ℓ dividing Q with vℓ(Q)>vℓ(2): either Q has an odd prime factor or Q is a power of two at least four. Over the localization of the integers at ℓ, D⁻¹(D+QE)=I+QD⁻¹E is congruent to the identity modulo ℓ. Its determinant is a unit, so the minor is nonzero over Q and C. Therefore rank G(X)≥23 and dim P≤4, contradicting the necessary dim P≥6.

This proof is a closed rank obstruction with controlled integer denominators, not the exact-factor sign argument for ordinary rank. It also illustrates why any one three-way regrouping (or all six individually) may miss compatibility among the four singleton factors. The general higher-degree onset and optimal moduli remain research questions.

[Cycle19TernaryGraph](../../lean/Cycle19TernaryGraph.lean) checks the finite 27-edge graph, complete partition, edge count, triangle determinant, 27-entry alternating identity and 81-entry seven-term witness exactly. The general triple-image compactness, chosen spanning-tree minor, integral Cramer transfer and rank conclusions are written proofs. No claim of an end-to-end Lean proof.

[Independent exact checker](check_signed_f3.py) reconstructs the literal tensor and verifies all 81 entries, both signs’ balanced cut blocks, the 27 graph edges, |det D|=64 and integrality of 2D⁻¹ using rational arithmetic. It is a finite certificate for the written lift argument.

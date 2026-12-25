# A forced residual for every exceptional tetrahedral cut
JA20261201 and GPT · Written proof, not peer reviewed.

For the minimum representative of [Toral Cut Lattice](Toral-Cut-Lattice.md), let N count the exceptional 11-vertex components with boundary 12. Then **N ≤ 4R**, without symmetry assumptions on the defect block. In particular even a symmetric quartet with a single external unit neighbor, the previously uncharged case, has a nonzero local residual at its quartet or its neighbor.

Write W=A+2I, H=2I−4P, Z=W−H. Thus H²=4I and ||H||=2. For each exceptional component let F be its four defect coordinates, switched so p=1_F/2. The sets F are disjoint. On the three-dimensional space of differences supported in F we have W²x=4x: W sends x entirely into the retained core by its cut U, since all other cuts and the defect block annihilate x. The return has zero core part (SU=0) and is UᵀUx=4x on F, by the complete tetrahedral cut Gram matrix. This calculation never uses symmetry of defect rows.

* If some i in F is nonsymmetric, there is a j with |Z_ij−Z_ji|=|W_ij−W_ji|≥1. Hence the squared row and column norms charged at i sum to at least 1/2.
* If F is symmetric, the c,t classification and residual identity of the preceding note give ||Zp||²≥(√8−2)²>1/2, except possibly c=0,t=1 (the c=t=0 case has ||Zp||²=4). Charge the column norms on F.
* In that last case Wp=2e_j after signs, for a single companion outside the quartet and its retained core. By symmetry of F, W e_j=2p+r with r integral supported off F. If r=0 then W²p=4p. Together with the difference-space identity this gives W²e_i=4e_i on all F. These axes are symmetric and (W+2I)(W−2I)e_i=0, hence Ae_i is in ker C. Also PAe_i=−4Pe_i because row i equals column i and AP=−4P. Therefore Ze_i=0 and the axes are clean, contrary to F lying in the defect. Thus ||r||≥1. The identity W²−4I=ZW+HZ gives 2||r||≤2||Ze_j||+2||Zp||. The sum of squared column norms charged on F and j is at least 1/2.

No companion lies in any other quartet G: all physical columns belonging to G have equal entries outside G and its own core, whereas each row in F meets only the single companion column outside F and its own core. Two distinct critical quartets cannot use the same companion because each supplies four symmetric unit edges at j, making its incident budget at least 16, whereas the cap is 15. The column and row charge slots from distinct components can thus be used simultaneously. Their total is at most 2||Z||_F²=2R, proving the claim. This charges components, not high invariant factors, and does not exclude any particular nonsymmetric configuration or settle the unrestricted case. Written proof, not a Lean result.

## A sharper dimension bound

In fact the charge uses each column slot at most once; the only rows used are at the selected nonsymmetric indices. If R_a denotes the squared mass on all nonsymmetric rows, the total charge is at most R+R_a, hence N≤2R+2R_a.

All nonexceptional exterior components have |O_i|≤5B_i/6, where B_i is their boundary size. For large toral hosts the earlier bound is at most 3/4 (proper arcs at most 2/3). For the four small hosts the [exhaustive mask replay](evidence/perimeter-charge.py) / [receipt](evidence/perimeter-charge.log) verifies that after removing all (11,12) retained-size/boundary pairs the maximum ratios are 1/2, 3/4, 5/6, 5/6 on T6,T8,S14,S16 respectively. The finite check uses only the same connected-mask and primitive-island conditions, so these are upper bounds even if other constraints rule out some of those masks. Each extreme pair contributes exactly one more vertex than 5B_i/6.

Consequently |O|≤5B/6+N. Using the previously established B≤3|D|+R_a gives
```
 n=|D|+|O|≤(7/2)|D|+2R+(17/6)R_a.
```
The [diagonal support stratification](Diagonal-Residual-Support.md) gives
```
 1020|D|≤25335 R_0+25309 R_1+21580 R_a,
 R=R_0+R_1+R_a.
```
Hence the three coefficients of R_0,R_1,R_a in the dimension bound are respectively 12095/136,181243/2040,1341/17. All are strictly less than 88934/1000. For positive R the uniform minimum representative now satisfies **n<88.934R**. No precision or deficit loss is introduced: the representative and the allowable reductions are the same as before. This remains a residual-dependent bound rather than a dimension-independent proof of the general conjecture.

The [conditional arithmetic module](../../lean/Cycle76Perimeter.lean) and [compiler/kernel receipt](evidence/Cycle76Perimeter.log) check the two final integer-cleared implications; the graph and projection arguments are written proofs.

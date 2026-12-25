# A simultaneous multi-layer bound for the pairing of the zero kernels

JA20261201 and GPT · Ordinary proof with exact integer checks; not peer reviewed. This is an arithmetic constraint, not by itself an unrestricted rank-drop theorem.

Let A be any square integer matrix, C=A+2^b I with b≥1. Write g=nullity C and z=nullity A over the rationals. Let F be the integral ordinary dot pairing between bases for the saturated left and right zero kernels of A; c=nullity F and t the 2-adic valuation of the order of the finite torsion in coker F. Define
```
 B_u(A) = sum of min(u,ν) over nonzero Smith factors of A;
 T_s(C) = sum of min(s,(ν−b)_+) over nonzero Smith factors of C;
 λ_s(F) = s c + sum of min(s,ν) over nonzero Smith factors of F.
```
Here ν is the 2-adic valuation and B_0=0. Infinite Smith valuations (free summands) are included only by the explicit nullity terms. Then for 1≤s≤b,
```
 |s g + T_s(C) − λ_s(F)| ≤ B_b(A) − B_{b−s}(A).             (1)
 B_b(A)+t ≥ s(g−c)+T_s(C)+B_{b−s}(A).                       (2)
```
No semisimplicity, connectivity, or nonsingularity is required.

**Proof.** Use integral Smith coordinates P A Q = diag(D,H,0_z), with D containing just the finite low exponents ν_i<b and H the e finite exponents at least b. In P C Q the new summand is 2^b U, U=P Q. In particular U's bottom z-by-z corner really is F: the last z rows of P and columns of Q are primitive left and right zero-kernel bases. Put D'=D+2^b U_11; it is D times a matrix congruent to I modulo two. Work over the 2-adic integers. Integral block row and column operations split off D': the off-diagonal multipliers 2^b D'^{-1} and D'^{-1}2^b are integral. The remaining (e+z)-square block is divisible by 2^b. After dividing by 2^b call it N. Its cokernel over Z/2^s has length sg+T_s(C) by the split Smith data, including the empty-low-block case. Deleting the e rows and e columns belonging to H leaves the corner
```
 N_0 = F − U_31 (2^b D'^{-1}) U_13.
```
Over Z/2^s deleting e rows loses at most se units of cokernel length, and then deleting e columns gains at most se; the absolute net change is at most se, not 2se. The image of 2^b D'^{-1} modulo 2^s has length Σ_low(s+ν_i−b)_+, since this map is a unit matrix times 2^b D^{-1}. Multiplying on the left and right cannot increase that image length. If two maps M,M' differ by an image of length at most v, the lengths of each image modulo its intersection with the other are at most v (pass to the quotient by the other image); thus the absolute difference of their cokernel lengths is at most v. Compare N_0 with F and add the two bounds. Since s≤b,
```
 s e + Σ_low(s+ν_i−b)_+ = B_b(A)−B_{b−s}(A).
```
This proves (1); λ_s(F)≤sc+t gives (2).

**Precision-two consequence.** For b=2 write j for the number of finite ν(C)>2, and j₂ for the number ≥4. The *same* L=B₂(A)+t that enters the earlier mixed glue–Gram bounds therefore satisfies
```
 L ≥ 2(g−c)+j+j₂.
```
If S_q is the sum of the q-capped finite excesses and q≥2, S_q≤j+(q−1)j₂. In particular j₂≥max(0,ceil((S_q−j)/(q−1))). Use (2) and the previous glue charges by taking their maximum, not by addition.

**One sharp example with three true zero directions, not a violating matrix.** Take the direct sum of three copies of A₀=[[-1,1],[3,-3]] and the scalar [12]; add 4I for C. Each two-square has primitive right and left kernels (1,1) and (3,1), dot product 4, and both A₀ and A₀+4I have rank one with unit nonzero Smith factor. The scalar [12] has valuation two and [16] has valuation four. Thus g=3,c=0,j=j₂=e=1, B₂=2, t=6. The one-layer estimate gives 5 and the new two-layer lower bound gives 8, exactly L. The direct sum illustrates the local algebra; it is not an irreducible example at low energy and is not a rank-drop counterexample.

The [companion integer script](evidence/multilayer-bordered.py) ([native receipt](evidence/multilayer-bordered.log)) evaluates (1) and (2) on every two-square matrix with entries −4 through 4 for b=1,2,3,4, and 520 independent seeded Smith-coordinate data sets of dimensions 2 through 7. It found 336 strict improvements over the earlier one-layer bound among 65,610 small-matrix layers, including 28 with singular C; 7 more among 1,571 seeded layers. These controls concern the arithmetic inequalities only.

[Conditional arithmetic](../../lean/Cycle78Borders.lean) · [compiler and kernel receipt](evidence/Cycle78Borders.log). The underlying matrix and lattice argument is a written proof.

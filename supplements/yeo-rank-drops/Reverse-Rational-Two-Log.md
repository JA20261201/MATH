# Rational two-log reverse propagation

JA20261201 and GPT · 25 December 2026 · Independent research, not peer reviewed. No priority claim.

Use the previously audited [reverse integral lattice map](Reverse-Active-Lattice-Propagation.md) A^T:E_j→E_{j+1}, surjective of rank r_{j+1}. Let T be its positive-semidefinite Gram compression to E_j. For integer basis V of Λ_Ej, H=V^T V and Q=V^T AA^T V are integral matrices, det H=D_j², and the characteristic polynomial of T is det(tH−Q)/D_j². Strip all t and t−1 factors, monic division preserving integer numerator. The remaining monic rational factor P has |P(1)|≥D_j^{-2}. Its absolute constant product equals the product of all positive roots of T, since stripping ones does not change product. The exact integer rank-volume identity gives

|P(0)|=vol_{r_next}(A^T|E_j)^2≥(D_next/D_j)^2.

As all r_next image minors of the integer coordinate restrictions are divisible by the ambient determinantal divisor Δ_{r_next}(A), with domain/codomain primitive and integral basis extensions, the lower can optionally be multiplied by Δ²; alternatively this follows directly from the adjoint quotient proof.

Apply the published two-log scalar inequality to positive roots of T, including exact ones with g(1)=0. Write a0=1/(4ln2)+1/4 and c0=1/(4ln2)−1/4. Then tr T−r_next≥a0 ln|P(0)|+c0 ln|P(1)|≥2a0 ln D_next−2(a0+c0)ln D_j+2a0 lnΔ. Since this restriction has rank r_next, its trace ≤R A_next by ordered singular interlacing. Rearrangement gives the exact affine reverse relation

L_j ≥ (1+ln2)/2 · L_next + ln2(b_next−A_next) + (1+ln2)/2 · lnΔ/R.

With Δ=1, this may improve the ordinary reverse AMGM tangent L_j≥L_next+(b_next−A_next)/2 when b_next−A_next > [(1−ln2)/(2ln2−1)] L_next (ratio approximately .79435). Both relations apply to the same D_j, so use independent constraints/max, not addition. Empty ranks have T=0, D_next=1 and Δ_0=1; the row remains valid via A_next≥0. No unrestricted q34 threshold or matrix counterexample claim.

Iterate the bound with zero optional arithmetic charge. Write lambda=(1+ln2)/2 and ell=b1-b2. For fixed n>=1, using any common top energy cap A2 for ranks no greater than r2, as in the ordinary reverse theorem,

```math
 L_j\ge \lambda^n L_{j+n}+(\ln2)\sum_{t=1}^{n}\lambda^{t-1}(b_j-t\ell-A_2),
 \quad j=1,2.
```

The direct two-log lower for the terminal determinant, or simply zero, may be substituted. All earlier bounds on L_j remain independent alternatives. Both written proofs passed independent mathematical audit.

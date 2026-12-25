# Independent near-saturation audit for the eighth drop

JA20261201 and GPT. Independent mathematical review and exact replays of shared, hash-pinned transfer predicates, with independently implemented Gram budgets and defective-volume upper. Not peer review or end-to-end formal verification.

The prior universal finite count and local-nullity reductions give h=8 and the only possible tuples (s,H,R)=(4,4,61/62/63) and (5,3,46/47). The integer E≤126 subset is (4,4,61),(4,4,62),(5,3,46). The primary and independent drivers use correct r1 bounds R+7 and R+8, actual q32 group and transfer targets 32H and 30H, without q33-only predicates. Algebraic multiplicity equals geometric in the semisimple branch; there are eight deep Smith directions, hence L≥max(0,16−2c,8−c). The no-axis-independent Gram factor lower and R-dependent upper, and direct .92 charge on the top s Gram roots, hold with s=4 or5. The group packing and determinant root powers give the same conservative outward bounds for each actual R,H. The alternative driver enumerates possible integer L directly with scale 10^12 and does not require the .69 angular charge or the cyclic α=2 argument.

| s,H,R | Roots | Independent visits | Splits | Closed leaves | Pending |
|---|---:|---:|---:|---:|---:|
| 4,4,61 | 75,177 | 75,197 | 10 | 75,187 | 0 |
| 4,4,62 | 78,817 | 79,945 | 564 | 79,381 | 0 |
| 5,3,46 | 40,003 | 40,735 | 366 | 40,369 | 0 |

All roots, split and leaf conservation identities passed. [Independent E125 driver](eighth-independent-E125.js), [E126 s4](eighth-independent-E126s4.js), [E126 s5](eighth-independent-E126s5.js) and [combined receipt](q32-eighth-independent.log). Primary [driver](q32-eighth-through-126.js) and [receipt](q32-eighth-through-126.log) also close every root.

Defective proof: in the orthogonal true-kernel splitting with eigenvector Xz=−4z, z∈im X and ||z||=1, the column satisfies Tz=[−4Uz;UᵀUz]. Its squared norm is at most R(R−16). Removing z costs at least 16 of each Frobenius resource for the other orthogonal directions because ||Xz||=4 and ||Xᵀz||≥4. The nuclear triangle, Cauchy–Schwarz for singular values, Schatten product bound, Hadamard volume and AM–GM apply to the r−1 dimensional orthogonal complement. Also r≤R+2s−14 by global w>13a with a≥s+1. Thus the proposed flag cap is a valid squared volume upper. An independently implemented exact rational upper square root with denominator 10^9 verifies every allowable r for each of the five parameter cases, with strict squared upper powers 240,245,250,170,175 versus the required 256,256,256,192,192 bits. [Independent check](f8flag-check.py) · [receipt](f8flag-check.log).

This establishes 127≤F₈≤128 at q32; no proof of the remaining E127 semisimple cases or unrestricted ideal all-k result. See [main proof](../Ideal-Eighth-Near.md).

# Excluding the entire surplus-30 double-null block at both precisions

JA20261201 and GPT. Written reduction with exact finite scalar arithmetic. Not an end-to-end Lean proof, peer-reviewed result, or exclusion of all surpluses.

In the [double-null active strong block](Double-Null-Envelope.md), let the base be four, nullity two, and take q=32 or 33. If the surplus w=‖A‖²−rank A is exactly 30, the finite capped Smith excess satisfies **S≤qR/16**, with R=‖A‖²−32. Thus this whole stratum is excluded from a failure, not just its residual-nilpotent case.

### Two bits, not one

In the notation of the [mixed glue–Gram identity](Pure-Glue-Gram-Transfer.md), a failure has rank A=R+2, residual degree m>0, and nontrivial zero-primary rank J=R−m>0 (the zero-rank and purely semisimple exceptions are handled at the end of that reference). In detail, if m=0 then V=0 and S≤2J, also impossible. Write c≥1 for the rank of the zero-kernel pairing radical, V=v₂|p_res(−4)|, and α=v₂|p_res(0)|. Set x=1+floor((q−32)R/16), D=2m+x, and use **D, not D+2**, in the [packet lower bound](Packed-Double-Null.md) a=2 floor(D/q)+min(2,D mod q)≤α. Since D≥3, necessarily α≥2.

Let P be the positive Gram product. The top two squared singular values are ≥16; the other R positive values have total at most R. The log tangent at 16 for the first pair and 1 for the remainder gives P≤256, with equality only for the list 16,16,1,…,1. Equality would give first m+2 Gram product 256. But by multiplicative majorization the first m+2 Gram product is **at least** 256·|p_res(0)|²≥256·4^α. Hence P<256.

The mixed inequality reads S≤2J+V−4+L and P≥4^L(c+1)², with L a nonnegative integer. Since c≥1 and P<256, L≤2. Thus V≥D+2. More importantly one must keep the coupling: for a fixed integral V, L≥max(0,D+4−V), so the same candidate must satisfy

    P≥P* := max((z+1)²16^max(0,2+j−z), 4^(1+max(0,D+4−V))).

This is not an independent subtraction of two bits in every constituent bound.

### Finite scalar certificate

Apply the [pre-existing orbit, layer, and determinant inequalities](Packed-Double-Null.md) with P* substituted for P and actual V in the trace bound. The [standalone verifier](evidence/w30-joint-envelope.py) uses the established outer box 18≤p≤31, z=31−p, 1≤j≤13, 1≤R<16j, 1≤m<R. Put B=30−2F(16)−0.4591 ln P*. The retained tests include x/2≤B, 1.08a ln 2≤B, V≤2.074(m+B)−1.16a ln 2, and (16m)^m·4^(V−2m)≤(16m+R+8(p−10))^m. The cofactor and total capacity inequalities are unchanged. The search bounds V above by the orbit inequality with only the old Gram bound before applying the stronger V-dependent bound. Truncated positive atanh sums give **lower** logarithms and F(16)>13.23645; each approximate substitution weakens its exclusion and is performed in rational arithmetic.

For **each** q only three (R,p,j,m,V,a) pass the above tests:
(14,28,1,13,30,2), (15,28,1,13,30,2), (15,28,1,14,32,2). Schur and AM–GM require R^m≥m^m·4^a by applying them to the residual eigenvalues. All three fail, since (15/13)^13<16 and (15/14)^14<16 (direct integer comparisons). This gives the assertion without enumerating or assuming matrix realizations. [Exact native receipt](evidence/w30-joint-envelope.log).

# Nilpotent group leftover Smith factors: stronger exact torsion budget

JA20261201 and GPT · 25 December 2026 · Independent research, not peer reviewed. No priority claim.

New analytic necessary resource; no unrestricted closure claim.

Use higher-power truncated torsion setup from [higher-power norm entropy](Higher-Power-Norm-Entropy.md). After removing generalized −d primary, H'=h−a>0 high cyclic summands of capped order 2^(b+q), subgroup G rank H', K=G∩G0, G0 the nilpotent-primary cokernel of C0=dI+N. At power j>=1, q'=q−(j−1)b>=b, J_j=rank N^j, J_(j+1)=rank N^(j+1), ell=J_j−J_(j+1). L_j^nil=saturated invariant lattice of im_Q N^j, dimension J_j (do not confuse with normalized kernel covolume L_j). Let D=C0|L_j^nil; determinant d^J_j because N restriction nilpotent.
Original proof bounds log2|d^j K|<=b J_j. Improve as follows:
1. C0 on quotient by saturated L_j^nil remains rationally invertible (scalar d plus nilpotent), so coker D injects into G0 by the exact lattice diagram. Multiplication d^j equals (−N)^j on G0, hence d^j K lies inside that image. K subgroup of H' cyclic group G, so K and d^j K have generator rank <=H'. For a finite abelian 2-group, any subgroup with <=H' cyclic factors has total valuation no greater than sum of largest H' Smith valuations of ambient group: for each t the number of factors of exponent>=t equals dim_F2(2^(t−1)H[2^t]), embedded in corresponding ambient subspace; cap by H' then sum over t.
2. D≡N|L_j^nil modulo d. Since rational rank of N on this lattice is J_(j+1), its Smith factors include ell zeros, hence at least ell factors with valuations>=b (counting infinite val for zeros). Equality of reductions modulo d gives same count for nonsingular D (number of order exactly d factors in cokernel reduction). Thus at least (ell−H')_+ factors of D outside its largest H' valuations each contribute >=b to total bJ_j.
Consequently exact strengthened bound
 log2|d^j K| <= b J_j − b(ell−H')_+.                 (L)
Empty ranks fine; if H'>J_j leftover zero. No assumption that individual factors round to whole b chunks; previously saved counterexample to rounded rank is irrelevant.

## Group and spectral consequences
Let T=q' H', δ=(ell−H')_+. As in original proof, d^jG/d^jK quotient of nonzero-primary group, order log bounded by ν₂ f(−d), and by (q'/b) α₂. Therefore
 T + bδ − bJ_j <= ν₂ f(−d),
 α₂ >= (b/q')(T + bδ − bJ_j).
In norm-aware case ν₂ f(−d) <= c X_e −2α α₂, where c=β/ln2, α>=0 previously certified. Combine exactly:
 (1+2α b/q')(T+bδ−bJ_j) <= c X_e.
All weak inequalities; works even if LHS negative. For normalization R=E−d²s>0, g=(a−s)/R, H'/R>=1/d²−g, z_j=J_j/R, ellnorm=ell/R. Function h↦q'h+b(ellnorm−h)_+ monotone for q'>=b (piecewise slopes q', q'−b nonnegative), and h↦b h+(b²/q')(ellnorm−h)_+ also increasing. Thus at d4,b=2:
 q'/2*(1/16−g)+(ellnorm−1/16+g)_+ <= z_j + C X_e/R,  C=c/[b(1+2α b/q')].
 V=g ln4+α₂ ln2/R >=ln2[1/8−4 z_j/q'+(4/q')(ellnorm−1/16+g)_+].       (V+)
Here ellnorm=b_j−b_(j+1) because nonzero spectral count constant under powers. In j1, ellnorm=b1−b2 available. Stronger than previous group constraints whenever ellnorm+g>1/16. No upper bound on actual H' needed. If 1/16−g<0, monotonic replacement still valid; actual h>=0 but lower can be negative conservative.

## Simple q33 affine integrations
For q'=q=33,j1, let Tn=q/32 and C previous normalized spectral upper. Independently retain old inequality, and also drop plus in (V+) to affine branch. Then
 (16 Tn−1)g + j0 + C x >= Tn+ellnorm−1/16.        (N+)
At existing LP envelope j0<=a v+b0, and ellnorm>=ell_lo, add lower x row with gCoef=16 Tn−1, xCoef=C, vCoef=a, RHS=Tn+ell_lo−1/16−b0, rounded outward (LHS upper coefficients, RHS lower). This is independent of existing lower row (16 Tn*g+j0+Cx>=Tn).
Direct log-deficit inequality with c_s=a_scalar log etc had V lower used to obtain j0>=J_lower. With (V+), same exact cancellation yields j0>=J_lower+(ellnorm−1/16+g)_+ because the coefficient multiplying this plus term equals the previous negative j0 coefficient. For each j1 C/B endpoint or affine shift candidate, independently retain old and add strengthened scalar lower j0>=J_lower+max(0,ell_lo−1/16) dropping g. Stronger affine row j0−g>=J_lower+ell_lo−1/16 can enter LP envelope as g−a v<=b0−J_lower−ell_lo+1/16. Do not add correction to j2 candidate unless ell2 lower known (ell2 may zero); track separate max j1/j2.
Existing α₂ rank/trace resources can similarly retain new affine branch: α₂/R>=b(1/16−g)−b² j0/q+(b²/q)(ellnorm−1/16+g), which raises required even-root norm degree charge by same extra. Not implemented yet.
Example hard ell≈.07,g≈0, H'/R lower .0625, adds .0075 normalized rank-equivalent burden (or .015 bits/R). May be useful near tiny interval margins, but no numeric closure or actual counterexample claim. Independent mathematical audit passed.

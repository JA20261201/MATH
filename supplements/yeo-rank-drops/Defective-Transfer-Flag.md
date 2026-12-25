# Defective first-transfer codimension-one estimate, d=4

JA20261201 and GPT · Written proof and exact arithmetic certificate, independently reviewed, not peer reviewed.

Write A=[−4I,U;0,X] in the orthogonal splitting by its true shifted kernel; R=||U||²_F+||X||²_F. Assume defective −4, so X has real eigenvector z of norm one, Xz=−4z; z belongs to W=im X. Put r=dim W>0, W'=W∩z⊥, B=[U;X], Y=[U;4I+X], T=AᵀY restricted to W. The first unfiltered transfer on the residual domain is T X. Its rank-r volume is at most vol_r(T)·vol_r(X), with equality on the nonzero singular directions when T is injective on W. The established torsion transfer lower requires this product to be at least 2^(32H).

Exactly T=4[−U;Xᵀ]+[0;BᵀB] on W. On z, Tz=[−4Uz;UᵀUz] has squared norm at most ||Uz||²(16+||U||²_F)≤(R−16)R. Since ||Xz||=4 and ||Xᵀz||≥|⟨Xᵀz,z⟩|=4, both reduced Frobenius norms ||[−U;Xᵀ]|W′||_F and ||B|W′||_F are ≤√(R−16). By the nuclear norm's triangle inequality, Cauchy-Schwarz on its at most r−1 singular values, and Schatten product inequality ||Bᵀ(B|W′)||_*≤||B||_F||B|W′||_F, the remaining block has nuclear norm ≤4√((r−1)(R−16))+√(R(R−16)). Hadamard by subspaces and AM–GM on the remaining singular values give

vol_r(T)² ≤ R(R−16) [4√((R−16)/(r−1))+√(R(R−16))/(r−1)]^{2(r−1)}.

For r=1 use just R(R−16). Multiply by vol_r(X)² ≤ (R/r)^r if R≥16r, else 16[(R−16)/(r−1)]^(r−1); top σ₁(X)≥4. Global W>13a and a≥s+1 give r≤R+2s−14. In all five E≤127 surviving F8 parameter pairs the flag product upper is below 2^(64H), as checked by exact rational arithmetic for every allowed integer r. See [exact Fraction flag certificate](evidence/eighth-defective-flag.py) and [receipt](evidence/eighth-defective-flag.log); the comparison is independent of any semisimple branch tester. No Lean claim.

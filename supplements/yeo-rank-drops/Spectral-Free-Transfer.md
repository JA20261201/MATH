# A spectral-free transfer inequality for integer matrix rank saturation
**JA20261201 and GPT · Research note, 28 December 2026.** Starting baseline PR #1 head 203e3dcf. No claim of external priority, no remote edits, no end-to-end Lean check. Existing results to compare: [Mirsky saturation](Universal-Mirsky-Saturation.md) and [adjacent-power saturation](Universal-Adjacent-Power-Saturation.md). The [full Smith-spectrum result](Sharp-Prime-to-d-Torsion.md) is a separate companion with sharp torsion equality.

## General arithmetic statement
Let d≥3 and N≥2 be integers, A an integer n×n matrix, C=dI+A and E=||A||_F². Let h be the number of Smith diagonal entries divisible by N (zero counted). Write g=1/(d+1), H0=log(d+1)−g, η=1−g=d/(d+1), P=2H0−η=2log(d+1)−1−g, j=⌊P⌋, t=P−j. Put L_p=log(N/gcd(N,d^p)). Then
  (1−t)L_j+tL_{j+1} ≥ d² log(d+1) ⇒ E≥d²h.
In particular, d=2^b, N=2^{b+q}, q ≥ d² log₂(d+1)+b(P−1) suffices. A diagonal deletion attains energy d²k for actual rank loss k (k≤n, and when interpreting the usual integral-lift rank problem); this is not a formula for the smallest sufficient q. Since max(0,q−(p−1)b) ≥ q−(p−1)b, no positivity case for individual dyadic transfers is needed. General N is not required to be a power of, divisible by, or coprime to d. If one subsequently claims exact equality for every value of h itself in the unrestricted arithmetic count, take care that N∤d; this is automatic in the theorem's non-vacuous regime because N>d.

## Arithmetic transfer by a single minor
s=nullity C, H=h−s. In orthogonal coordinates based on ker C, A=[−dI,U;0,X], C=[0,Y] with Y=[U;dI+X]. R=||U||_F²+||X||_F²=E−d²s. If H=0 the claim is immediate. Suppose E<d²h, so 0≤R<d²H.

For p≥1, set M_p=Aᵀ A^p; its kernel is ker A^p because im A^p⊆im A and Aᵀ is injective on im A. The kernel of [z]↦[M_p z] from coker C to coker(M_p C) is killed by d^p: choose representative z−Cw in ker M_p, and A^p acts as (−d)^p on coker C. The finite N-high Smith summands contain (Z/N)^H; its d^p-torsion subgroup has order gcd(N,d^p)^H. Hence the torsion order of the integral target is ≥exp(H L_p). It divides every nonzero maximal-rank minor (Smith determinantal divisor). Pick just ONE nonzero maximal minor; its absolute determinant Δ_p is ≥exp(H L_p), including rank zero by the empty minor convention. No Cauchy–Binet volume identity is needed.

Set W=[−U;Xᵀ], T=UᵀU+XᵀX, B=[0;T]; then AᵀY=dW+B, ||W||_F²=tr T=R. Because A commutes with C, in these orthogonal coordinates M_p C has null kernel-columns and complement block (dW+B)X^p. Its rank r_p equals rank X^p: if v belongs to im X^p then Yv belongs both to im A (since CA^p=A^p C) and to im Y; Y injective and Aᵀ injective on im A. In particular r_{j+1}≤r_j. Orthogonal changes of coordinates are only for analysis, never for the integer transfer.

## QR frame inequalities instead of perturbation theory
A nonzero r×r minor of the target is the determinant of the composition of an r-column coordinate inclusion, orthogonal basis changes and projection onto the complement, X repeated p times, the factor dW+B, final orthogonal change and r-row coordinate projection. Orthogonal embedding, basis changes and projections are contractions. Carry an orthonormal r-frame through each factor by thin Gram–Schmidt of its image. Injectivity along each current span follows from the final nonzero determinant, so all new diagonals s_i=〈u_i,Fv_i〉 are positive. The product of triangular determinants is exactly the absolute determinant of the chosen minor (initial and final bases orthonormal, sign immaterial). Any contraction contributes log diagonal sum ≤0. This proves the following estimates without SVD, eigenvalue comparisons, exterior-power norm or principal angle lemmas.

For each X-stage, ∑log s_i ≤ -r + ∑s_i = -r + 〈X,S〉_F, where S=∑u_i v_iᵀ is a rank-r partial isometry. Represent 〈X,S〉 as 〈W,S'〉 by padding Sᵀ with zero top rows. S' is still a rank-r partial isometry. At the final stage use the tangent at d+1, ∑log s_i≤r[log(d+1)−1]+g〈dW+B,S〉. Bound 〈B,S〉≤R: bottom block of S has op norm ≤1, and T is a sum of row dyads of [U;X], so each quadratic form of this contraction is ≤the squared row norm. Denote S_{p,i} the p padded X tests and S_{p,*} the last partial isometry. Then
  log Δ_p ≤ r_p[H0−k_p]+〈W,Z_p〉+gR,
  k_p=p+η, Z_p=∑_{i=1}^p S_{p,i}+η S_{p,*}.
Check constants: H0−η=log(d+1)−1.

Let α=(1−t)k_j, β=t k_{j+1}, α+β=2H0. For any such tests S,S', their Frobenius pairing ≤min(r,r') by summing unit dyads of either factor against the other's contraction. Thus Z=(1−t)Z_j+t Z_{j+1} obeys
  ||Z||² ≤ r' (α+β)² + (r−r') α²,  r=r_j, r'=r_{j+1}.
Complete the square 〈W,Z〉≤H0 R+||Z||²/(4H0). Combining ranks in the two weighted volume upper bounds, the constants from r' cancel against r'(2H0)²/(4H0). For the other (r−r') terms the required inequality is
  α²/(4H0) ≤ (1−t)(k_j−H0).
For L=H0, k_j=2L−t, verify the exact identity
  4L(k_j−L)−(1−t)k_j²=t[4L(L−1)+(1−t)(4(L−1)+3+(1−t))]≥0.
Here L≥1 for d≥3: d+1≥4, log4>4/3, and g≤1/4. Empty frames contribute zero, and no singular value at zero is logged. The weighted log(Δ) upper bound is (H0+g)R=R log(d+1). Since Δ_p≥exp(H L_p), the theorem's hypothesis contradicts R<d² H.

## Comparison and verification status
Earlier analytic adjacent bound q_old=b⌊P⌋+ceil(d²log₂(d+1)). New real threshold improves by b(1−{P}); integer rounding may erase it. Exact elementary atanh series interval check gave d=4:42→40, 8:212→210, 16:1063→1061, 32:5191→5191, 64:24710→24706, 256:524737→524730, 1024:10487357→10487356. These are analytic sufficient thresholds only. SymPy checked the polynomial identities symbolically; atanh enclosure: y=(x−1)/(x+1), lower=2Σ_{k<24}y^{2k+1}/(2k+1), upper=lower+2y^{49}/[49(1−y²)]. Compute log(d+1)=b log 2+log(1+1/d) exactly enclosed. No Lean binary or mathlib cache on the attached cloud environment in this turn; no completed Lean claim. Main formalization interfaces now: Smith-determinantal divisor/cokernel transfer (existing group lemmas partially cover), thin QR of a single determinant, Frobenius pairing of orthonormal-frame contractions, adjacent weighted polynomial certificate. No formal Mirsky/minmax/dilation proof is needed for this endpoint, although Mirsky is a separate theorem.

Correction on optimality: the slope 1 of the simpler tangent v=1 is sharp only in that local linearization, not as a global q optimum. The improved weighted threshold is a sufficient criterion, not necessarily sharp. This is a related, simpler proof, not a claim that Ky Fan, QR or Smith theory is new.
## Further weighted rank-gap stability

Keep the nonnegative term in the completed-square calculation instead of discarding it. Write γ=(1−t)(k_j−H0)−(1−t)^2 k_j^2/(4H0), and Δr=r_j−r_{j+1}. Then γ≥0 and the proof gives

```
(h−s)[(1−t)L_j+tL_{j+1}] + γ Δr ≤ ln(d+1)(E−d²s).
```

In fact a nonnegative squared Frobenius distance H0||W−Z/(2H0)||² may be included on the left for the test matrix Z constructed above. For 0<t<1, γ>0. This distinguishes a rank drop between two powers from the uniform saturation cutoff. The same transfer works for the complete finite Smith torsion group as in the companion note: replace (h−s)L_p by the sum of ln(t_i/gcd(t_i,d^p)) over finite invariant factors. These are written consequences, not end-to-end Lean results. The numerical threshold comparisons above are only against the previous convenient closed formula, not the best thresholds in the repository (some use sharper finite or asymptotic arguments).


## 28 December formalization follow-up

The [Cycle 14 algebraic bridges](../../Cycle14-Formalization.md) now prove the sharp continuous adjacent-power scalar certificate, including its iff threshold and a quantitative baseline, in Lean 4.37.1. The Smith transfer and QR inequalities remain written.

The [nonadjacent two-power extension](Two-Exponent-QR-Transfer.md) proves a stronger sufficient criterion and sharp continuous gain for a specified modulus family; its scalar gate is kernel-checked.

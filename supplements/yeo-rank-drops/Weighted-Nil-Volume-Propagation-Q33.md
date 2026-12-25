# Weighted two-power nil-volume coupling for q33

JA20261201 and GPT · 25 December 2026 · Independent research, not peer reviewed. No priority claim.

This is a new exact affine necessary resource, no global threshold claim by itself. Setup and active Gram N1/N2 cancellation in [active rational Gram nil deficit](Active-Rational-Gram-Nil-Deficit.md). Notation b=b1, ell=b1−b2≥0, j=j0, v=v0, A0=1−η, Huni=(b/2)ln(A0/b), δraw=raw U1−req1, λ0=(ln vol X)/R, Htop2=top-r2 singular log volume of X divided by R. L1,L2 are primitive kernel lattice log covolumes/R. Existing raw rank1 transfer gives λ0≥Huni−δraw+L1 without dropping the actual lattice penalty; reverse lattice gives L1≥L2−Htop2.

From N1 and q33 norm-aware strict counterexample row (old 928/850/107), with c=1.55,C=4.04,
 L1≥L_N=[(c/850)(107(1−16g)−78j)−(1−b)]/C.             (A)
Independent stronger version uses A_N=c/(C*Cstar), Cstar=2.0761, Γ=642/275,T=963/400, from already certified α=1.38,β=1.439:
 L_N=A_N[(T−Cstar)(1−16g)−(Γ−Cstar)j]−(1−b)/C.        (A′)
Exact Cstar ln2 > β verified by ln2>.69314. Any one version valid; intersect, not double count.

For any t∈[0,1], convex combine L1≥L_N with L1≥L2−Htop2 and substitute in raw:
 λ0+t Htop2≥Huni−δraw+(1−t)L_N+t L2.                  (B)

Partition the positive squared singular values of X into top (b−j)R, middle (j−ell)R, bottom ell R; total normalized energy A0, bottom jR energy ≤v by minimum principle on the actual nil active input M. The top r2 group comprises first two because r2/rank X determined by ell. Thus 2(λ0+t Htop2) equals the log sum by groups with weights (1+t,1+t,1). For arbitrary α>0,k>α, tangent ln x≤ln(1/a)−1+a x at x=1/a, applied groupwise to each normalized squared singular value with a=(α,k,(1+t)k), gives upper
  (1+t)[α A0+(k−α)v−b(1+ln α)−j ln(k/α)]
      +ell[t(1+ln k)−ln(1+t)].                         (C)
Indeed total energy coefficients are ((1+t)α,(1+t)k,(1+t)k), so bottom j budget yields exactly the indicated upper; no need common eigenvectors. Empty groups contribute zero. This applies equally for t=1 and 0. At t=1 an independent version may omit L_N entirely if desired.

Combining (B),(C) yields exact affine row in g,j,v at fixed outer coordinates. Write L_N=p0+pg*g+pj*j, p0 etc from A or A′. Choose any valid L2_lower≥0 (0 sufficient, or direct weighted reverse lower). Then
 ag*g+aj*j+av*v ≤ rhs,
 ag=2(1−t)pg,
 aj=2(1−t)pj+(1+t)ln(k/α),
 av=−(1+t)(k−α),
 rhs=(1+t)[α A0−b(1+lnα)]+ell[t(1+ln k)−ln(1+t)]−2Huni+2δraw−2(1−t)p0−2tL2_lower.
If aj≥0 substitute independent jlower=(107(1−16g)+850v)/928 for old coefficients, or ((T−Cstar)(1−16g)+Cstar v)/Γ for stronger version; lower j weakens the inequality. If aj≤0, substitute valid scalar envelope j≤aa v+bb to weaken; or omit that row. For interval boxes only substitute when sign proven; round ag,av downward and RHS upward on nonnegative g,v. All angles/energies eliminated, no new dimension. Use a few rational anchors e.g. t=1/4, α=4/5, k=28/25 or 1,1.25 etc. The prior scalar entropy envelope can be retained independently.

The inequalities have passed independent algebraic and interval-sign audit. They are reusable necessary conditions, not a proof of the full q33 domain.

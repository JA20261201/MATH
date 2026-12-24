# Strengthened norm–rank tangent resources

JA20261201 and GPT · 25 December 2026 (UTC+8) · Independent research · Unreviewed, no priority claim.

Independently reviewed written ordinary-mathematics lemma; no new threshold or checker claim. Use d=4 normalized resources in the [completed q35 proof](Rank-Entropy-FM-Q35.md), but any q_j=q−2(j−1)≥2. Assume E≤16h and h>a; H'=h−a>0. R=E−16s>0, g=(a−s)/R, z=J_j/R=j0−(b1−b_j), A0=1−η, v=nil-primary Frobenius energy/R, x,y even/odd residual squared eigenvalue energy/R, M_e=m_e/R, M_o=m_o/R. Then M=M_e+M_o=b_j−g−z≥0, S=x+y≤A0−16g−v. Let α₂=ν₂ f(0), residual norm valuation; [existing higher-power group](Higher-Power-Norm-Entropy.md) gives α₂/R≥1/8−2g−4z/q_j. Odd factors have norm valuation zero and M_o≤y.

For every t>0, apply the pointwise tangent ln u≤u/t+ln t−1 to u=|λ|² over all residual roots. Product formula gives 2α₂ ln2/R ≤ sum ln|λ|²/R ≤ S/t+M(ln t−1). This remains valid if M=0: then S=0, α₂=0, and both sides zero. Multiply by t and use S upper and α₂ lower:
[16+t(ln t−1)−4t ln2]g+v ≤ A0+t(ln t−1)b_j−t ln2/4+[t(1−ln t)+8t ln2/q_j] z.
At t=1 exactly old rank-norm row. For 1≤t≤3/2, z coefficient positive, so these may be included in existing lower-envelope LP/FM where j0 is replaced by its upper envelope. Unlike old linear log tangent, choosing t near actual average S/M tightens norm charge.

## Even-only version retaining x as LP variable

Write L=t(ln t−1), t∈[1,3/2], hence −1≤L<0 and 1+L≥0. Apply the same pointwise tangent only to even residual roots:
2tα₂ ln2/R ≤ x+L M_e.
Since M_e=M−M_o≥M−y and L<0, this is ≤x+L(M−y). Substitute y≤A0−16g−v−x:
2tα₂ ln2/R ≤ (1+L)x+15L g+L v+L b_j−L z−L A0.
Thus a new lower-x resource is
(1+L)x+(15L+4t ln2)g+L v ≥ t ln2/4+L(A0−b_j)+(L−8t ln2/q_j)z.
For t>1, x coefficient is strictly positive, may cross-multiply against upper-x rows and eliminate as in current FM. z coefficient on RHS is negative, so larger j0 weakens the row as required. At t=1 it collapses to old rank-norm row.

This remains valid with the **adjusted** x'=x−(p0/r)z0 used by the [exceptional-orbit trace LP](Exceptional-Orbit-Trace.md), where p0=.012, r=.665, z0 normalized degree of g0(λ)=λ²−2λ+2. The actual roots of g0 have squared modulus2. Their individual unused tangent slack (after multiplying by t) is 2+t(ln t−1−ln2). On [1,3/2] this decreases since derivative ln(t/2)<0, and stays ≥2+(3/2)(ln(.75)−1)>.05>p0/r. Indeed ln(4/3)≤1/3−1/18+1/81<.3 by alternating series, so last expression >.05. Hence 2tα₂ ln2/R≤x'+L M_e after charging this slack for every exceptional root. The weakened energy x'+y≤A0−16g−v is valid as well. Repeat same derivation using x' throughout; all signs preserved. No false universal trace claim or assumption of orthogonal primary decomposition.

These affine families may improve q34 feasibility relaxation without an additional outer subdivision variable or entropy double charge. At one exploratory numerical sample b1≈1.15017, g=0, j0≈.70712, v≈.47613, A0≈.99963, x≈.42284, M≈.44305, all-root energy cap≈.52350, the best all-root tangent improves linear norm cost by only about .007; alone unlikely to close the q34 gap. This is a new necessary resource, not a saturated q34 proof.

Exact rational comparison of the exceptional-orbit slack: `Fraction(1,3)-Fraction(1,18)+Fraction(1,81)<Fraction(3,10)` and `Fraction(1,20)>Fraction(12,1000)/Fraction(665,1000)`. Both were evaluated exactly. The inequalities are available without a finite parameter search; they are necessary resources, not proof of q34 saturation.

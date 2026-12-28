# Exact parameter lattice of the matched-third six-product arc

Written polynomial result, 28 December 2026. This characterizes the particular arc in [Matched Third Loss: Exact Four](Matched-Third-Loss-Exact-Four.md), not the global minimum correction height or all six-product tensors. No Lean or priority claim.

Write \(D=d^2-d+1\) and \(N=1+d^3=(d+1)D\). For the six-product rational arc \(X(s)\) of that note, \(d\ge2,s\ne0\), put \(R_0=1\) on the four zero-based cells \(\{1,5,43,76\}\), zero elsewhere, and \(B_0=1\) on \(\{12,45,53,60\}\). The [independently expanded integer polynomial checker](new-evidence/check_arc_parameter_lattice.js) verifies
\[
X(s)=dT+R_0+d^2B_0+(sd/D)P(d,s)
\]
for a tensor of integer bivariate polynomials P (29 nonzero entries), \(P_2=D,\ P_{44}=d(d-1)\); P vanishes at the eight R0 and B0 cells and at eight original support cells. The same two balanced minors are \(d^4,d^7\) identically in s, proving exact ordinary and border rank six away from s=0.

**Fixed residual lattice.** For \(X(s)=dT+R_0+dQB\) with integer B, necessary and sufficient conditions are \(Q\mid d\) and \(s\in QD\,\mathbb Z\setminus\{0\}\), even if s is initially complex. The protected B0 entries first force \(Q\mid d\). Cell 2 forces \(s/Q\) integral, and cell 44 forces \(D\mid s/Q\) since \(\gcd(D,d(d-1))=1\). Conversely every such parameter yields \(B=(d/Q)B_0+(s/(QD))P\) integral. The smallest positive matched parameter is \(dD\), rather than the earlier sufficient \(d^3N\).

**Best energy inside the arc, with arbitrary residual.** For any d,Q≥2, the exact minimum energy among integral points of this fixed arc, allowing any residual, is
\[
4+4d^2\,\operatorname{dist}(d,Q\mathbb Z)^2.
\]
The four protected R0 cells cost at least one each, and each of the four protected B0 cells costs at least \(d^2\operatorname{dist}(d,Q\mathbb Z)^2\). At \(s=QD\), the remaining arc correction is a multiple of dQ in every cell; the eight lower bounds are attained simultaneously by choosing centered representatives at the protected sites. This proves the arc-restricted equality. It says nothing about other possible arc families: indeed [new CRT laws](Mixed-Precision-CRT-and-Contact-Inequality.md) can give smaller global costs in nondividing cases.

The checked 81 polynomial divisions, vanishing cells and the two all-parameter minors are exact over the integers, not sampled parameter tests. This is a refinement of the earlier proof, not a replacement for its Lean evidence.

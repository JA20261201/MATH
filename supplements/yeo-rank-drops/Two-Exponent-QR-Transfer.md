# Two-exponent QR certificates beyond adjacent powers

**JA20261201 and GPT · 28 December 2026. Research extension of [Spectral-Free-Transfer.md](Spectral-Free-Transfer.md).** This note refines a sufficient condition for saturation. The upstream QR frame and Smith-transfer estimates, their application below, the infinite-family construction, and the comparison to the adjacent criterion are written mathematics; the scalar gate and optimization identities are separately verified in Lean. No claim of an optimal matrix cutoff, of priority, or of an end-to-end Lean proof.

## Transfer theorem

Fix integers $`d\ge3`$, $`N\ge2`$, and an integral matrix $`A\in\mathbb Z^{n\times n}`$. Let $`C=dI+A`$, $`s=\dim_{\mathbb R}\ker C`$, $`h`$ count positive Smith entries divisible by $`N`$ **plus the zeros**, $`H=h-s`$, and $`R=\|A\|_F^2-d^2s`$. Let
```math
g=1/(d+1),\quad L=\ln(d+1)-g,\quad \eta=1-g,\quad P=2L-\eta,\quad
D_p=\ln (N/\gcd(N,d^p)).
```
Choose integers $`1\le a<P<b`$. Set $`m=b-a`$, $`v=P-a`$, $`t=v/m`$. The gate is
```math
(a+\eta)^2\ \ge\ m v.
```
Equality is permitted. In the splitting and notation of the preceding QR proof, let $`r_p=\mathrm{rank} X^p`$; then
```math
 H[(1-t)D_a+tD_b]+(r_a-r_b)\gamma_m\ \le\ \ln(d+1)\,R,
\qquad \gamma_m=(1-t)(L-mt)-\frac{(1-t)^2(2L-mt)^2}{4L}\ge0.
```
If the interpolated $`D`$ meets or exceeds $`d^2\ln(d+1)`$, it follows that $`\|A\|_F^2\ge d^2 h`$. In the usual rank-lift optimization this is a saturation criterion by matching coordinate deletions; it need not be the least modulus that suffices.

**Derivation.** The arithmetic transfer and the one-minor QR upper bound in the parent note apply at every integer $`p\ge1`$, not only adjacent integers. Apply them at $`a,b`$. Their ranks are ordered because $`\mathrm{rank} X^b\le\mathrm{rank} X^a`$. With $`k_p=p+\eta`$, $`\alpha=(1-t)k_a`$, $`\beta=tk_b`$, one has $`\alpha+\beta=2L`$. The same partial-isometry pairing yields the upper bound $`r_b(2L)^2+(r_a-r_b)\alpha^2`$ on the squared test norm. Completing the square leaves the scalar remainder
```math
(1-t)r_a(L-k_a)+tr_b(L-k_b)+
\frac{r_b(2L)^2+(r_a-r_b)\alpha^2}{4L}
=-(r_a-r_b)\gamma_m.
```
This argument needs neither an estimate of the individual singular values nor an assumption about intermediate ranks. Since $`0<t<1`$, the factorization
```math
4L\gamma_m=t(1-t)[(2L-mt)^2-m^2t]
```
proves that the displayed gate is necessary and sufficient **for the sign of this scalar remainder coefficient**. This is not a necessary condition for matrix saturation. All finite Smith factors can alternatively be retained, by summing the individual log quotients as in the companion sharp-torsion note. No such generalization is needed for the examples.

## Improvement over the adjacent-power criterion

Set $`j=\lfloor P\rfloor`$, $`u=P-j`$. The sequence $`D_p`$ is discretely convex: in prime valuations its nonconstant terms are $`\max(\nu_\ell(N)-p\nu_\ell(d),0)\ln\ell`$. Its linear interpolant is convex; any admissible integer chord across $`P`$ lies above or on the adjacent interpolation. For the structured family $`N=d^j C_0`$, $`(C_0,d)=1`$, the adjacent interpolation is exactly $`\ln C_0`$. As $`a<P<b`$ implies $`a\le j<b`$, the new logarithmic gain is exactly
```math
G=(j-a)(1-v/m)\ln d.
```

**Concrete strict separation.** Take $`d=4`$, $`N=16\cdot3\cdot5^{15}=1464843750000`$, $`a=1,b=3`$. Here $`P=2\ln5-6/5\in(2,2.02)`$, $`.50<t<.51`$ and $`a+\eta=1.8`$, so $`(a+\eta)^2=3.24>4t`$. The adjacent $`(2,3)`$ interpolation gives $`\ln(3\cdot5^{15})<16\ln5`$. The new interpolation adds $`(1-t)\ln4`$, which exceeds $`\ln(5/3)`$: $`(1-t)\ln4>0.49(1.38)`$, whereas $`\ln(5/3)<1.61-1.09=0.52`$. These inequalities follow from $`1.60<\ln5<1.61`$, $`\ln4>1.38`$, $`\ln3>1.09`$. To verify them with rational arithmetic, for $`x=3,4,5`$ take $`z=(x-1)/(x+1)`$ and use $`2\sum_{k<8} z^{2k+1}/(2k+1)`$ as a lower bound for $`\ln x`$; the omitted positive remainder is at most $`2z^{17}/[17(1-z^2)]`$.

## Sharp leading gain within this two-power certificate on that family

At the continuous kink the gain in units of $`\ln d`$ is bounded by $`v(1-v/m)`$, because $`j-a=v-u`$. The gate and $`a+\eta=2L-v>0`$ imply $`m\le(2L-v)^2/v`$. Hence
```math
 v(1-v/m)\le v-\frac{v^3}{(2L-v)^2}\le L/2,
 \qquad
 L/2-v+\frac{v^3}{(2L-v)^2}
 =\frac{L(2L-3v)^2}{2(2L-v)^2}.
```
Equality for this continuous comparison occurs precisely for $`v=2L/3, m=8L/3`$, where $`t=1/4`$ and the gate is tight. For integer powers the leading coefficient is attained for **every sufficiently large integer $`d`$**: take
```math
 a=\lfloor P-2L/3\rfloor,\quad v=P-a,\quad
 m=\lfloor(2L-v)^2/v\rfloor,\quad b=a+m.
```
Here $`a\ge1`$, $`v=2L/3+O(1)`$, $`m=8L/3+O(1)>v`$, and the gate holds. Thus $`v/m=1/4+O(1/L)`$ and $`G=(L/2+O(1))\ln d`$. In particular the best possible coefficient of $`(\ln d)^2`$ is $`1/2`$ in this certificate family on $`N=d^j C_0`$. This is the logarithmic gain, not a reduction of the leading $`d^2\ln(d+1)`$ threshold.

For actual integer moduli exhibiting the strict separation as $`d\to\infty`$, let $`T=d^2\ln(d+1)`$ and choose the coprime integer $`C_0=d\lceil\exp(T-G)/d\rceil+1`$. Then $`T-G<\ln C_0\le T-G+(d+1)\exp(-T+G)`$; the error tends to zero. The nonadjacent criterion therefore succeeds and the adjacent one fails by $`G-o(1)`$. Other historical, non-QR or matrix-specific arguments may certify the same instance; this is a separation of the **two named sufficient tests**, not a lower bound against all methods.

**Verification boundary.** [Cycle14.QRChord](../../lean/Cycle14QRChord.lean) verifies the exact gap factor, equivalence of the gate to nonnegativity in the interior, rank-weighted remainder identity and sign, continuous gain identity/upper bound, and optimizing continuous pair. [Cycle14.QRCore](../../lean/Cycle14QRCore.lean) separately proves the adjacent scalar certificate and its sharp uniform threshold. The QR/Smith inputs, actual finite-parameter log bounds, convexity and integer rounding are not claimed as Lean-tested here.

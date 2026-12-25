# Projection-angle leverage: nested determinant resources strengthen graph-normalized transfer

JA20261201 and GPT · 25 December 2026 · Independent research, not peer reviewed. No priority claim.

Independently audited ordinary-mathematics self-consistency resource. It bounds the actual U energy on im X^j by the angle deficit in an independent nested determinant inequality. It strictly improves the previously available graph-normalized bound at a rounded diagnostic, not merely the older raw bound. No full q34 theorem.

## 1. Exact projection volume and trace leverage

Use K=ker C, V=K⊥, A=[−dI,U;0,X], R=||U||²+||X||², η=||U||²/R, A0=1−η, W_i=im X^i, b_i=rank X^i/R, Q=orthogonal projection onto Z1=ker X inside V, E=Z1^⊥. For t≥1 let E_t=(I−Q)W_t and let L_t be orthogonal projection from W_t⊖(W_t∩Z1) onto E_t. It is invertible between those spaces (rank b_{t+1}R), contraction, and
```math
 \mathrm{vol}(X|W_t)=\mathrm{vol}(X|E_t)\mathrm{vol}(L_t).
```
Indeed X kills Z1 and X|E_t injective; the omitted kernel of X|W_t is exactly W_t∩Z1. Define the nonnegative angle loss a_t=−ln vol(L_t)/R (zero-rank empty volume=1). Restriction interlacing then gives
```math
 \frac1R\ln\mathrm{vol}(X|W_t)\le H^{top}_{t+1}-a_t, \tag{1}
```
where Htop_i is any upper bound on normalized log-product of the largest r_i global singulars of X, e.g. ordered group AMGM from the simultaneous quota note. For t=0 projection is identity on active E and a_0=0.

If singular values of L_t are s_i∈(0,1], and ell_{t+1}=b_t−b_{t+1}, then
```math
 \frac{\mathrm{tr}(Q P_{W_t})}{R}
 =\ell_{t+1}+\frac1R\sum_i(1-s_i^2)
 \le\ell_{t+1}+2a_t. \tag{2}
```
This follows from orthogonal basis of intersection and active complement, and 1−s²≤−ln s². The trace is a nonnegative projection overlap, not necessarily the intersection dimension.

## 2. Upper a_t from independent nested transfer

The audited all-power nested determinant restoration (including exact identity in joint quota note) states
```math
 \mathrm{req}_j\le U_j-L_1+(b_1-b_j)\ln d+(j-1)\eta_0/(2d^2)
 -\frac{j b_j}{2}\ln(A_0/b_j)
 +\sum_{i=0}^{j-1}\ln\mathrm{vol}(X|W_i)/R,
```
where U_j any valid raw graph-normalized upper, L1=ln D1/R, η0=||U|Z1||²/R (actual; earlier proof permits it instead of η). Choose j=t+1, apply (1) to its final restored factor, and any valid upper H_i on other restored factors (e.g. joint nil or top-group AMGM independently). This yields
```math
 \boxed{a_t\le C_t:=U_{t+1}-L_1+(b_1-b_{t+1})\ln d+t\eta_0/(2d^2)
 -\frac{(t+1)b_{t+1}}2\ln(A_0/b_{t+1})
 +\sum_{i=0}^{t-1}H_i+H^{top}_{t+1}-\mathrm{req}_{t+1}.} \tag{3}
```
If C_t<0 immediate contradiction. Otherwise (3) is an upper on the actual angle; no new variable or extra loss added to the nested inequality. For t=1, H_0 is global X volume cap from all ordered groups, Htop_2 top r2 group cap. The standard bound is exact at dimension zero via empty conventions; in practice positive r_{t+1} for this logarithmic formula.

## 3. Skew entropy controls U0 leverage

Let U0=U|Z1, U_E=U|E, η_E=η−η0, p0=rank U0/R. If p0=0 then U0=0 and use direct U_E cap; otherwise η0>0, a=η0/p0, and the exact skew entropy gives Δ=2L1−p0 ln(p0/η0)≥0 and Σ ln x_i≥−2L1R for positive squared singulars x_i of U0 (count p0R). Their mean is a. Normalize weights q_i=x_i/(η0R), uniform p_i=1/(p0R). Then KL(p||q)=−Σ ln(x_i/a)/(p0R)≤Δ/p0. Pinsker, or first group indices by q_i≥p_i and use Bernoulli Pinsker, gives
```math
 \frac1R\sum_i(x_i-a)_+
 =a p_0\,\mathrm{TV}(p,q)\le a\sqrt{p_0\Delta/2}. \tag{4}
```
In an orthonormal eigenbasis of U0ᵀU0 on Z1, use QP_{W_t}Q between 0 and I. The squared energy of U0 composed with P_{W_t} equals tr(U0ᵀU0 QP_{W_t}Q), bounded by a times its trace plus Σ(x_i−a)_+ (zero singulars included trivially). Equations (2)-(4) give
```math
 \frac{\|U_0 QP_{W_t}\|^2}{R}\le
 c_t:=\min(\eta_0,a(\ell_{t+1}+2C_t)+a\sqrt{p_0\Delta/2}). \tag{5}
```
The full restriction U P_{W_t}=U0 QP_{W_t}+U_E(I−Q)P_{W_t} has Frobenius norm at most the sum of the two norms, and the latter summand norm≤sqrt(η_E R). Therefore
```math
 \boxed{\eta_{W_t}:=\|U|W_t\|^2/R\le
 \widehat\eta_t:=\min(\eta,(\sqrt{c_t}+\sqrt{\eta_E})^2).} \tag{6}
```
For every j≥t, W_j⊂W_t, so the same bound holds on W_j. No claim that the two summands are orthogonal on W_t; triangle is safe.

## 4. Feed restricted energy back into graph-normalized stack

For W_j invariant, write T=AᵀY|W_j with Y=[U;dI+X] and U_W=U|W_j. Orthogonal output splitting K⊕Z1⊕E gives
```math
 T=\begin{pmatrix}-dU_W\\U_0^\mathsf T U_W\\B\end{pmatrix},
 \quad B=X^\mathsf T(dI+X)|W_j+U_E^\mathsf T U_W.
```
The first two blocks together are isometric to $`\sqrt{d^2I+U_0 U_0^\mathsf T}\,U_W`$. Thus T is an isometry times the graph output scale diag( sqrt(I+U0 U0ᵀ/d^2), I_E) applied to the orthogonal stack [dU_W; B]. The graph determinant cost is ≤η0R/(2d^2) by full positive singular product of this scale, since every singular value≥1 and the actual exterior rank may be smaller. This is exactly the earlier graph-normalized transfer proof.

If $`\widehat w`$ is any valid upper for η_{W_j}, then B nuclear ≤R sqrt(b_j) S with
```math
 S=\sqrt{A_0[d^2+(2d\tau+A_*)/b_j]}+\sqrt{\eta_E\widehat w/b_j},
```
τ=tr X/R and A_* any valid bound on ||X|W_j||²/R, default A0. When available, A_*=A_{j+1}=A0 u_{j+1} is valid by rank(X|W_j)=r_{j+1} and restriction interlacing. The other orthogonal block d U_W squared energy≤d² ŵ R. Apply known scalar stack inequality (proof in split-U transfer note) with arbitrary fixed L>0 and normalized L0=L/√b_j. Add raw X^j determinant baseline. New graph-normalized upper is
```math
 \boxed{U_j^{graph}(\widehat w)=
 b_j[\ln L+S/L-1+ e d^2\widehat w/(2L^2)-(j+1)\ln b_j/2+j\ln A_0/2]
 +\eta_0/(2d^2).} \tag{7}
```
For fixed L this upper is nondecreasing in w and A_*, since sqrt and linear terms have positive coefficients. Thus substitute (6) safely and take min with existing graph/raw uppers. Obtain (3) first with any known prior valid upper, and feed the resulting cap into (7). Re-evaluate (3) if desired. Every iteration uses a previously proved upper, so there is no circular assumption or extrapolation. Can retain these equations as simultaneous necessary constraints or use finite monotone tightening. Do not add two graph bounds or repeat the angle penalty for the same volume in a single determinant product.

## 5. Earlier rounded coherent point diagnostic

Rational diagnostic (not an actual matrix): b1=1.098279,b2=1.071667,b3=1.047987,η=.051107,η0=.050288,τ=.211231,L1=.015091,p0=.074319,v0=.511935,j0=.743409,u2=.988967,u3=.978155, E0=A0−v0 as allowed chosen group split. Top group volume bounds H0≈−.104727281, Htop2≈−.092313705. Use d=4,j=2,t=1, A_*=A0 for both old and new graph U2 to avoid additional tightening. Prior graph U2(η)≈1.430570685 ⇒ (3) C1≈.001002576. Equations (5),(6) give cap≈.023792875 and η_W1 upper≈.033440547 <η=.051107. W2⊂W1, so (7) with w from (6) gives U2new≈1.410754700, leading C1new≈−.018813409 <0, impossible. This strictly improves the graph U2 bound at this point (not a redundant raw alternative). The same rounded point was already excluded by the previous graph U1, so this does not claim a novel remaining matrix/parameter exclusion. It demonstrates a quantitatively large new necessary resource suitable for closing other portions of the relaxation. The exact interval diagnostic follows.


Exact hosted BigInt replay [exact source](evidence/q34-projection-angle-leverage-diagnostic.js) and [receipt](evidence/q34-projection-angle-leverage-diagnostic.json) PASS at scale 10^9. H0∈[−.104727290,−.104727269], Htop2∈[−.092313713,−.092313694]. Prior graph U2(η)∈[1.430570571,1.430570787], old angle C1∈[.001002404,.001002729] positive. Use its outward upper .001002729 in (5). Skew Δ∈[.001152985,.001152988], positive singular deviation cap∈[.004429038,.004429092], c1≤.023793114, etaW1≤.033440832 (strict energy reduction≥.017666168). Use outward upper etaW1 in graph U2 recalculation, valid since W2⊂W1. New graph U2∈[1.410754922,1.410755169], improvement≥.019815402; new angle C1≤−.018812889, strict contradiction. Both graph evaluations use A_*=A0 and the same η0 graph prefactor, not the optional A3 improvement. This exact strengthening is quantitatively nonredundant compared with prior graph upper on the same U2 factor. The specific rounded point was already excluded by separate graph U1; it is a diagnostic and not a new full-domain theorem.

Exact native and hosted V8 agree; source SHA-256 2561ee7ac61463f9b3d34c56a6a69b8e7d149c218201d9e9559ee49ea7954919. The [affine reformulation](Affine-Projection-Angle-Leverage.md) uses the same actual inner variables with no nonlinear division by p0 and no new outer coordinates. No general q34 proof or Lean claim.

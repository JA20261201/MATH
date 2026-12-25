# Doubled first-power discriminant with simultaneous singular-group energy allocation

JA20261201 and GPT · 25 December 2026 · Independent research, not peer reviewed. No priority claim.

Independently audited ordinary-mathematics necessary resource. It excludes an explicit rounded q34 relaxation point; it does not exclude all q34 matrices.

## 1. Orthogonal active-domain split and block determinant

Use K=ker(dI+A), P orthogonal projection to K, V=K⊥, A=[−dI,U;0,X], M=A+dP=[0,U;0,X]. R=||M||²>0, η=||U||²/R, r1=rank X, U0=U|ker X, k0=rank U0, p0=k0/R, η0=||U0||²/R≤η. Then ker M=K⊕(ker X∩ker U0), rank M=r1+k0. Let E=(ker X)⊥ inside V and T=(ker X)⊖(ker X∩ker U0), so E⊕T is exactly the orthogonal active domain of M. Write U_E=U|E, X_E=X|E. The image of T is G=im U0⊂K. In an orthogonal output basis splitting G and im M⊖G, M|T⊕E is block triangular; G-diagonal block is U0|T, and the other block is projection of [U_E;X_E] to im M⊖G. Therefore
```math
 \mathrm{vol}(M)\le \mathrm{vol}(U_0)\,
 \mathrm{vol}\begin{pmatrix}U_E\\X_E\end{pmatrix}. \tag{1}
```
Both blocks have full indicated rank k0 and r1; projection cannot increase volume. If k0=0, the U0 volume is empty product 1, eta0=0 (zero rank), and T absent. If r1=0, the other block absent. The orthogonal decomposition of V gives ||U_E||²=(η−η0)R.

Let x_1≥…≥x_{r1}>0 be squared positive singular values of X. Partition their descending order into any groups with normalized counts n_g (positive count divided by R) and normalized energies E_g, Σ n_g=b1=r1/R, Σ E_g=1−η. In particular one may use the groups of the earlier audited resource, with nonzero-root count m and nil ranks at multiple powers. The eigenvalues of X_E^T X_E+U_E^T U_E exceed or equal those of X_E^T X_E at the same sorted positions (PSD addition), with total increases (η−η0)R. Thus their group energies are E_g+δ_g with δ_g≥0, Σδ_g=η−η0.

AMGM of squared singular values of each block and group gives
```math
 \frac2R\ln\mathrm{vol}(M)
 \le p_0\ln(\eta_0/p_0)+\sum_g n_g\ln((E_g+\delta_g)/n_g). \tag{2}
```
A zero-count term is omitted; in particular p0=0 implies eta0=0 and no artificial extra group. Positive p0 implies eta0>0. All positive E_g hold because X groups contain only nonzero squared singulars.

## 2. Use the doubled integral kernel-volume lower bound

Let I_D=|dD_K|=[Z^n+dP Z^n:Z^n], L1=ln D1/R. The independently audited strengthened first-power lattice proof gives
```math
 \mathrm{vol}(M)\ge I_D^{-1/2},
 \qquad
 \ln I_D/R\le 2L_1+2p_0\ln d+\eta_0/d^2,
 \qquad p_0\ln(p_0/\eta_0)\le2L_1. \tag{3}
```
For completeness the first inequality uses W=ker M=K⊕W0 orthogonal. On W, A=−dP exactly, so orthogonal primitive-lattice glue H_W injects into D_K[d] (dPz integral) and D_W0 (projection pairs integrally). Thus detΛ_W²≥detΛ_K²/|D_K[d]|=I_D. Image lattice M Z^n lies in superlattice index I_D, so its covolume≥1/I_D. Exact rank-volume identity yields vol(M)≥detΛ_W/I_D≥I_D^−1/2. The other inequalities are the prior gluing and skew-volume bounds, retaining actual eta0 instead of its upper eta. For p0=0, the skew inequality is vacuous.

Combining (2),(3),
```math
 \boxed{\frac{\ln I_D}{R}\ge
 p_0\ln(p_0/\eta_0)+\sum_g n_g\ln(n_g/(E_g+\delta_g)),
 \quad\eta_0+\sum_g\delta_g=\eta.} \tag{4}
```
This is stronger than the earlier rank-only AMGM and uses the factor two from the exact kernel lower. It is a separate lower bound on the same I_D; do not add it to other common-discriminant bounds.

### Universal water-filling lower

Minimize the RHS in (4) over allocations eta0≥0, δ_g≥0, sum eta. Equivalently maximize the negative logarithmic sum. Include the extra group count p0 with base energy zero if p0>0, along with all existing positive groups. The final energy y_g=max(E_g,n_g θ) with θ≥0 chosen so Σ(y_g−E_g)=η; the extra group final energy is p0 θ with base0. This follows by concavity of the sum of n_g ln y_g: at every uncapped group derivative n_g/y_g has common value 1/θ, and a base-pinned group has derivative no larger; weighted tangent inequality proves global optimum. For eta=0 and p0>0 impossible, since U0 nonzero would require positive energy. For eta=0,p0=0, no allocation and base energies used. This is a finite exact water filling, obtainable by sorting base means E_g/n_g. Ignoring shared skew lower eta0≥p0 exp(−2L1/p0) only weakens this lower bound; if retaining it, impose this as an additional floor on eta0 and water-fill the others.

### Affine dual usable in exact LP/FM

For every α_0>0 on extra group and α_g>0 on original groups, set a=max_g α_g together with α_0 if p0>0. Applying n ln(y/n)≤α y−n(1+ln α) to (2) gives
```math
 \boxed{\frac{\ln I_D}{R}\ge
 p_0(1+\ln\alpha_0)+\sum_g n_g(1+\ln\alpha_g)
 -\sum_g\alpha_g E_g-a\eta.} \tag{5}
```
For p0=0 ignore its term and multiplier. All coefficients on energies are explicit; no nonlinear allocation variable necessary. This dual is the supporting-tangent form of water filling and may be used with rational multipliers. In particular define C=Σ_g[n_g(1+lnα_g)−α_g E_g] and β=2ln d−1−ln α0. From (3),(5), replacing eta0 by eta,
```math
 2L_1\ge C-\beta p_0-(a+d^{-2})\eta. \tag{6}
```
If β≥0, use p0≤(2L1+ηρ)/(1+lnρ) from skew tangent, ρ>e^{-1}, to eliminate p0:
```math
 L_1\ge
 \frac{C-\eta(a+d^{-2}+\beta\rho/(1+\ln\rho))}
 {2+2\beta/(1+\ln\rho)}. \tag{7}
```
If β<0 simply dropping its nonnegative p0 contribution yields a safe weaker bound. Take max with zero and all previous D1 lower bounds, not sum.

### Keep shared eta0 when extra group tangent differs

Let a'=max over original groups α_g only. Instead of replacing all increments by a eta, keep exact rank-group allocation in upper (2). This gives
```math
 2L_1\ge C-\beta p_0-a'\eta + (a'-\alpha_0-d^{-2})\eta_0. \tag{8}
```
For c=a'−α0−d^−2≥0, skew gives η0≥p0 exp(−2L1/p0) for p0>0. For any t≥0, exponential tangent yields η0≥e^{−t}[(1+t)p0−2L1], also valid p0=0 (negative RHS). Thus
```math
 (2+2c e^{-t})L_1\ge C-a'\eta +[-\beta+c e^{-t}(1+t)]p_0. \tag{9}
```
If p0 coefficient nonnegative, drop it; if negative, substitute the standard skew upper tangent on p0 with the sign reversed. If c<0, simply substitute η0≤η into (8). These are optional stronger linear resource families using the same shared eta0; no unproved extra entropy penalty.

## 3. Rounded coherent q34 diagnostic and strict exclusion

An earlier rational exact-quotas point used denominator 10^6: b1=1.117421,b2=1.075409,b3=1.045990,η=.048738,v0=.506717,j0=.744826,u2=.985256,u3=.972023,p0=.078619,L1=.018941. The global singular group counts from those variables are n=(m=.372595,z3=.673395,b2−b3=.029419,b1−b2=.042012), with E0=A0−v0=.444545,E1=A0u3−E0=.480103543026,E2=A0(u2−u3)=.012588050046,E3=A0(1−u2)=.014025406928. This E0 is a chosen allowed special case (not a general equality). Add extra group count p0=.078619 base0.

Water level θ≈.502175654608. Groups 0 and 1 remain base-pinned; groups 2,3 and the extra group rise to common θ. Result B≈.265400066998. Shared gluing upper with eta0≤eta is Imax=2L1+2p0ln4+η/16≈.258906277754, so contradiction margin≈.006493789. More simply choose rational tangents α_g=(5/6,7/5,2,2), α_0=2 in (5). Then B≈.265391314918 and still exceeds Imax by ≈.006485037. The latter is convenient for an exact interval certificate independent of water-fill derivative branches. The stronger actual skew lower on eta0 would increase the water-fill minimum; not needed to exclude this point. No claim about other parameters or full parameter coverage.


Exact hosted BigInt replay [exact diagnostic](evidence/q34-doubled-group-diagnostic.js) PASS at scale 10^9. Water level [.502175648,.502175662]; pinned/active branch inequalities all strictly certified (minimum lower .074287174 on active group2). Water B∈[.265400049,.265400089], tangent B∈[.265391299,.265391335], Imax∈[.258906276,.258906282]. Strict exclusion margins ≥.006493767 and ≥.006485017 respectively. Shared skew eta0 floor∈[.048558564,.048558565] exceeds water allocation eta0≤.039480549 by ≥.009078015, confirming further potential strengthening. This proves the old rounded diagnostic violates a necessary resource, not that the full q34 relaxation or matrix conjecture is settled.


## 4. New rational point survives the strengthened resource

A later rational relaxation candidate with shared eta0 has denominator-10^6 b1=1.098279,b2=1.071667,b3=1.047987,η=.051107,τ=.211231,v0=.511935,j0=.743409,u2=.988967,u3=.978155,v1=.501244,v2=.490828,p0=.074319,L1=.015091,η0=.050288, I=ln I_D/R diagnostic .2392, E0=A0−v0. The exact script [new point exact diagnostic](evidence/q34-new-coherent-group-diagnostic.js) certifies optimal fixed-eta0 waterfill: residual allocation eta−eta0=.000819 goes entirely to last ordered group, its final mean below next by ≥.009078302. Split B∈[.236479113,.236479159], I=.2392 gives surviving margin≥.002720841. Gluing upper using actual eta0 ∈[.239381019,.239381025], margin≥.000181019. Skew margin≥.001152985. Joint nested U3 resource margin≥.026107304; joint common B3 margin≥.026182904. All new group/branch checks PASS. This proves these particular strengthened necessary constraints still allow the new rounded point; the remaining constraints are separate, and no actual integral matrix or unrestricted q34 theorem is established.

Both exact native and hosted V8 [strict exclusion receipt](evidence/q34-doubled-group-diagnostic.json) and [surviving point receipt](evidence/q34-new-coherent-group-diagnostic.json) agree. Independent ordinary proofs and exact audit passed; no complete parameter-domain search or new Lean count.

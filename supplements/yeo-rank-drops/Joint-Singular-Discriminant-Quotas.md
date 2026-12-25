# Exact nested determinant identity and simultaneous singular-group nil quotas

JA20261201 and GPT · 25 December 2026 · Independent research, not peer reviewed. No priority claim.

Independently audited ordinary-mathematics refinement of the [all-power nested discriminant](All-Power-Nested-Discriminant.md) and [common-discriminant](Common-Discriminant-Powers.md) resources. No full q34 threshold claim.

## 1. Exact restoration, not merely AMGM

Use the notation of the [all-power nested resource](All-Power-Nested-Discriminant.md): X on V, W_t=im X^t, Z_i=ker X^i, r_i=rank X^i. For j≥1 the raw quotient domain is Q_t=W_t⊖(W_t∩Z_{j−t}), t=0,…,j. For i=t+2,…,j let Q_{t,i}=(W_t∩Z_{i−t})⊖(W_t∩Z_{i−t−1}). The audited factorization of vol(X^j) uses induced maps Q_t→Q_{t+1}, and each compensating volume vol(X^{i−1}|Z_i⊖Z_{i−1}) factors through Q_{t,i}→Q_{t+1,i}. All quotient spaces carry orthogonal representative metrics.

At fixed t, the raw domain together with its compensating domains is the orthogonal direct sum W_t⊖(W_t∩Z_1). The raw output and compensating outputs at stage t+1 form an orthogonal direct sum of all W_{t+1}: the compensation for i=t+2 includes the lowest layer W_{t+1}∩Z_1; the other i fill the successive layers up through Z_{j−t−1}; raw fills their orthogonal complement. These decompositions each have dimension r_{t+1}, and X between them is block upper triangular when ordered by increasing kernel filtration. Indeed X maps W_t∩Z_k into W_{t+1}∩Z_{k−1}, and the diagonal blocks are exactly the previously described quotient maps. The absolute determinant of this map equals vol_{r_{t+1}}(X|W_t), since the omitted domain kernel is exactly W_t∩Z_1.

Thus, multiplying across t,
```math
 \boxed{\mathrm{vol}(X^j)
 \prod_{i=2}^j\mathrm{vol}_{r_{i-1}-r_i}(X^{i-1}|Z_i\ominus Z_{i-1})
 =\prod_{t=0}^{j-1}\mathrm{vol}_{r_{t+1}}(X|W_t).} \tag{1}
```
All ranks zero are interpreted as empty determinant 1. This is a precise determinant identity, not an extra inequality or an independent loss to add.

In the audited nested-discriminant upper bound, let R>0, b_i=r_i/R, z_i=rank N^i/R for N=X|L0 on generalized nil zero-primary, A0=||X||²/R=1−η, L1=ln D1/R. If U_j is the raw normalized upper containing (j b_j/2)ln(A0/b_j), the identity produces
```math
 \mathrm{req}_j\le U_j-L_1+(b_1-b_j)\ln d+(j-1)\eta/(2d^2)
 -\frac{j b_j}{2}\ln(A_0/b_j)
 +\sum_{t=0}^{j-1}\frac1R\ln\mathrm{vol}(X|W_t). \tag{2}
```
This is exactly the previous compensating theorem with the restored factor volumes retained. The earlier nil/nonnil AMGM bound on them remains one valid option; the simultaneous singular-group constraints below are alternative upper bounds on the same volumes.

## 2. Simultaneous ordered singular groups and fixed nil boundary

Let m=b_i−z_i, independent of i≥1: the number of nonzero eigenvalues of X (algebraic multiplicity), divided by R. For a fixed j, partition the positive squared singular values of X, descending order, at ranks mR, r_j, r_{j−1},…,r_1. Group indices g=0,1,…,j have normalized counts
```math
 n_0=m,\quad n_1=z_j,\quad n_g=b_{j+1-g}-b_{j+2-g}\quad(2\le g\le j)
```
where equivalently g=2 counts b_{j−1}−b_j, g=3 counts b_{j−2}−b_{j−1}, and the final g=j counts b_1−b_2. Denote by E_g their normalized squared energies. Groups with zero count are omitted and have E_g=0. Let v_t=||N|im N^t||²/R. Then Σ E_g=A0 and group means E_g/n_g nonincreasing. If u_i is the actual top-r_i singular energy fraction of X, E0+E1=A0 u_j, E2=A0(u_{j−1}−u_j),…,E_j=A0(1−u2).

Consider X|W_t, rank r_{t+1}. Its positive singular values arranged descending are individually ≤ those of X at matching indices (restriction interlacing). Its bottom J_{t+1}=z_{t+1}R squared singular energy sum is ≤v_t R: choose the J_{t+1}-dimensional orthogonal complement of W_t∩Z1 in im N^t. It lies in the active domain of the restriction because W_t∩Z1⊂im N^t, and has X energy exactly ||N|im N^t||² (the omitted subspace killed by X). The minimum energy over subspaces of dimension J_{t+1} is the bottom singular sum by Ky Fan.

Consequently the actual normalized squared group energies e_{t,g} of X|W_t, for its included groups g=0,…,j−t, obey
```math
 0\le e_{t,g}\le E_g,\qquad \sum_{g\ge1}e_{t,g}\le v_t. \tag{3}
```
The nil-count boundary m is the same index **for every factor**, even when the primary subspaces themselves are not orthogonal. For t=0 these are the actual X singular energies, hence e_{0,g}=E_g and Σ_{g≥1}E_g≤v_0. No equality between actual nil energy v_t and this bottom singular sum is assumed.

AMGM within each group gives
```math
 \frac2R\ln\mathrm{vol}(X|W_t)
 \le \max_{(3)}\sum_{g=0}^{j-t}n_g\ln(e_{t,g}/n_g). \tag{4}
```
The maximum is a concave resource-allocation problem with group caps. Its optimum for g=0 is E0, and for the active nil groups g≥1 is e_g=min(E_g,n_g/μ) with μ≥0 chosen to saturate the nil budget if necessary (μ=0 if budget≥sum caps). This follows from derivative n_g/e_g and the KKT condition, or elementary concavity/exchange. A positive count with zero cap is impossible for an actual nonsingular restriction. Zero groups omitted.

For exact LP/FM without a nonlinear allocation parameter, choose any λ_{t,g}≥0 and μ_t≥0 with α_{t,g}=λ_{t,g}+μ_t 1_{g≥1}>0. Then the tangent g ln(e/g)≤αe−g(1+ln α) gives the valid affine upper
```math
 \boxed{\frac2R\ln\mathrm{vol}(X|W_t)
 \le \sum_g\lambda_{t,g}E_g+\mu_t v_t-
 \sum_g n_g(1+\ln \alpha_{t,g}).} \tag{5}
```
All coefficients nonnegative on energy upper bounds. This is the dual form of (4) and can be evaluated with fixed rational multipliers. Summing over t in (2) uses the same actual E_g; do not replace with unrelated top-energy allocations. One may take minima with the previous block nil/nonnil AMGM upper bounds but must not add their losses to (5).

## 3. New joint resource for common-discriminant B from M^j

Let M=A+dP, F=[U;X] on V. The common-discriminant denominator theorem gives ln I_D≥−ln vol(M^j). For j≥2, M^j|V=F X^{j−1}; induced quotient chain factors have common rank p'R=rank M^j, where b_j≤p'≤b_{j−1}; common nil rank wR=p'R−mR, because rank of the restriction to L0 plus the nonzero primary dimension equals the rank (F injective on nonzero primary modulo the nil image). More explicitly, project to V/L0: X induces invertible map there and the last F lower block X has invertible induced map, so nonnil image dimension mR, while image of L0 has complementary rank wR. Nil reps at intermediate step i inside im N^i have energy≤v_i R for X and ≤(v_{j−1}+η)R for final F. By the same Ky Fan argument the bottom wR squared singular sum of each quotient factor is at most its nil cap.

Retain only the top r_j singular values of each induced factor. Its remaining bottom z_j positive singulars (indices mR+1,…,r_j) are a subset of the original bottom wR, so their energy obeys the same nil cap. First j−1 quotient-factor singulars are bounded individually by those of X. Last factor is bounded individually by those of F. Since F^T F=X^T X+U^T U is a PSD addition, its ordered squared singular values exceed or equal those of X (pad zero values), and all their increases sum to ηR. Therefore the last factor's retained normalized group energies obey e_g≤E_g+δ_g for nonnegative δ_g with Σ δ_g≤η, and bottom nil-group energy≤v_{j−1}+η. Only groups 0,1 retained.

Any dropped singular value squared is at most 1/b_j, because full F norm²=R and X norm²≤R, with index>r_j. There are at most (b_{j−1}−b_j)R discarded per factor. Thus normalized total log-volume upper for M^j is bounded by the sum of retained-group uppers plus
```math
 \Delta_{\mathrm{tail}}=\frac j2(b_{j-1}-b_j)\ln^+(1/b_j). \tag{6}
```
In particular Δ_tail=0 if b_j≥1. This avoids an assumed monotonic rank dependence when b_j<1. For j=1 use the stronger previous rank-deficit theorem instead.

For each of the first j−1 quotient factors, (5) with groups 0,1 and its own v_i holds for the retained log-product. For the final factor the same formula holds with v_{j−1}+η replacing v_t and extra η max_g λ_{t,g}, by summing λ_g δ_g≤η max λ_g. Thus any such affine log upper H_i (including factor 1/2) yields
```math
 \boxed{\ln I_D/R\ge-\sum_{i=0}^{j-1}H_i-\Delta_{\mathrm{tail}}.} \tag{7}
```
This is an alternative lower B to be maximized with previous bounds on the same I_D; not an independent additive log-discriminant loss. Feed B into established gluing/skew upper $`\ln I_D/R≤2L1+2p_0\ln d+\eta/d^2`$, or its tangent elimination.

An exact two-group non-affine version: for first j−1 factors, use
```math
 H_i=\tfrac12[m\ln(E_0/m)+z_j\ln(\min(E_1,v_i)/z_j)].
```
For final F, replace with maximum over ε∈[0,η] of
```math
 \tfrac12[m\ln((E_0+\epsilon)/m)+z_j\ln(\min(E_1+\eta-\epsilon,v_{j-1}+\eta)/z_j)].
```
When one group has zero count ignore it; allocate increments completely to other group. For two positive counts, objective is piecewise differentiable concave with one possible kink at ε=E1−v_{j−1}; candidates are endpoints 0,η, that kink in range, and the stationary point ε*=m(E0+E1+η)/(m+z_j)−E0 clamped to range. Evaluate maximum, no large optimization required.

## 4. j3 explicit implementation

Groups n=(m,z3,b2−b3,b1−b2), energies E=(E0,A0 u3−E0,A0(u2−u3),A0(1−u2)). Ordered means and Σ nil E≤v0 as above. Nested (2) uses factor t0 all groups, t1 first three groups with nil quota v1, t2 first two with quota v2. For t1 with both nil counts positive, maximize through water filling: if E1+E2≤v1 use both caps; otherwise e1=clamp(v1 n1/(n1+n2), max(0,v1−E2),E1), e2=v1−e1. Other case as limits. Common (7) retains first two groups with v0,v1,v2+η and total final increment η; tail (6) depends b2−b3.

These are exact necessary resources. They use an extra shared E0 variable but no new subdivision is required if (5) is eliminated by LP with rational multipliers. The following diagnostic is deliberately limited to these two new resources; no complete q34 certificate is asserted.

## 5. Exact point diagnostic

The [rational diagnostic source](evidence/q34-joint-quotas-rational-diagnostic.js) and [receipt](evidence/q34-joint-quotas-rational-diagnostic.json) evaluate these particular joint j3 necessary resources at a rational parameter point (not an actual matrix). The nested upper is at least 1.332796597 versus requirement at most 1.299650984, a remaining margin of at least .033145613; the common discr lower is at most .211777940 versus discr upper at least .258906276, a remaining margin at least .047128336. Exact native and V8 outputs agree; ordering, water-filling branches, tail and kink conditions all checked. This is a test of the stated inequalities only, not a claim that the point satisfies every newer resource or originates from an integral matrix. Source SHA-256 `9de83d954b56104015b9c0ceaab6e4ea711c040d280e0d3a1500a9e0e8fb4512`. Ordinary mathematics, no additional Lean count.

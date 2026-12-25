# Reduced coherent four-dimensional q34 exact local certificates

JA20261201 and GPT · 25 December 2026 · Independent research, not peer reviewed. No priority claim.

**Scope:** three explicit continuous boxes of the actual outer tuple (b1,b2,eta,tau) are excluded, for any inner variables. No assumption on b3 or geometric +1 multiplicity, and **no global q34 claim**. The reduction uses only the first two unfiltered powers and previously established arithmetic/lattice resources. One box uses newly strengthened angle/skew/cross-energy rows; the other two are already excluded by earlier resources. This is a local validation of the stronger LP, not a new threshold or complete outer-domain scan.

## Variables and common resources

Use A=[−4I,U;0,X] in the K=ker(4I+A), V=K-perpendicular orthogonal split. Under the contrary case R=E−16s>0, H=h−s>0, R≤16H, normalize by R. Let b_i=rank(X^i)/R, ell=b1−b2, eta=||U||²/R, A0=1−eta, tau=tr X/R for i=1,2; g=(a−s)/R uses algebraic −4 multiplicity a. Let N be zero-primary restriction of X, j0=rank N/R, z1=j0,z2=j0−ell, v_i=||N|im N^i||²/R. Let x,y be even/odd residual nonzero-root squared energies and m_e,m_o their counts, excluding −4 and zero. T_e,T_o are respective normalized traces. The LP's te,to are T_e+1,T_o+1, nonnegative because |T_e|≤x, |T_o|≤y and x,y≤1. All remaining variables are nonnegative.

The actual shared top-r2 fraction u2 lies in [b2/b1,1]. The singular group partition uses counts n=(b1−j0,z2,ell) and energies Eg=(E0,A0u2−E0,A0(1−u2)), where E0 is actual top-(b1−j0)R singular squared-energy divided by R. Nil-restriction projection gives A0(1−u2)≤v0−v1; ordered singular group min-max gives A0−E0≤v0. See previous Joint-Singular-Discriminant-Quotas and Rank-Entropy-FM-Q35 proofs. v1≤v0 and v1≤A0u2 by restriction interlacing. The proof does not force E0=A0−v0.

Define L1=ln D1/R, B=ln|4D_K|/R, p0=rank U|ker X/R, eta0=||U|ker X||²/R. The gluing/skew and doubled first-power common-denominator bounds have already been independently audited. Let alpha,V be the normalized even-factor norm/evaluation 2-adic valuations. Common q_j=34,32 and req_j=q_j ln2/16 use R≤16H; actual stronger thresholds are not needed.

### Row dictionary for all fixed support rows

- energy: 16g+x+y+v0≤A0 (orthogonal Schur energy).
- v1, u2: v1≤v0, u2≤1.
- common degree−: m_e+m_o=b1−g−j0, one direction of exact degree count.
- bottom nil1: A0(1−u2)≤v0−v1, from projection of im N into ker N-perpendicular.
- odd energy degree: m_o≤y, norm product of each integral nonzero root factor at least 1.
- To upper: T_o≤y (real trace ≤sqrt(m_o y)≤y).
- trace−: tau=−4g+T_e+T_o, one equality direction.
- even trace basic: 2T_e≤x, since a retained even-constant factor cannot have root 1, and product at 1 is nonzero integer. AMGM on its |lambda−1|² gives sum≥degree.
- even trace strong: T_e≤x−.6525 m_e−alpha ln2, the previously certified composed cyclotomic trace resource (universal .6525 version, not exceptional .665 adjusted x).
- group nil budget: A0−E0≤v0, as above.
- alpha_i and V_i: alpha≥1/8−2g−4 z_j/q_j, V≥q_j(1/16−g)−2 z_j, i=j−1; the norm-aware finite high-invariant transfer.
- scalar: V+2.76 alpha≤(1.439/ln2)x; joint scalar: V+9.818 alpha+(5/ln2)(T_e+m_e)≤(7.75/ln2)x. These are the already verified even-root spectral and joint spectral-trace certificates. No exceptional orbit adjustment is used.
- eta split: eta0≤eta. angle projected monotone: c2≤c1 as W2⊂W1.
- glue: B≤2L1+4 p0 ln2+eta0/16.
- skew tangent: p0(1+ln rho)−rho eta0≤2L1 for arbitrary positive rho, by the positive singular volume lower of U0.
- commonM1:1.5@start: with t=1.5, mu=ln t,
  −B+mu j0+(1+ln b1)p0≤−b1 ln b1+b1 ln[1+(t−1)(v0+eta)].
  This is the established doubled first-power volume alternative (rank-M convex tangent), and @start uses fixed log tangent ln z≤ln(5/4)−1+z/(5/4).
- joint1:t0,t1@start: the first rank-entropy inequality with two nested nil groups and t0≥t1≥1,
  2L1+mu1 j0+(mu0−mu1)ell≤2(U1raw−req1)+b1 ln[1+(t1−1)v0/A0+(t0−t1)(1−u2)].
  This is the shared bottom-singular group tilt, with the same @start tangent.
- raw1:t0,t1@start: the unfiltered j2 quotient-chain resource
  (mu0+mu1)z2 ≤ 2(U2raw−req2)+b2 sum_{i=0,1} ln[u2+(ti−1)v_i/A0].
  Both quotient factors pay actual nil energy caps, log tangents at 5/4.

All previous raw upper U_j are exact outward interval scalar estimates from the earlier verified q34/q35 source, using the minimum of raw triangle and optimized stack bounds. The static verifier retains unused necessary rows and computes filtered coarse values, but no filtered/+1 row is in any support.

## New exact angle resources used in the middle box

Let W_j=im X^j, Q projection onto Z1=ker X, E=Z1-perpendicular. Let a1=−ln vol(active projection W1→E)/R≥0, U0=U|Z1,
```math
 c_j=\|U_0 QP_{W_j}\|^2/R,\qquad w_j=\|U|W_j\|^2/R .
```
Thus c2≤c1≤eta0, w2≤w1≤eta. The affine skew/angle/complement theorem A–D+B′ is already audited in [Affine-Projection-Angle-Leverage.md](Affine-Projection-Angle-Leverage.md); the new [rank-sensitive overlap](Rank-Sensitive-Projection-Overlap.md) has also been independently audited.

**Sharper Ky Fan overlap.** Let m1 be the normalized trace of Q P_W1 Q on the positive right-singular support of U0. The trace on any rank p0R subspace is at most the sum of the largest p0R eigenvalues of Q P_W1 Q. There are ell R eigenvalues 1 from W1∩Z1; the remaining nonzero eigenvalues are deviations 1−s_i², where s_i∈(0,1] are singular values of the projection from active W1 onto E. Their log loss sums to 2a1R=−Σln(s_i²). If p0≤ell then m1≤p0. Otherwise put delta=p0−ell>0. By Jensen on the largest delta R deviations (pad zero deviations if needed),
```math
 m_1\le \ell+\delta(1-\exp(-2a_1/\delta)).
```
The perspective concavity tangent at any t≥0 yields
```math
 m_1\le(1-C)\ell+C p_0+2e^{-2t}a_1,\qquad C=1-(1+2t)e^{-2t}\in[0,1].
```
When p0≤ell, the same right side is ≥p0, so valid globally. In the weighted log tangent A, substitute this overlap bound instead of ell+2a1; nonnegative ln(mu/lambda) preserves direction. The middle box's two KyFan skew rows have exact t=.25, and (lambda,mu)=(1.102707,2.612411) and (1,4).

**Complement Young U W1 (zero-based W1 is actual W2):** B′ with k=1 uses c2,w2, no b3. For arbitrary u>0 and 0<v≤1 let theta=u(1−v)/(u+v); full cross-inner-product cancellation yields
```math
 w_2\le[1+\theta u-(1-\theta)v]c_2+(1-\theta)v\eta_0+(1-\theta)(\eta-\eta_0)/v .
```
The two exact frozen choices are (u,v)=(.508058,.700259) and (.25,1). This bound needs no assumption on projection angle of W2.

**Nested anglegraph:** nested j2 resource uses the graph upper with actual w2. In doubled log form, for any positive tilts t0,t1,
```math
 2L_1-\eta_0/16+\mu_0 z_1+\mu_1 z_2
 \le2(U_2-\mathrm{req}_2)+4\ln2\ell-
 2b_2\ln(A_0/b_2)+\sum_{i=0,1} b_{i+1}\ln(A_0/b_{i+1})
 +\sum_{i=0,1}b_{i+1}\ln[u_{i+1}+(t_i-1)v_i/A_0],
```
where u1=1. It is the exact prior nested determinant restoration with each restored factor's own cap. The row uses t=(1.695359,1.666742) and log tangent anchors (1.482293,1.462444). Graph upper at j2 has k=1.969990 and L=4.697923:
```math
 S_{\rm aff}=\sqrt{A_0[16+(8\tau+A_0)/b_2]}+
 \frac{\sqrt{1/b_2}}2[k(\eta-\eta_0)+w_2/k],
```
```math
 U_2=\eta_0/32+b_2[\ln L+S_{\rm aff}/L-1+8e w_2/L^2
 -\tfrac32\ln b_2+\ln A_0].
```
This is an alternate upper in the nested row, not an additional loss. k,L exact rational choices, e replaced by 2.719.

**M1 split p0 eta0:** doubled volume split gives
```math
 -B\le \lambda_p\eta_0-p_0(1+\ln\lambda_p)
 +(\eta-\eta_0)\max_i\lambda_i+
 \sum_i[\lambda_i E_i-n_i(1+\ln\lambda_i)].
```
The exact three group weights (.829911,1.370237,1.370237), and lambda_p=2.008640, are positive. This is the existing separate first-power discriminant volume theorem.

**Raw angle upper (new alternative):** factor X² through the first quotient V/Z2→W1/(W1∩Z1), then the active restriction X|W1. The first factor's rank-r2 singular product is at most the largest r2 singular product of X (orthogonal compression/interlacing). The second factor has volume at most that same product multiplied by exp(−a1 R), by exact active projection volume. Therefore vol(X²)≤vol_top,r2(X)^2 exp(−a1 R). Writing Htop2 for a doubled normalized top-r2 log-product upper, compare with the raw baseline and discard the nonnegative D2 loss:
```math
 2a_1\le2(U_2-\mathrm{req}_2)-2b_2\ln(A_0/b_2)+2H^{top}_2 .
```
This independent upper never adds an angle loss to the same factor twice. The top-r2 squared-energy cap A0u2 gives the useful finite a1≤U2raw−req2 by AMGM. For the row choose a positive top-group tangent on the first two groups, Htop2≤Σ_{i=0,1}[lambda_i E_i−n_i(1+ln lambda_i)], with exact lambda=(.829911,1.376375). The graph upper is the same k,L as the nested row.

## Exact outward LP and static replay

The verifier treats each outer coordinate as a closed interval, scaled by S=10^9. Addition, subtraction, multiplication, division, integer square root, atanh log series and exp Taylor all use outward BigInt intervals. Tail inequalities explicitly checked. For a row with affine residual Σ a_i w_i+c≤0, use the lower endpoint of each coefficient a_i and the lower endpoint of constant c, because every actual inner variable w_i≥0 (shifted traces described above); the row is thus weakened throughout the whole box. All slack=0 for actual matrices; search allowed slack≥0, row margin +slack. The static verifier does not solve a numerical LP. The initial fixed rows are reconstructed, seven adaptive support rows of the middle box are reconstructed from frozen exact rational parameters above, and every resulting coefficient and RHS is checked against the saved exact integer support row. It then independently computes one common denominator of the positive rational multipliers, checks the entire weighted left vector is nonnegative and weighted RHS strictly negative, and checks the exact stored fraction products. Hence Farkas contradiction on each full interval. Fixed anchor choices, selected by the earlier exploratory floating simplex, influence only which mathematically valid inequalities are used; no optimizer, floating optimum, or feasibility report is trusted by the static proof.

Useful finite caps (not needed for these strictly nonnegative dual left vectors): g≤1/16; x,y,v_i,m_e,m_o,pplus,E0≤A0; u2≤1; j0≤b1; shifted traces≤1+A0; alpha≤(1.439/ln2)A0/2.76, V≤(1.439/ln2)A0; eta0,c1,c2,w1,w2≤eta; L1≤max(0,U1raw−req1) by rank1 discriminant entropy; p0≤2L1cap+eta (skew rho=1); B≤2L1cap+4ln2 p0cap+eta/16; a1≤max(0,U2raw−req2) by raw angle above; slack≤1. All caps evaluated outward in verifier. This permits future robust box duals even when some weighted left coefficients become slightly negative.

Files:
- [Exact static replay](evidence/q34-reduced-four-dimensional-static-certificates.js): frozen three-box exact replay; no dynamic optimization, no scipy, no numeric simplex. All proof-bearing arithmetic is BigInt.
- [Exact V8 receipt](evidence/q34-reduced-four-dimensional-static-receipts.json): exact hosted V8 output; independently replayable.
- The exploratory adaptive builder/solver is not needed for the proof. The static source reconstructs all required frozen support rows. It explicitly rejects non-null gamma requests; optional non-null gamma code is inactive for the three certificates.

Exact outer boxes (closed), centers and radii:

- Box 2: b1∈[1.1577, 1.1583], b2∈[1.1347, 1.1353], eta∈[0.0001, 0.0007], tau∈[0.2497, 0.2503]. 15 positive rational multipliers, 0 frozen adaptive rows, 2 positive and 23 zero left coordinates. Exact normalized RHS = -486969991087110539822940851469720073122731/79960994143935714751174119943169430125207500.

- Box 4: b1∈[1.1582534, 1.1602534], b2∈[1.1427307, 1.1447307], eta∈[0.053385, 0.055385], tau∈[0.208181, 0.210181]. 22 positive rational multipliers, 7 frozen adaptive rows, 2 positive and 23 zero left coordinates. Exact normalized RHS = -51833168695371238060440624614251445745611580827841999194296407754442192383739957/310757342201933381766850031622125438381827860386973313340313650572657590826518000000.

- Box 5: b1∈[1.23358, 1.23558], b2∈[1.14434, 1.14634], eta∈[0.0204256, 0.0224256], tau∈[0.297465, 0.299465]. 17 positive rational multipliers, 0 frozen adaptive rows, 2 positive and 23 zero left coordinates. Exact normalized RHS = -4029516662209780469242853806440042380367237296415158917/2086151200658835010059510285148023883252953171083269687500.

All coordinates are given exactly as scaled integers in the source; decimal output above is only a readable representation. All three dual RHS are strictly negative.

## Baseline distinction

Boxes 2 and 5 use fixed rows from previously established arithmetic/gluing/entropy resources, no new-angle support. Middle box 4 is proved with a 22-row dual including two KyFan, two B′, restricted-graph nested and raw angle rows, plus M1 split. As a bounded numerical diagnostic, removing angle rows and restricted graph (retaining prior graph eta0 and all core arithmetic/group/gluing resources) leaves this same interval unexcluded after 20 adaptive rounds, positive relaxed LP slack approximately .0050283531 and 2866 rows. This is not an exact feasible witness and does not prove the baseline cannot exclude it by other methods. With the new angle rows the frozen exact dual certifies the full box, not merely a central point. Three other earlier outer neighborhoods at radius .001 had positive outward slack and remain unproved in this bounded run; no complete outer search or new unrestricted threshold is claimed.

Independent hosted V8 exact replay and native Node execution return the same three exact receipts, including all rational RHS values and column signs. Static replay SHA-256 `9f20245ab77a0ff8adf8ba59f61f7a88b098290b4eeab3ce4de54d129c734fa5`; the added gamma-null scope guard is inactive for the three recorded boxes. No Lean formalization of these local interval certificates is claimed.

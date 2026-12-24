# Unbounded pointwise/mean singular-tail ratio at low nil energy average

JA20261201 and GPT · 25 December 2026 · Independent research, not peer reviewed. No priority claim.

Independently reviewed complete analytic counterexample to a proposed stronger *auxiliary angle bound*. It concerns real nilpotent matrices (continuous relaxation), not necessarily integral, and does not refute the Yeo rank-drop theorem or the audited radius-shift Riccati bound. It shows that the unscaled actual singular tail at radius 1 cannot control pointwise graph log volume with **any fixed finite multiplier depending only on a low upper average singular energy**, plus a uniform vanishing-leftover error. It does not refute control by the full nil AMGM entropy deficit, which includes low singular dispersion.

Let a0=1/2. There do not exist finite K and function f(xi)→0 as xi→0 with
ln sqrt(det(I+T^*T)) ≤ K Σ_i ln^+ σ_i(N) + R f(xi)
for all real nilpotent N of rank J>0 with ||N||²/J≤a0, compatible B, T=(I−N)^−1B, R=||N||²+||B||² and xi=||B||²/R.
Proof below constructs for arbitrarily small δ>0 a sequence of such matrices (n→∞) with positive limsup angle log/n≥δ while singular positive-log tail/n≤97δ². Then xi→0, ratio arbitrarily large. No integer-matrix claim.

## 1. Analytic polynomial with large pointwise value but tiny boundary positive log

Take 0<δ≤1/1000, r=1−δ, L=ln4, K0=96. On circle angles t∈[−π,π], define even real integrable hδ(t):
- hδ=K0 δ on |t|≤δ;
- hδ=0 on δ<|t|≤π/3;
- hδ=−L on |t|>π/3.
Normalized angular averages use 1/(2π). Then avg hδ^+=96δ²/π<96δ². Baseline avg exp(2h) without spike =1/3+(2/3)/16=3/8. Spike additional ≤(δ/π)(exp(192δ)−1)<1/1000 because exp(.192)≤exp(.2)≤1/(1−.2)=5/4 by series. Thus avg exp(2hδ)<2/5.

Define analytic outer function by explicit Schwarz integral
Fδ(z)=exp[ avg_t ((e^{it}+z)/(e^{it}−z)) hδ(t) ], |z|<1,
pδ(z)=z Fδ(z).
Its Taylor coefficients real (h even), pδ(0)=0 and pδ'(0)=exp(avg hδ)>0. Real part of exponent is Poisson integral of h: ln|Fδ(z)|=P_hδ(z).

At z=r real, imaginary part cancels, so pδ(r)>0 real. Poisson kernel P_r(t)=(1−r²)/(δ²+2r(1−cos t)). On |t|≤δ, denominator≤2δ² since 1−cos t≤t²/2, numerator≥δ, so P_r≥1/(2δ); normalized spike mass≥1/(2π)>1/8. On |t|≥π/3, denominator≥r≥1/2, numerator≤2δ, so P_r≤4δ. Therefore Poisson h at r is at least 96δ/8−4Lδ>12δ−8δ=4δ. Also ln r≥−2δ (δ≤1/2). Hence ln pδ(r)>2δ>0: pδ(r)>1.

Choose radial dilation 0<t0<1 close enough to1 that pδ(t0 r)>1, by continuity. The analytic function pδ(t0 z) extends to larger disk and has real Taylor coefficients. On |z|=1:
ln^+|pδ(t0 z)|≤Poisson_{t0}(hδ^+) because ln t0≤0 and negative part drops. Integrating gives avg ln^+≤avg hδ^+<96δ².
By convexity of exponential (Jensen for Poisson probability), |pδ(t0z)|²=t0² exp(2Poisson hδ)≤Poisson(exp(2hδ)), so avg squared modulus <2/5.

Uniformly approximate pδ(t0 z) on closed unit disk by sufficiently long Taylor partial sum Pδ(z) (a real polynomial). Choose sup error≤δ² and smaller if needed to preserve Pδ(r)>1, which is strict. Constant coefficient0; linear coefficient positive (unchanged). Since ln^+ modulus is globally 1-Lipschitz in modulus (0 on [0,1], derivative≤1 above), avg ln^+|Pδ|≤97δ². Also L² norm≤sqrt(2/5)+δ², hence avg |Pδ|²<1/2. Write Pδ(z)=Σ_{k=1}^m c_k z^k, c1>0. Parseval for polynomial gives Σ c_k²<1/2. All existence via analytic functions and uniform convergence, not numerical fitting.

Since Pδ(0)=0 and Pδ(r)>1 real, intermediate value gives real root z0∈(0,r) of Pδ(z0)=1.

## 2. Nilpotent Toeplitz realization

Let S_n e_i=e_{i−1} for i≥2, S_ne1=0, and n>m. Set N_n=Pδ(S_n), B_n=e_n. N_n strictly upper triangular nilpotent; rank n−1 because N_n=S_n(c1 I+ higher nilpotent polynomial), second factor invertible c1>0. Distinct powers of shift supported on disjoint diagonals, hence ||N_n||²=Σ_{k=1}^m (n−k)c_k²≤(n−1)Σc_k²<(n−1)/2. Thus avg positive singular squared energy <a0 for every n>m. R_n=||N_n||²+1 satisfies R_n/n→Σc_k²∈(0,1/2), xi_n=1/R_n→0.

To compute actual singular positive-log tail, compare S_n to cyclic unitary shift U_n. Difference Pδ(S_n)−Pδ(U_n) has nonzero columns only among first m (wrap-around positions), hence rank≤m independent of n. Both operator norms bounded by Σ|c_k| fixed δ. Singular value rank-interlacing implies for any threshold t, count of singulars >t differs by at most m. Integrate counts against dt/t on [1,M] for common norm upper M≥1: difference of sums ln^+ singular ≤m ln M. After divide n →0. Cyclic matrix Pδ(U_n) unitarily diagonalizable by discrete Fourier basis, σ=|Pδ(e^{2πik/n})|. Continuous function ln^+|Pδ(e^{it})| (defined0 even at zeros) has Riemann mean integral. Therefore
lim_n (1/n) Σ ln^+ σ_i(N_n) = avg ln^+|Pδ(e^{it})| ≤97δ².

## 3. Resolvent growth from interior polynomial root

Formal power coefficients d_k of 1/(1−Pδ(z)) satisfy
T_n=(I−Pδ(S_n))^−1 e_n=Σ_{k=0}^{n−1} d_k e_{n-k}
because nilpotent substitution truncates series. The rational function has a pole at real z0<r (numerator1, no cancellation), so radius of analytic Taylor convergence ≤z0<r. Cauchy–Hadamard gives limsup |d_k|^(1/k)≥1/z0>1/r. Hence for infinitely many growing n,
(1/n) ln sqrt(1+||T_n||²) ≥ (1/n) ln |d_{n−1}| → (limsup) at least −ln r≥δ.
This is graph log volume for rank-one B.

If the proposed inequality held, divide by n and take limsup n for fixed δ. R_n/n bounded and xi_n→0, so vanishing-error term drops. We would get δ≤97K δ². Choose arbitrarily small δ<1/(97 max(K,1)), contradiction. Thus no finite K at fixed a0=1/2.

## Scope

The matrices are explicit polynomial-in-shift nilpotent real matrices with actual low average singular energy, but polynomial coefficients from analytic outer approximation are not asserted integral. This is a stronger continuous-relaxation obstruction than the earlier integral high-weight shift (which controlled xi alone). It rules out replacing the audited Riccati radius-r tail by a fixed multiplier of radius-1 positive-log tail. Full nil AMGM entropy includes negative logarithmic dispersion; our construction has a nontrivial negative background in hδ, so it does not contradict entropy-based robust bounds already proved. No q34 or full mathematical conjecture counterexample.

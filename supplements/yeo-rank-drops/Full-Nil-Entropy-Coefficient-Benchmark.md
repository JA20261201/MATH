# Lower bound on any linear full nil-entropy angle coefficient at low average

JA20261201 and GPT · 25 December 2026 · Independent research, not peer reviewed. No priority claim.

Complete analytic real-matrix obstruction/benchmark, independently reviewed. It does not contradict the rigorous entropy-based robust bounds (their constants are much larger), nor does it give an integral matrix or Yeo rank-drop counterexample. It shows that even with low average nil singular energy a linear standalone entropy charge cannot have a coefficient near one. This is stronger than the unscaled-positive-tail obstruction in a different sense: it benchmarks the full AMGM deficit.

Fix a=27/40=.675, below the q34 rational relaxation witness average .500/.737≈.6784. Let N real nilpotent, rank J, ||N||²/J≤a, compatible B, R=||N||²+||B||², xi=||B||²/R, T=(I−N)^−1B. Define normalized full nil AMGM deficit
Delta_N=(1/(2R))Σ_{positive σ_i} ln((||N||²/J)/σ_i²).
Any dimension-independent inequality
ln sqrt(det(I+T^*T))/R ≤ K Delta_N + f(xi), f(xi)→0 as xi→0,
valid for this class must satisfy
K ≥ π/[16/9−1−ln(16/9)] >15.
Thus no standalone robust angle estimate with coefficient 1, or even 15, can be uniform here. The bound does not say matrices satisfying additional full Yeo Smith/entropy resources achieve that extremal ratio.

## 1. Outer polynomial construction with fixed energy and small log deficit

Let δ>0 tend to0, r=1−δ, angular spike |θ|≤2δ of normalized fraction p=2δ/π. Set high squared modulus H=6/5 and background squared modulus l_δ²=(a−pH)/(1−p)>0, so angular mean squared modulus exactly a. Ratio H/a=16/9. Define even real log amplitude hδ(θ)=.5 ln H on spike and .5 ln l_δ² otherwise. Let Fδ(z)=exp Schwarz integral of hδ, and pδ(z)=z Fδ(z), as in the [pointwise-tail obstruction](Pointwise-Singular-Tail-Obstruction.md). Analytic disk, real coefficients, positive linear coefficient Fδ(0)=exp(avg hδ).

At z=r real, pδ(r)>0 and
ln pδ(r)=ln r+.5[(1−mδ)ln l_δ²+mδ ln H],
where mδ is Poisson mass of |θ|≤2δ at radius r. Substituting θ=δu in kernel gives δ P_{1−δ}(δu)→2/(1+u²) uniformly on |u|≤2 (elementary cosine expansion), hence mδ→m=(2/π) arctan2. Therefore limiting log value is .5[ln a+m ln(16/9)]>0. Explicit strict bounds: arctan2=π/4+arctan(1/3), arctan(1/3)>1/3−1/81=26/81; π<22/7 gives m>.5+ (7/11)(26/81)>.704. Also ln(40/27)<.4 (atanh series with ratio 13/67, first terms and geometric tail), ln(16/9)>4/7>.57 (twice log(4/3) positive first atanh term), so ratio ln(40/27)/ln(16/9)<.4/.57<.702. Thus pδ(r)>1 for sufficiently small δ with positive constant margin.

Radially dilate pδ(tδ z), tδ<1 sufficiently close1 so that:
- pδ(tδ r)>1 with fixed positive margin for small δ;
- −ln tδ≤δ²;
- its mean squared boundary modulus differs from a by ≤δ².
Last follows from radial L² convergence (outer boundary modulus exp hδ a.e., bounded; or coefficient Parseval plus dominated convergence of Poisson h). Taylor partial polynomial Pδ uniformly approximates dilation on unit disk with error ≤δ² (or smaller), preserves Pδ(r)>1 and has linear coefficient exactly tδ Fδ(0)>0. Let Aδ=Σ coefficients² = a+O(δ²) from L² approximation. Rescale whole polynomial by sqrt(a/Aδ) so coefficient energy exactly a; factor1+O(δ²) preserves interior strict value. This rescaling cancels in the ratio ln Aδ−2ln linear coefficient, hence does not affect the entropy calculation.

The resulting real polynomial Pδ(0)=0 has positive linear coefficient c1, coefficient squared sum a and Pδ(r)>1. There is a real zero of 1−Pδ at z0<r (intermediate value).

## 2. Exact nil rank energy and determinant product

For fixed δ and n>degree Pδ take N_n=Pδ(S_n), B_n=e_n. Rank n−1, squared energy E_n=Σ_{k≥1}(n−k)c_k²≤(n−1)a; E_n/n→a. Nonzero singular product is **exactly** |c1|^(n−1): restriction from span(e2,...,e_n) to span(e1,...,e_{n−1}) is triangular with diagonal c1, and these are Euclidean kernel-perp and image. Thus Δ_N R/n→.5(ln a−2ln c1). Cross energy1, xi→0.

From construction before final scale, 2ln c1 = 2ln tδ + avg log squared modulus = 2ln tδ + (1−p)ln l_δ² + p ln H. Mean energy Aδ=a+O(δ²), so normalized log ratio after scaling satisfies
ln a−2ln c1_final = ln Aδ−2ln c1_before
 = ln a−[(1−p)ln l_δ²+p ln H]+O(δ²).
Expand l_δ²=a[(1−p (H/a))/(1−p)] = a[1−p(H/a−1)+O(p²)], hence
(1−p)ln l_δ²+p ln H = ln a−p[H/a−1−ln(H/a)]+O(p²).
All O constants fixed as δ→0. Therefore
lim_n Δ_N R/n = (1/2) p f(16/9)+O(δ²)
              = δ f(16/9)/π+O(δ²),
f(t)=t−1−ln t.

## 3. Resolvent growth and coefficient implication

Formal inverse coefficients of 1/(1−Pδ(z)) have radius convergence ≤z0<r. For B=e_n, T_n=Σ_{k<n} d_k e_{n-k}; Cauchy-Hadamard yields limsup angle log/n≥−ln r≥δ (same proof as the pointwise-tail obstruction). Suppose uniform inequality with coefficient K and f(xi)→0 held. Multiply by R/n, then limsup n for fixed δ, vanishing error drops because R/n→a>0 and xi→0. We get
δ ≤ K [δ f(16/9)/π+O(δ²)].
Divide δ, let δ→0:
K≥π/f(16/9).
Finally f(16/9)=7/9−ln(16/9)<7/9−4/7=13/63 (first positive atanh log term for ln4/3 twice), and π>3.1, so π/f>3.1·63/13>15 (exact rational). Thus coefficient lower bound claimed.

## Scope

All constructions are exact analytic existence of real polynomials, no numerical optimization. The coefficients are not asserted integral. Robust angle estimates from earlier notes use much larger constants and remain valid. This lower bound shows that a universally valid standalone linear entropy-angle coefficient near one is impossible. With the available entropy budget for the q34 relaxation, these estimates are insufficient; this does not rule out stronger combined rank, Smith, or filter constraints.

# Riccati spectral-factor bound for nil angle, with actual singular tail

JA20261201 and GPT · 25 December 2026 · Independent research, not peer reviewed. No priority claim.

Complete ordinary-mathematics theorem, independently reviewed. This improves the earlier [regularized determinant](Robust-Nil-Angle-Regularized-Determinant.md) and [Poisson entropy](Robust-Nil-Angle-Poisson.md) bounds by a finite-dimensional Riccati factorization. No external matrix spectral-factor theorem required; prove existence and stability directly. Constants still not enough to claim unrestricted q34.

Let N be real or complex nilpotent square, B any compatible cross block, T(z)=(I−zN)^−1 B (matrix polynomial), and graph log volume
G(z)=(1/2)ln det(I+T(z)T(z)^*).
At z=1 this is the logarithmic angle correction upper from earlier quotient flag. Because det(I−zN)=1,
G(z)=(1/2)ln det[(I−zN)(I−zN)^*+BB^*].
Moreover G≥0 and subharmonic: determinant inside original graph expression is sum of squared absolute values of holomorphic minors of T (including constant1), so log square root is subharmonic.

**Theorem (actual singular tail).** For every real r>1,
G(1) ≤ ((r+1)/(r−1)) [ Σ_i ln^+(r σ_i(N)) + ||B||_F sqrt(rank N+rank B) ].
All ranks/energy dimension-independent. If rank J>0, average positive nil singular square a=||N||²/J∈(0,1), normalization R, xi≥||B||²/R, normalized nil AMGM deficit Delta_N=(1/(2R))Σ f(σ_i²/a), f(t)=t−1−ln t, then for 1<r<1/sqrt a,
G(1)/R ≤ ((r+1)/(r−1)) [ Delta_N/[2 ln(1/(a r²))] + sqrt(xi (rank N+rank B)/R) ].
The mean-circle estimate behind this theorem has no Poisson multiplier and is sharper in that sense.

## 1. Construct spectral factor on radius r

Set L=rN, nilpotent. Iterate Q0=0 and
Q_{k+1}=BB^*+L Q_k(I+Q_k)^−1 L^*.
The nonlinear map Q↦I−(I+Q)^−1 is operator monotone on PSD cone (inverse reverses Loewner order), so sequence monotone nondecreasing. Also 0≤Q_k≤BB^*+LL^* because Q/(I+Q)≤I. In finite dimension bounded monotone PSD sequence converges in norm (traces converge, differences PSD hence norm≤trace difference); continuous map yields fixed Q≥0. Its range lies in im B+im L, since fixed RHS does, so rank Q≤rank B+rank N.

Put P=I+Q positive definite and M=L P^−1. Fixed equation is P+L P^−1 L^*=I+LL^*+BB^*. Thus for |z|=1,
(I−zL)(I−zL)^*+BB^*=(I−zM)P(I−zM)^*.
Indeed M P=L and M P M^*=L P^−1 L^*.

Show spectral radius M<1. Fixed equation may be written Q=BB^*+M(Q+Q²)M^*, since P Q=Q+Q². If M^*v=conj(lambda)v with |lambda|≥1 and v≠0, evaluate quadratic form:
v^*Qv=||B^*v||²+|lambda|²(v^*Qv+||Qv||²).
Nonnegative terms force Qv=0. Hence Pv=v and L^*v=P M^*v=conj(lambda)v, contradicting nilpotence L^*. Thus M strictly stable. Consequently det(I−zM) nonzero on closed unit disk, and average ln|det(I−e^{it}M)|=0 (eigenvalue scalar log series or harmonic mean-value).
It follows from factorization that exact angular mean
avg_t G(r e^{it}) = (1/2) ln det P.

## 2. Bound ln det P by singular tail and small cross energy

Let q_i≥0 be sorted eigenvalues of Q, d_i sorted eigenvalues of D=Q−BB^*=L Q(I+Q)^−1 L^*. Both PSD and D≤Q, so d_i≤q_i and Σ(q_i−d_i)=||B||². For any epsilon>0,
Σ ln(q_i+epsilon)−Σ ln(d_i+epsilon)≤||B||²/epsilon
by ln ratio≤difference/epsilon.

Let s_i=σ_i(L) sorted. Exterior submultiplicativity on L[Q/(I+Q)]^(1/2) gives for each k product of top k d_i ≤product of top k [s_i² q_i/(1+q_i)], with RHS already decreasing. This weak log-majorization implies
Σ ln(d_i+epsilon)≤Σ ln(s_i² q_i/(1+q_i)+epsilon).
For completeness, weak log-majorization means every prefix sum of logs is dominated (zeros as −∞). Hence for any threshold t, sum(log d_i−t)_+≤sum(log a_i−t)_+ by maximizing prefix sum minus kt. Integrate against nonnegative second derivative of convex increasing φ(u)=ln(1+exp(u)/epsilon), using φ(−∞)=φ'(−∞)=0; this proves claimed sum inequality after adding n ln epsilon, where a_i=s_i² q_i/(1+q_i).

For each scalar q>0,s≥0 with m=max(1,s²),
(q+epsilon)/(epsilon+s² q/(1+q))
 ≥(q+epsilon)/[m(epsilon+q/(1+q))]
 =(1+q)/[m(1+epsilon q/(q+epsilon))]
 ≥(1+q)/[m(1+epsilon)].
Taking logs gives ≥ln(1+q)−ln^+ s²−epsilon. For q=0 ratio1, inequality holds without epsilon term (RHS≤0). Combining all scalar lower bounds with preceding log-sum upper yields
ln det P ≤ Σ_i ln^+ s_i² + ||B||²/epsilon + epsilon rank Q.
If B=0 iteration gives Q=0, trivial. Otherwise epsilon=||B||/sqrt(rank Q)>0 minimizes last two terms, giving
(1/2)ln det P ≤ Σ_i ln^+ σ_i(L)+||B|| sqrt(rank Q)
≤Σ_i ln^+(r σ_i(N))+||B|| sqrt(rank N+rank B).

## 3. Pointwise bound and entropy form

Poisson submean inequality for continuous subharmonic G on radius-r disk gives G(1)≤avg(P_r(t) G(r e^{it})), where P_r(t)=(r²−1)/(r²−2r cos t+1)≤(r+1)/(r−1). Since G≥0, the mean-circle bound above yields pointwise theorem.

For entropy form write κ=a r²<1, t=σ_i²/a. Set c=1/[2(−ln κ)]>0. Then ln^+(κ t)≤c f(t) for all t>0. For positive ln(κt), minimize c f(t)−ln(κt); convex derivative vanishes at t=1+1/c, min=1−(c+1)ln(1+1/c)−ln κ≥0 because
(c+1)ln(1+1/c)−1 = c integral_0^(1/c) ln(1+s) ds ≤1/(2c)=−ln κ.
Otherwise trivial f≥0. Since ln^+(rσ_i)=.5 ln^+(κ t), normalized sum ≤c Delta_N. Also ||B|| sqrt(rankN+rankB)/R≤sqrt(xi (rankN+rankB)/R). Substitute.

## Scope and witness

At q34 witness a≈.6784, r≈1.08–1.11 gives entropy coefficient ~50 (still too large for Delta_N≈.028). The actual-tail form or mean-circle identity may be sharper in constrained matrix families. This theorem respects the earlier integer shift obstruction because singular tail is charged, not merely xi. No unfiltered q34 claim, no Lean validation. Independent mathematical audit passed.

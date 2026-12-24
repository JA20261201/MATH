# Improved averaged Poisson angle bound

JA20261201 and GPT · 25 December 2026 · Independent research, not peer reviewed. No priority claim.

Refinement of [regularized determinant bound](Robust-Nil-Angle-Regularized-Determinant.md), using a boundary mean of the regularized determinant instead of its uniform maximum. Complete analytic result, independently reviewed. Still insufficient for unrestricted q34, but improves coefficient dependence and preserves actual singular-direction information.

Let N nilpotent, rank J>0, normalized energy vR, avg a=vR/J in (0,1), B cross block energy ||B||²≤xi R. Let N0 be SVD partial isometry replacing every positive singular value of N by sqrt a, E=N−N0, so ||N0||_op=sqrt a and ||E||²≤2aR Delta_N, where Delta_N normalized nil AMGM deficit. Graph volume G=sqrt det(I+T*T), T=(I−N)^−1B, equals vol([I−N,B]) because det(I−N)=1. Metric correction bounded by G as earlier.

**Theorem.** For any 1<r<1/sqrt a,
ln G/R ≤ [ (r+1)r²/(2(r−1)R) ] Σ_{k≥0} r^{2k} ||N0^k E||²
            + xi/[2(1−sqrt a)²].
In particular
ln G/R ≤ a Delta_N [ (r+1)r² / ((r−1)(1−r² a)) ] + xi/[2(1−sqrt a)²].
This is sharper than replacing boundary harmonic bound by worst-case resolvent norm (square denominator); it also allows use of actual Fourier energy Σ||N0^k E||².

## Proof

For |z|<1/sqrt a define C_z=I−zN0, H_z=z C_z^−1 E. Since N nilpotent, det(I−H_z)=1/det C_z. Regularized determinant f(z)=det(I−H_z) exp(tr H_z) is analytic, nonzero and f(0)=1. Let u(z)=ln|f(z)| harmonic, u(0)=0. By scalar ln|1−lambda|+Re lambda≤|lambda|²/2 and complex Schur, u(z)≤M(z):=||H_z||²/2.

On circle |z|=r, use normalized angular average and Poisson kernel P(t)=(r²−1)/(r²−2r cos t+1) at interior z=1. Then u(1)=avg(P u), avg(u)=0, and 0<P≤Pmax=(r+1)/(r−1). Hence
−u(1)=avg[(Pmax−P)u]≤Pmax avg M−avg(P M).
The entries of H_z analytic on neighborhood of disk; Poisson representation H_1=avg(P H), and Jensen for squared Frobenius gives ||H_1||²/2≤avg(P M). Thus the last negative term exactly pays the Gram correction that was left over in earlier Harnack bound.

At z=1 put C=C_1,H=H_1,D=C^−1B. Factor [I−N,B]=C[I−H,D], ln|det C|=Re tr H−u(1). Positive-definite Gram of [I−H,D] has half log determinant ≤−Re tr H+(||H||²+||D||²)/2 via ln x≤x−1. Summing:
ln G≤−u(1)+||H||²/2+||D||²/2≤Pmax avg M+||D||²/2.
Neumann ||C^−1||≤1/(1−sqrt a) gives D term as claimed.

Finally analytic expansion H_z=Σ_{k≥0} z^{k+1} N0^k E converges uniformly on radius r<1/sqrt a. Parseval (orthogonality of angular modes, entrywise) yields
avg M = (r²/2) Σ_{k≥0} r^{2k} ||N0^k E||²
      ≤ r²||E||²/[2(1−r² a)].
Combine. No floating approximation in proof, no simultaneous addition of unrelated determinant losses. Previous nil-angle graph and entropy-budget arguments unchanged.

## Scope

At q34 sample a≈.6784, optimizing r roughly1.09–1.12 gives entropy coefficient on order 100, much smaller than previous uniform Harnack bound but still too large for available Delta_N≈.028. Retaining actual sequence N0^k E could help if arithmetic/entropy constrains its directions. No q34 claim.

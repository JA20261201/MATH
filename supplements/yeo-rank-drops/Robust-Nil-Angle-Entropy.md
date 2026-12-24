# Robust nil-resolvent angle bound charged to singular entropy deficit

JA20261201 and GPT · 25 December 2026 · Independent research, not peer reviewed. No priority claim.

Complete ordinary-mathematics dimension-independent estimate, independently reviewed and verified. It addresses the discontinuity obstruction in [integer discontinuity example](Nil-Filter-Angle-Discontinuity.md) by incorporating nil singular dispersion, rather than leftover cross energy alone. Constants are too weak to claim q34 closure.

Let N be a real nilpotent linear operator on a Euclidean zero-primary space, rank J>0, positive singular values s_i, total squared energy vR=||N||², average a=vR/J. Assume 0<a<1. Let B be any cross block with ||B||²≤xi R. In the primary flag application B is the cross block restricted to the kernel of N1 on the orthogonal +1 quotient: the actual eigenspace Z is graph of (I−N)^−1 B over that kernel. This statement also covers defective +1; eigenvectors in L0+L1 solve (I−N)u=Bw with w in ker N1. After removing ker N^j, project the graph map onto its perpendicular complement. Projection is contraction, so actual nil-domain metric correction is at most whole graph volume
G = sqrt(det(I+T^*T)), T=(I−N)^−1 B.
By Sylvester determinant identity and det(I−N)=1,
G = vol([I−N,B]) = sqrt(det((I−N)(I−N)^*+BB^*)),
where vol here is full row-rank maximal singular product.

Define normalized nil singular AMGM deficit
Delta_N=(1/(2R)) Σ_{i=1}^J ln(a/s_i²)
       =(1/(2R)) Σ f(s_i²/a), f(t)=t−1−ln t.
Equality uses Σ s_i²/a=J. Delta_N≥0.

For any sqrt(a)<theta<1 and 1<r<1/theta, set t0=theta²/a>1, f0=t0−1−ln t0>0. Then
ln G/R ≤ xi/[2(1−theta)²]
 + (2 Delta_N/f0) { [2/(r−1)] ln[1/(1−r theta)] + ln[1+theta/(1−theta)+theta²/(2(1−theta)²)] }.
This is a robust upper tending to0 if xi and Delta_N tend to0 at fixed a<theta²<1. It specifically avoids the false continuity solely in xi.

## 1. Split the large singular tail

Take an SVD of N. N_low retains all singular components s_i≤theta and zeros the others; N_hi=N−N_low has rank k, energy h²=||N_hi||². ||N_low||_op≤theta; these two need not be nilpotent. If k=0, ||(I−N)^−1||≤1/(1−theta) by Neumann series, so ln G≤||T||²/2≤xi R/[2(1−theta)²], proving case.

For k>0, all tail t=s_i²/a exceed t0>1. Since f increasing on t>1, k/R≤2Delta_N/f0. Moreover f(t)/t increasing there (derivative ln t/t²>0), so
h²/R=Σ_tail a t/R≤(a t0/f0)Σ_tail f(t)/R≤2theta² Delta_N/f0.

## 2. Harnack control of determinant of contraction part

For complex z with |z|<1/theta define C_z=I−zN_low, invertible by Neumann series. Let
F(z)=det(I−z C_z^−1 N_hi)=det(I−zN)/det C_z=1/det C_z.
It is analytic nonzero throughout disk (nilpotent det numerator1), F(0)=1. Therefore u(z)=ln|F(z)| is harmonic, u(0)=0.

For |z|≤r, H_z=zC_z^−1N_hi has rank≤k and Frobenius ≤r h/(1−r theta). The determinant inequality |det(I−H_z)|≤product_{i=1}^k(1+sigma_i(H_z)) follows by expanding determinant as Σ traces of exterior powers, triangle, and trace ≤ nuclear norm; exterior singular values are products of originals. AMGM and nuclear≤sqrt(k) Frobenius give
u(z)≤M:=k ln(1+r h/[(1−r theta)sqrt k]).
The nonnegative harmonic function M−u on disk radius r has value M at zero. Harnack inequality at z=1 gives M−u(1)≤(r+1)M/(r−1), hence
ln|det C_1|=−u(1)≤2M/(r−1).
One may derive Harnack directly from Poisson kernel upper (r+1)/(r−1) on the radius-r boundary; harmonic function extends beyond radius r, so no boundary regularity issue.

## 3. Rank-two-tail Gram perturbation

Write C=C_1, H=C^−1 N_hi, D=C^−1 B. Then [I−N,B]=C[I−H,D], so ln G=ln|det C|+ln vol([I−H,D]). Here ||H||²≤h²/(1−theta)² and ||D||²≤xi R/(1−theta)².

Let M0=I+DD^*, E=−H−H^*+HH^*, so Gram of [I−H,D] is M0+E. E has rank≤2k (its range in imH+imH^*) and nuclear norm ≤2 sqrt(k)||H||_F+||H||². Conjugating by M0^−1/2 (contraction since M0≥I) preserves rank bound and does not increase nuclear norm. I+M0^−1/2 E M0^−1/2 is positive definite because I−H=C^−1(I−N) invertible. Ignore nonpositive eigenvalues of perturbation in log determinant and apply concavity ln(1+t) to at most 2k positive eigenvalues, padding zeros if needed. This gives half-log ratio ≤
k ln(1+||H||_F/sqrt k+||H||²/(2k)).
Baseline half ln det M0≤||D||²/2. Consequently
ln G≤ 2k/(r−1) ln(1+r h/[(1−r theta)sqrt k])
 + k ln(1+h/[(1−theta)sqrt k]+h²/[2(1−theta)² k])
 + xi R/[2(1−theta)²].

Both k-log terms increase separately with k>0 and h≥0. For first, derivative in k is ln(1+t)−t/[2(1+t)]≥0, t proportional h/sqrt k; for second derivative ln(1+t+t²/2)−t(1+t)/[2(1+t+t²/2)]≥0 because ln(1+y)≥y/(1+y), y=t+t²/2. Substitute the independent upper bounds k≤K=2RDelta_N/f0 and h≤theta sqrt K from Section1. Divide R; first log simplifies to ln[1/(1−r theta)]. This proves stated bound. If Delta_N=0 then k=0, already handled.

## 4. Entropy deficit budget from existing unfiltered proof

At rank j=1, nil diagonal block in quotient chain Q0=ambient/ker X→im X is exactly N from ker N^⊥ to im N: representatives lie in L0 and output actual image im N, so its determinant volume is product of nonzero s_i. Keep its precise AMGM deficit Delta_N rather than discarding it. For normalized rank b1=r1/R and nil rank j0=J/R, binary group AMGM gives
actual log torsion/R ≤ U1−(b1/2) KL(j0/b1 || v/A0)−Delta_N,
where U1 is the earlier scalar rank-volume upper. Use the usual extended KL endpoint conventions (zero binary term when both distributions are concentrated in the same group); the transfer volume is positive. Hence any feasible transfer lower req1 implies
Delta_N≤U1−req1−(b1/2) KL(j0/b1 || v/A0).
The two losses here arise from one determinant: binary allocation between nil/non-nil groups plus within-nil singular dispersion; no double-counting. Further non-nil and cross energies discarded only weaken bound.

At the q34 rational sample (a=.500/.737≈.6784), upper Delta_N≈.0278071 with U1−req1≈.04958 and binary penalty≈.02177. Taking theta=.9, r near1.05 makes constants in the robust estimate very large, so not sufficient to exclude this sample. The lemma is a rigorous quantitative bridge and identifies the need for substantially sharper high-tail/resolvent charge or effective joint entropy. It does not prove an unrestricted q34 threshold.

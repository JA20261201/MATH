# Simpler robust nil-angle entropy bound via regularized determinant and trace cancellation

JA20261201 and GPT · 25 December 2026 · Independent research, not peer reviewed. No priority claim.

A second form of the dimension-independent robust angle estimate in [robust nil-angle entropy](Robust-Nil-Angle-Entropy.md). Complete ordinary-mathematics proof, independently reviewed. Simpler than high-tail counting but constants still too weak for q34 closure.

Let N nilpotent real, rank J>0, total squared Frobenius energy vR, average a=vR/J∈(0,1). Let B cross block with ||B||²≤xi R. Put T=(I−N)^−1 B and G=sqrt(det(I+T^*T)), which bounds the nil-domain quotient metric angle correction (same graph argument as earlier note). Define normalized singular AMGM deficit Delta_N=(1/(2R)) Σ ln(a/s_i²)=(1/(2R))Σ(s_i²/a−1−ln(s_i²/a)), s_i positive singular values.

For every 1<r<1/sqrt a, we have
ln G/R ≤ 2a Delta_N [ r²/((r−1)(1−r sqrt a)²) + 1/(2(1−sqrt a)²) ] + xi/[2(1−sqrt a)²].
In particular robust continuity at fixed a<1 when both normalized entropy deficit and leftover energy vanish. No high singular count variable needed.

## Proof

Choose SVD partial isometry N0 with same left/right singular vectors as N but every positive singular value replaced by sqrt a, and let E=N−N0. Then ||N0||_op=sqrt a<1. The scalar inequality (sqrt t−1)²≤t−1−ln t follows from 2(sqrt t−1−ln sqrt t)≥0. Therefore
||E||²=Σ(s_i−sqrt a)²≤a Σ(s_i²/a−1−ln(s_i²/a))=2aR Delta_N.

For complex z with |z|<1/sqrt a, C_z=I−zN0 invertible (Neumann), H_z=z C_z^−1 E. Regularized determinant
f(z)=det(I−H_z) exp(tr H_z)
    =exp(tr H_z)/det C_z
using det(I−zN)=1. It is analytic nonzero on disk and f(0)=1, so u(z)=ln|f(z)| harmonic, u(0)=0. For any scalar lambda≠1,
ln|1−lambda|+Re lambda≤|lambda|²/2
by ln(1−2Re lambda+|lambda|²)≤−2Re lambda+|lambda|². Apply to every eigenvalue of H_z and use Schur Σ|lambda|²≤||H_z||². Hence
u(z)≤||H_z||²/2≤r²||E||²/[2(1−r sqrt a)²]=M
for |z|≤r. Harnack inequality (or Poisson kernel bound) for nonnegative harmonic M−u on radius-r disk gives M−u(1)≤(r+1)M/(r−1), so −u(1)≤2M/(r−1).

At z=1 put C=C_1,H=H_1,D=C^−1 B. Then ln|det C|=Re tr H−u(1)≤Re tr H+2M/(r−1). Also graph volume identity det(I−N)=1 gives
G=vol([I−N,B])=|det C| vol([I−H,D]).
The Gram of [I−H,D] is positive definite (I−H=C^−1(I−N) invertible), and scalar ln x≤x−1 on its eigenvalues yields
ln vol([I−H,D])≤−Re tr H+(||H||²+||D||²)/2.
The trace terms cancel exactly when adding ln|det C|. By Neumann ||C^−1||≤1/(1−sqrt a), so
ln G≤2M/(r−1)+(||E||²+||B||²)/(2(1−sqrt a)²).
Substitute bounds on M,||E||²,||B||² and divide R. This proves formula.

The same estimate controls the actual quotient-graph projection because projection cannot increase graph volume. At rank1 unfiltered transfer Delta_N is bounded by the existing within-nil determinant entropy budget (see preceding robust note). At witness a≈.678, Delta_N≤≈.027807, the coefficient remains large, so this analytic bound does not close q34. Its value is an explicit robust relation without a high-rank auxiliary variable; it cannot be replaced by an xi-only continuity claim (integer shift obstruction).

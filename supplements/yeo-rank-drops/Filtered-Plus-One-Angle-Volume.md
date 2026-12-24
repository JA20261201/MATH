# Filtered +1 block angle-volume bound (ordinary proof)

JA20261201 and GPT · 25 December 2026 · Independent research, not peer reviewed. No priority claim.

This theorem complements [filtered +1 primary entropy](Filtered-Plus-One-Entropy.md). It is a dimension-independent refinement, not a numerical q34 threshold. It tracks the actual middle block in a filter-first quotient determinant, without assuming algebraic primary spaces orthogonal.

Use the same R, A0, L0,L1, P=dim L1, G=dim ker(X−I), p=P/R, γ=G/R, β=(rank X^j−G)/R, π=(P−G)/R. Assume positive filtered rank. Inside the invariant flag L0⊂L0+L1, choose orthogonal coordinates L0⊕V1, V1=(L0+L1)/L0. Then X|L0+L1=[N B;0 M], with M=I+N1 nilpotent shift, N=N0 nilpotent. L1 is the graph of a (possibly huge norm) map T:V1→L0 because the projection onto V1 is a linear isomorphism on L1. Invariance gives N T+B=T M, i.e. B=TM−NT. Let W=im N1⊂V1, M_W=M|W, dimension m=P−G. W is invariant, det M_W=1. FL1 for F=X−I is exactly graph(T|W). Let ξ=A0−d²g−x−y−v≥0 as in earlier +1 lemma; orthogonal triangular Schur energy gives ||B||²+||N1||²≤ξR (both are uncharged cross/defective energy). Also ||N||²,||M||²≤A0R. All bounds are Frobenius squared. Restricting B,M,N1 to W weakens norms. We may use larger ξ if LP-adjusted x' is substituted.

## Exact quotient metric and determinant orientation

In filter-first factorization F followed by j factors X, use Q0^F=ambient/ker(X^j F), Q1^F=im F/ker X^j as prior lemma. The middle +1 block of F, between flag quotients, is N1:V1/ker N1→W, both Euclidean. Its determinant magnitude equals product of positive singular values of N1, at most (ξR/m)^(m/2) for m>0. For m=0 all middle determinants are empty =1.

For the subsequent j factors define W_i=im X^i F, K_i=W_i∩ker X^(j−i), Q_i=W_i/K_i for i=0,...,j. (Here Q_0=Q1^F.) K_i⊂L0 because ker X^power⊂L0. Coprime primary decomposition gives W_i∩L0=im N^i, and W_i∩(L0+L1)=im N^i+graph(T|W) as direct vector sums; M_W invertible. The middle flag quotient in Q_i is therefore isometric to (im N^i+graph(T|W))/im N^i: transitivity of quotient metrics says distance to the lower flag equals distance to its full preimage, exactly im N^i since K_i is contained there. In the fixed W coordinate w, the norm is squared distance of (Tw,w) to im N^i:
||w||²+||P_i T w||²,
where P_i is orthogonal projection in L0 onto (im N^i)^⊥. Its Gram matrix is G_i=I+(P_i T|W)^T(P_i T|W), G_0=I. The induced middle map from factor i to i+1 is w↦M_W w, between Euclidean structures G_i and G_{i+1}, so in orthonormal bases its determinant magnitude is det(M_W)·sqrt(det G_{i+1}/det G_i)=sqrt(det G_{i+1}/det G_i). Orientation follows directly by conjugating matrix with G_{i+1}^{1/2} on output and G_i^{-1/2} on input. Because im N^{i+1}⊂im N^i, P_i≤P_{i+1} and G_i≤G_{i+1} in PSD order. Each middle determinant≥1. Product telescopes to sqrt(det G_j), the exact angle-volume distortion of the X-power middle block. **Combined F then X^j middle determinant is vol_m(N1)·sqrt(det G_j)**. Thus the metric is directly that of the filtered determinant, not the algebraic L1 Euclidean metric.

## Bound angle volume without operator norm of inverse or T

Let V=P_j T|W M_W^j. Iterating B=TM−NT gives TM^j−N^jT=Σ_{k=0}^{j−1} N^k B M^{j−1−k}; project by P_j, whose product with N^j is zero:
V=Σ_{k=0}^{j−1} V_k, V_k=P_j N^k B|W M_W^{j−1−k}.
Moreover G_j=I+(V M_W^(−j))^T(V M_W^(−j)).

We record two elementary singular-volume facts. For product of matrices, exterior norm submultiplicativity gives product of top r singular values of product no more than product of each factor's top-r singular values. Taking logarithms yields weak log-majorization. If a,b are sorted log singular lists with partial sums a≤b, any convex increasing smooth φ with φ(−∞)=0 yields Σφ(a)≤Σφ(b): for all t, Σ(a_i−t)_+ is max over leading partial sums minus rt, hence ≤ corresponding b; integrate against φ''(t)≥0, noting φ(t)=∫_{−∞}^t(t−u)φ''(u)du for φ(t)=exp(ct) or ln(1+exp(2t)). For zero singular values, retain positive product rank r, each factor's first r values are positive, then extend upper sum over remaining factor values. Applying exp(2t/j) and scalar Hölder gives Schatten power inequality Σσ_i(V_k)^(2/j)≤∏_{factors}(Σσ_i(factor)^2)^(1/j). Each V_k has j matrix factors (k copies N, one B, j−1−k copies M_W; projections only decrease singular values), so
Σσ_i(V_k)^(2/j)≤ R (ξ A0^(j−1))^(1/j).
No restriction n, m or operator norms.

PSD Cauchy gives VᵀV≤j Σ_k V_kᵀV_k. For PSD D,E, det(I+D+E)≤det(I+D)det(I+E): factor I+D, then the residual determinant equals det(I+E^{1/2}(I+D)^{-1}E^{1/2})≤det(I+E) by PSD monotonicity. Consequently
(1/2) ln det(I+VᵀV)≤(1/2)Σ_k Σ_i ln(1+j σ_i(V_k)^2)
≤(j² j^(1/j)/2) R (ξ A0^(j−1))^(1/j),
using ln(1+t)≤j t^(1/j) from 1+t≤(1+t^(1/j))^j. For j=1 the coefficient is 1/2. For j=2, ln(1+t)≤sqrt(t) (differentiate difference: derivative 1/(2√t)−1/(1+t)≥0), improving coefficient from 2√2 to √2.

Since det M_W=1, Σ log^+σ_i(M_W^(−j))=Σ log^+σ_i(M_W^j)≤j Σ log^+σ_i(M_W) by exterior product inequality (positive part sum equals greatest leading log partial sum). Mirsky nuclear-norm inequality versus identity gives Σ log^+σ_i(M_W)≤Σ|σ_i(M_W)−1|≤||N1|W||_*≤R sqrt(p ξ). Apply weak log-majorization with φ(t)=ln(1+exp(2t)) to product V M_W^(−j), then scalar ln(1+a²b²)≤ln(1+a²)+2 log^+b:
(1/2)ln det G_j≤(1/2)ln det(I+VᵀV)+j R sqrt(p ξ).
Thus a robust explicit normalized upper
D_j^ang:= (j² j^(1/j)/2)(ξ A0^(j−1))^(1/j)+j sqrt(p ξ)
bounds ln sqrt(det G_j)/R. Use improved first coefficient √2 if j=2. It tends to zero uniformly in dimension as ξ→0 at bounded j,A0,p. It never assumes ||T|| or ||M_W^{-1}|| bounded.

## Consequence for a filtered upper (separate +1 group, no double count)

Every one of the j X-induced quotient factors has Frobenius²≤A_cap R where A_cap=A0−γ (using invariant im F and identity quotient, earlier lemma); if independently proved top-r energy cap tighter, may use it. Middle +1 diagonal block dimension m=πR and determinant≥1, hence squared energy≥m by AMGM. Remaining diagonal blocks have combined squared energy≤(A_cap−π)R and dimension r'−m=(β−π)R. Their product determinant magnitude is bounded by ((A_cap−π)/(β−π))^((β−π)R/2); if dimension zero omit factor, if positive then A_cap>π necessarily. Multiply across j factors and charge exact middle distortion only once:
ln vol_{r'}(X^j:Q_0→Q_j)/R ≤ D_j^ang+(j/2)(β−π) ln[(A_cap−π)/(β−π)].
This can replace prior jβ/2 ln(A_cap/β) in filtered determinant upper whenever smaller. Further split remaining block into nil0 and nonone groups via entropy if desired, but do not subtract the same cost twice. Combined F+X factors: F still uses the previously audited clipped KL +1 penalty, which is independent because it bounds the separate F determinant, whereas new angle upper is solely j remaining X factors. Equivalently bound F middle volume directly by (π/2)ln(ξ/π) normalized, with separate remaining F AMGM under actual D. A new sharper bound must still include the original AᵀY stack multiplier on S=im X^jF, independent of flags.

No threshold or numerical closure is claimed. The angle bound may be quantitatively weak when ξ not small; it is a rigorous finite-power distortion estimate applicable to the actual filtered middle metric, not an uncontrolled operator-norm resolvent estimate.
The separate [nil-branch discontinuity example](Nil-Filter-Angle-Discontinuity.md) shows why this estimate must not be interpreted as a continuity result for the entire filtered determinant.

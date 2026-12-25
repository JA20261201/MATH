# Half-resultant active rational Gram nil-deficit improvement

JA20261201 and GPT · 25 December 2026 · Independent research, not peer reviewed. No priority claim.

Dec25 q33 bounded cycle. This is a new exact auxiliary lemma for real positive roots, not a complete q33 result. It strengthens G1/N1 and G2/N2 in [active rational Gram nil-deficit theorem](Active-Rational-Gram-Nil-Deficit.md) by an additional integer-polynomial resultant at 1/2.

## Scalar inequality
For real x>0 with x≠1/2,1, define
 f(x)=x−1−(34/25)ln x−(11/25)ln|x−1|−(7/200)ln|2x−1|−(77/50)(1−x)_+.
Then f(x)≥0. On each interval (0,1/2), (1/2,1), (1,∞), second derivative is
 (34/25)/x²+(11/25)/(x−1)²+(7/50)/(2x−1)²>0.
Hence the tangent lower bound at any interior rational anchor is valid. At .383,.537,2.209 respectively, exact fixed-point interval evaluation of f(a)+f′(a)(x−a) at the endpoints of [0,.5],[.5,1],[1,4] gives positive minimum lower numerators 824015,99075099,4475999 on scale10^9. Also f′(4)> .503333333 ⇒ all x≥4 covered by convexity. Details in independent BigInt checker source; use exact intervals, not decimal sampling.
Write coefficients a=1.36,b=.44,h=.035,c=1.54, S=a+b+h=1.835. Exact interval gives
  S ln2−(c+1)/2 ≥ .001925067>0.

## Integral polynomial products including rational half roots
Let E1=(ker C⊕ker X)^⊥, Λ primitive with covol D1, choose integer basis T. Gram Q=(A|E1)^*(A|E1) is positive, represented by G^-1 H with G=T^TT,H=T^TA^TAT positive integral, det G=D1². P(x)=det(xG−H) integer polynomial leading D1², positive real roots μ_i.
Let m count exact μ_i=1/2 and u count μ_i=1. By Gauss's lemma, remove primitive integer factors (2x−1)^m and (x−1)^u, obtaining P_s∈Z[x] (also constant possible), leading coefficient D1²/2^m. For the remaining roots μ_i neither 1 nor 1/2, each corresponding product below is nonzero and ≥2^m/D1²:
  ∏ μ_i, ∏|1−μ_i|, ∏|2μ_i−1|.
The last follows from absolute value of integer 2^deg(P_s) P_s(1/2), equal leading coefficient times product; first two by integer evaluations. This accounts for repeated rational roots exactly. Since log det Q≥2 ln vol X by PSD comparison, the first remaining log sum is also ≥2 ln vol X + m ln2 (units contribute zero).

Sum scalar f≥0 over these nonexceptional roots. Each exact half-root contributes trace excess −1/2 and low deficit +1/2, and exact units contribute zero to both. Therefore with D=Σ(1−μ_i)_+,
  c D ≤ tr Q−rank Q + 2 S ln D1 + m[(c+1)/2−S ln2],
  c D +2 a ln vol X ≤tr Q−rank Q+2(b+h) ln D1+m[(c+1)/2−S ln2].
The bracket is nonpositive by exact scalar certificate, discard it. Both hold for all ranks incl empty.

## Nil-energy and lattice cancellation
Use previous notation j0,v0,η_N,η0,L1,λ0 normalized by R. The active nil subspace has energy v0+η_N−η0 exactly; KyFan gives D/R≥Δ_N+η0 with Δ_N=j0−v0−η_N. tr Q/R=1−η0. Thus
  1.54 Δ_N+2.54 η0 ≤1−b1+3.67 L1,                (H1)
  1.54 Δ_N+2.54 η0+2.72 λ0 ≤1−b1+.95 L1.        (H2)
These are independent improvements over previous two-log resources (c=1.55 slightly larger but lattice charge4.04 instead3.67). Use both without adding duplicate quantities. From λ0≥Huni−δraw+L1, H2 yields RHS≤1−b1+2.72(δraw−Huni)−1.77 L1, dropping η0 safely. Take convex combination H1 and that H2 with weight1.77/5.44 on H1 and3.67/5.44 on H2; L1 cancels:
  1.54 Δ_N ≤1−b1+1.835(δraw−Huni).               (H3)
The rational identities 5.44=3.67+1.77=2*2.72 and 3.67*2.72/5.44=1.835 are exact.
As before, q33 actual counterexample requires Δ_N≥(1−16g)/32, 78j+850Δ_N≥107(1−16g), or stronger (Γ−Cstar)j+Cstar Δ_N≥(T−Cstar)(1−16g). Hence H3 gives direct linear g,j rows, no eta/cross-rank or new dimension. H1 also replaces N1 in independent entropy and weighted nil-volume coupling.

## Exact scalar replay result
Scale1e9:
 tangent anchors 383000000,537000000,2209000000; minimum lower numerators 824015,99075099,4475999; derivative4 interval [503333333,503333334]; half slack interval [1925067,1925096]; ln2=[693147176,693147191].
[Standalone exact checker](evidence/q33-half-resultant-scalar.js), [native receipt](evidence/q33-half-resultant-scalar.log); independent native Node and hosted V8 identical, and both the scalar and integral factor proof were independently audited. No full threshold claim.

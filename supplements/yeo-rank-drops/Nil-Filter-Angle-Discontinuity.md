# Exact obstruction to uniform continuity of the filtered nil angle correction

JA20261201 and GPT · 25 December 2026 · Independent research, not peer reviewed. No priority claim.

This is a counterexample to a proposed *auxiliary volume-continuity estimate*, not to the Yeo rank-drop theorem, and not to an estimate incorporating additional Smith/nil entropy or full left-multiplier constraints. All matrices in the main obstruction are integral.

Fix power j≥1 and let n>j grow. Let S_n e_i=e_{i−1} for i≥2, S_n e1=0, N=2S_n, B=e_n. Set the (n+1)×(n+1) integer matrix
X_n=[N B;0 1].
The orthogonal zero-primary flag has L0=R^n×0, zero block N, +1 quotient identity of dimension1, and cross-block squared Frobenius energy 1. Take R=||X_n||²=4(n−1)+2=4n−2. In the earlier normalized flag bookkeeping A0=1, v=4(n−1)/R, odd spectral energy y=1/R, even x=0, g=0. The leftover xi=A0−v−y=1/R→0. This is a legitimate integer example in the complement model with s=0, but no high Smith deficit is asserted.

The eigenspace for +1 is Z=span[(u,1)] where
u=(I−N)^−1 e_n = Σ_{k=0}^{n−1}2^k e_{n-k}.
Indeed (N−I)u+B=0. The nilpotent kernel ker N^j=span(e1,...,e_j). Put U0=(ker N^j)^⊥ in L0, and u'=orthogonal projection u onto U0. Then
u'=Σ_{k=0}^{n-j-1}2^k e_{n-k}, ||u'||²=Σ_{k=0}^{n-j-1}4^k=(4^{n-j}−1)/3.

For P_j(X)=X^j(X−I), ker P_j=ker N^j⊕Z (coprime primaries). The filter-first quotient chain has domain Q0=R^{n+1}/(kerN^j⊕Z) and next quotient Q1=im(X−I)/kerN^j=L0/kerN^j. Identify the latter with U0 in the standard metric. In the domain, first remove kerN^j, then the graph span[(u',1)]. The nil flag encodes a vector a∈U0 as class of (a,0); its squared Euclidean quotient norm becomes
||a||²−|<a,u'>|²/(1+||u'||²).
Thus the domain metric in the standard U0 basis is I−u'u'^T/(1+||u'||²), with determinant 1/(1+||u'||²) by eigenvalues (one compressed direction, all others1). Output metric is identity. Algebraically the induced filter on nil quotient is N−I, determinant magnitude1, since N nilpotent on quotient. In the two distinct Euclidean metrics its determinant magnitude is therefore exactly
sqrt(1+||u'||²)=sqrt((4^{n-j}+2)/3).
The normalized log metric correction tends
lim_n [0.5 ln((4^{n-j}+2)/3)]/(4n−2) = ln2/4 >0,
despite xi=1/R→0. Hence no uniform dimension-independent estimate of the form “nil filter angle correction/R≤f(xi) with f(xi)→0” can follow from leftover energy alone, even with integral X and fixed polynomial power.

## Direct polynomial view of the same limitation

Let X0=diag(N,1), the orthogonal flag diagonal part. Then
P_j(X_n)=[N^j(N−I),N^j B;0,0], P_j(X0)=[N^j(N−I),0;0,0].
Both rank n−j. Difference is rank one column N^jB=2^j e_{n-j}, whose Schatten p power sum equals 2^{jp}, independent of n for every fixed p>0. In particular with p=2/(j+1), normalized Schatten p charge/R→0. Yet the rank-volume ratio of these two polynomial matrices is exactly the angle factor above, because X^j on the output nil quotient Q1 is the same for both compositions and nil filter determinant in the standard metric for X0 is1.

Consequently small normalized finite-degree off-diagonal Schatten error plus equal rank does not itself imply continuity of the logarithm of maximal nonzero singular product. Direct polynomial regularized volume bounds remain possible, but must additionally control near-zero singular directions or retain relevant determinant/entropy constraints. The example does not rule out such stronger estimates or prove impossibility of q34 saturation.

Optional continuous analogue with v/rank below1: use two independent nil shifts, one long chain with weight2 over a small positive fraction of nil rank, another long chain with weight c<1 chosen so average nil squared energy per rank is e.g. .68. Cross B only into the weight2 chain. Then xi/R→0 and its graph log correction/R stays positive. This variant is real, not asserted integral; main integer obstruction already establishes the basic noncontinuity issue.

# Quantitative rank continuity near reducing kernel splitting

JA20261201 and GPT · 25 December 2026 · Independent research, not peer reviewed. No priority claim.

A rigorous dimension-independent estimate, not a q34 threshold or numerical closure. It addresses the nonintegrality of the orthogonal complement X even when off-block energy η is small.

Let A be any integral square matrix, d=2^b≥2, C=dI+A, s=dim ker C. In Euclidean ker C⊕ker C^⊥ coordinates write A=[−dI_s,U;0,X]. Let r1=rank X, R=||U||²+||X||²>0, η=||U||²/R∈[0,1], and suppose b1=r1/R≤B for some finite bound B (e.g. from transfer compact domain). Put A0=diag(−dI_s,X), so rank A0=rank A=s+r1 and ||A−A0||²=ηR. Singular values here are invariant under the change of orthonormal coordinates; A is integral in the original coordinates.

Match the sorted singular lists of A,A0, including zeros. The Frobenius Mirsky bound Σ(σ_i(A)−σ_i(A0))²≤||A−A0||² follows from expanding this inequality and von Neumann trace inequality tr(AᵀA0)≤Σσ_i(A)σ_i(A0). Among the s selected singular slots of A0 equal to d (choose any if X also has d), let m be the number of matching slots of A whose singular value is not d. Then Σ_{selected}|σ_i(A)−d|²≤ηR. Among all remaining positive A singulars there are at most r1 slots, because both matrices have same rank and positive values are sorted first. Their squared sum is at most (||X||+sqrt(ηR))²≤R(1+sqrt η)² by triangle inequality on that sublist.

If m>0, remove every factor t and every factor (t−d²) from the monic integer characteristic polynomial of Gram AᵀA in original integral coordinates. Evaluation at d² is a nonzero integer, so the sum of logs |σ²−d²| over all positive nonexact-d singular values is nonnegative. Matched m nonexact singulars contribute at most
(m/2) ln(ηR/m)+m ln(2d+sqrt(ηR/m)).
Indeed |σ²−d²|=|σ−d|(σ+d), Jensen on squared differences then on positive σ+d, and average σ+d≤2d+sqrt(ηR/m). Remaining roots contribute at most r1 ln d²+R(1+sqrtη)²/d², by ln|σ²−d²|≤ln(d²+σ²)≤ln d²+σ²/d². This remains valid if there are fewer than r1 unmatched nonexact positive roots (ln d²>0). Write t=m/R. Then for η>0:
0 ≤ (t/2)ln(η/t)+t ln(2d+sqrt(η/t))+b1 ln(d²)+(1+sqrtη)²/d².   (1)
If m=0 no resultant step is needed.

## Sharper energy-rank cost per unmatched d slot

Strip the same exact d² and zero factors from Gram characteristic, now use the integer products at 0 and at 1 after additionally stripping factors(t−1), as in two-log lemma [nilpotent-primary subclasses](Nilpotent-Primary-Subclasses.md) §D. Let α=1/(4ln2)+1/4, γ=1/(4ln2)−1/4>0, K=α+γ=1/(2ln2). Define g(x)=x−1−α ln x−γ ln|x−1| for x>0,x≠1, g(1)=0. The prior proof shows g≥0 and g(x)≥exp(ln^+x)−1−K ln^+x. For σ>0, the latter as function F(σ) is 0 below1 and σ²−1−2K ln σ above1, convex globally (second derivative 2+2K/σ²>0 above1, right derivative 2−2K>0 at1). Tangent at d gives
g(σ²)≥d²−1−b+(2d−2K/d)(σ−d).
This applies to m matched nonexact roots. Summing and Cauchy yields Σg≥m(d²−1−b)−2d sqrt(mηR).

At least s−m singular values are exactly d. The total energy-minus-rank w=E−rank A=(d²−1)s+R−r1 is therefore ≥ (d²−1)(s−m)+m(d²−1−b)−2d sqrt(mηR), since the stripped integer Gram two-log residual sum bounds remaining g. Extra exact d² roots or unused g terms nonnegative only help. Rearranging,
b1≤1+b t+2d sqrt(η t).   (2)
When m=0 this gives b1≤1, including η=0.

For explicit asymptotic continuity, if 0<η≤(2d+1)^−8 and t≥sqrtη, then η/t≤sqrtη≤1, and the matched terms of (1) are ≤−(t/4)ln(1/η)+t ln(2d+1)≤−(t/8)ln(1/η). Hence
t≤8(B ln(d²)+4/d²)/ln(1/η).
If t<sqrtη it is already small. In all cases
t≤max(sqrtη,8(B ln(d²)+4/d²)/ln(1/η)),
which with (2) proves b1≤1+O_{d,B}(1/ln(1/η)) as η→0, uniformly in all dimensions and kernel multiplicities. This is genuine rank continuity in normalized off-block energy; in particular it avoids the invalid assertion rank X≤||X||² for a general rational/Euclidean quotient. Constants are deliberately conservative and do not exclude the current q34 relaxation witness at η≈.0004. The bound does not require semisimplicity of −d, only the actual ker C splitting and integrality of A.

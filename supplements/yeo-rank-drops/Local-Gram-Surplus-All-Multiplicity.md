# Dimension-free Gram surplus W≥13a+2 for algebraic −4 multiplicity

JA20261201 and GPT · 25 December 2026 · Independent research, not peer reviewed. No priority claim.

**Theorem (ordinary proof).** Let B be any square integral matrix with no empty rows or columns, including singleton if applicable. Let a≥1 be the algebraic multiplicity of −4 (defectiveness allowed), u=rank B and W=||B||²−u. Then W≥13a+2. In particular, summing over SCC diagonal blocks of arbitrary integral A gives global W_A≥13a_A+2c, where a_A total algebraic multiplicity of −4, c number of SCCs containing −4. This extends prior local W15,W28 bounds, but does not assert conjectural W≥15a or unrestricted q34.

## Gram facts and tangent

Let μ_1≥…≥μ_u>0 be positive squared singular values. Exterior power eigenvalue product gives ∏_{i≤a}μ_i≥16^a: wedge^a B has eigenvalue (−4)^a even defective (triangularization), its operator norm equals product of largest a singular values. Thus δ=Σ_{i≤a}μ_i−16a≥0 by AMGM.

P=∏_{i≤u}μ_i is a positive integer. Moreover P≥4. If B full-rank, det B divisible4^a hence P≥16^a. Otherwise corank z≥1 and no empty rows/cols. Choose independent row basis; each of z additional nonzero rows can replace at least one basis row, yielding at least z+1 row bases, similarly column bases. Rank factorization shows every row-basis/column-basis pair has nonzero maximal minor. Cauchy–Binet P=sum squared maximal minors≥(z+1)^2≥4.

Use exact prior two-log Gram auxiliary G(x)=x−1−a0 ln x−c0 ln|x−1| (x>0,x≠1, G(1)=0), a0=1/(4ln2)+1/4, c0=a0−1/2>0. G≥0 by prior proof: on (0,1), G strictly convex with value and derivative zero at .5; on x>1, G≥x−1−(a0+c0)ln x≥0 since a0+c0=1/(2ln2)<1. Strip zeros and ones from monic integer Gram polynomial: Σ G ≤ W−a0 ln P since product of |μ−1| over nonunit positive roots ≥1.

For x>1, G″=a0/x²+c0/(x−1)^2>0. Tangent at16 is global below G on x>1; it is also below G≥0 on 0<x≤1 since slope G′(16)>.95 and value G(16)−15G′(16)<0. Thus Σ_top G≥aG(16)+G′(16)δ. We have G(16)>13, so W>13a. Suppose for contradiction W=13a+1. Then residual G budget
W−aG(16)−a0 ln4
=1−a(G(16)−13)−a0 ln4≤14−G(16)−a0 ln4<.15.
Consequently δ<.15/.95<.16. For any x>1, y=x−1>0, G(x)≥(1−a0)y−c0ln y≥c0(1−ln(c0/(1−a0)))>.22 (ratio<1/3,c0>.110,ln3>1); such a residual nonunit root impossible. Every residual root other than1 lies in (0,1).

All top a roots exceed1. For a1 immediate from top product. Otherwise if one μ≤1, others product≥16^a and their sum≥(a−1)16^(a/(a−1))≥16a−16+16ln16>16a+.16, contradiction (exp t≥1+t, ln16>2). Thus top roots >1 even defective.

## Residual root deficit argument

Let m number of nonunit residual roots x∈(0,1). Their summed deficits ∑(1−x)=15a−W+δ=2a−1+δ=:D. By integer product of |μ−1| and AMGM on top roots, ∏_res(1−x)≥(15+δ/a)^−a.

Suppose m≥4a−1. AMGM and decreasing function (D/m)^m for m>D imply
∏(1−x)(15+δ/a)^a ≤ [(2a−1+.16)/(4a−1)]^(4a−1)(15+.16/a)^a
=2^−(4a−1)(1−.68/(4a−1))^(4a−1) 15^a (1+.16/(15a))^a
≤2(15/16)^a exp(−.68+.16/15)<1.
For the strict comparison, a≥1 gives 2(15/16)^a≤15/8. Set t=.68−.16/15=251/375. Then exp(t)>1+t+t²/2=532501/281250>15/8, since 8·532501=4,260,008 >15·281250=4,218,750. Contradiction. (Monotonic decrease: derivative of m ln(D/m) is ln(D/m)−1<0 for m>D.)

Thus m≤4a−2. Since each deficit<1, m>D or impossible. Residual positive product ≤(1−D/m)^m by AMGM, increasing with m>D (differentiate log, or ln(1−z)+z/(1−z)>0). Hence
P ≤ (16+δ/a)^a[(2a−1−δ)/(4a−2)]^(4a−2)
=4(1+δ/(16a))^a(1−δ/(2a−1))^(4a−2)
≤4 exp(δ/16−2δ)≤4.
P≥4 forces equality, δ=0, m=4a−2 and all residual nonunit roots equal .5 by AMGM equality. A rational noninteger root .5 of monic integer Gram polynomial impossible. Therefore W cannot be 13a+1, and integer W≥13a+2.

## Exact scalar constants

Prior audited W14/W27 exact atanh interval lemmas give ln2 in (.693146,.693148), a0<.611,c0∈(.110,.110675), ln15<4ln2−2/31<2.7081 (atanh lower for ln(16/15)), ln3>1. In particular
G16=14−ln2−c0 ln15>13,
14−G16−a0 ln4=−.5+.5ln2+c0 ln15<.15,
G′16=1−a0/16−c0/15>.95,
G16−15G′16<0 (G16≤14−ln2<14,15G′>14.25),
c0/(1−a0)<1/3, thus G(x>1)>.22.
These have comfortable strict rational margins. Independent hosted interval replay using same 12-term outward atanh primitives returned G16∈[13.007142674,13.007142769], G′16∈[.954454638,.954454641], tangent at1∈[−1.309676941,−1.309676801]; all checks PASS. The additional rational exp lower comparison is exact as above.

## Global sum

Order SCCs block triangular (singleton zero allowed, but no −4 there). Every block B with −4 satisfies no empty rows/cols and local bound for its algebraic a_B. Other SCCs W_B≥0 since integer Frobenius energy≥number rank. Rank A≤sum rank B + number nonzero offdiagonal entries (rank one per entry), and offblock energy≥that count. Thus W_A≥Σ W_B≥13Σ a_B+2c=13a_A+2c. Algebraic multiplicities add in block triangular matrices. No semisimplicity needed, no computer search required for theorem.

This ordinary auxiliary lemma is stronger than the previous generic strict W>13a only by one or more integer units; it is useful for discrete reductions but not enough by itself to settle generic q34. Independent mathematical audits passed. [Exact rational scalar checks](evidence/local-gram-all-multiplicity-check.py) and [native receipt](evidence/local-gram-all-multiplicity-check.log) reproduce the elementary constants; source SHA-256 `2067057a64915e6e525eb7a227ea528084c71acc3ab3f252274302bb1ffee37e`.

Combined with the [rank-bounded q34 theorem](Q34-Rank-Bounded-Subclass.md), any unrestricted q34 counterexample must satisfy 13a+2c<15s, because r1>R forces global W<15s. This is an exclusion of structural regimes, not a proof for arbitrary a,c,s.

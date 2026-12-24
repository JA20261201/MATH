# General stack-transfer thresholds d=8,q≥206 and d=16,q≥1056

JA20261201 and GPT · 25 December 2026 (UTC+8) · Independent research · Unreviewed, no priority claim.

This written proof extends the [stacked-volume quarter-grid bound](Stacked-Volume-Threshold.md). The new numerical certificates use exact rational arithmetic; the full arguments are not end-to-end Lean proofs.

## 1. Common setup and transfer

Let d=2^b, C=dI+A integral n×n, N=d 2^q. Let h be number of Smith factors divisible by N, including zeros, s=dim ker C, H=h−s, E=||A||_F². In orthonormal coordinates ker C ⊕ its complement, write
A=[−dI U;0 X], C=[0 Y], Y=[U;dI+X].
Let a=||U||_F², R=E−d²s=a+||X||², η=a/R. If H=0 then E≥d²h is immediate; assume H>0. R=0 would imply A vanishes on the complement, and transfer below has rank0, contradiction at these q.

For positive integer j, let J=AᵀA^j or J'=AᵀA^j(A−I). Their kernels are respectively ker A^j and ker A^j(A−I) since images of A^j and A^j(A−I) lie in im A. The left multiplier on coker C has kernel killed by d^j or d^j(d+1), respectively: if J(z−Cx)=0, then the polynomial A^j (or A^j(A−I)) kills z−Cx, and modulo im C these polynomials act by evaluation at −d. As d+1 odd, the two-primary loss is the same d^j. Thus the torsion of coker JC or J'C has 2-primary order divisible by 2^{[q−(j−1)b]H}. To see this, let T be the 2-primary torsion subgroup of coker C. The map J(T) → d^j T defined by Jx ↦ d^j x is well defined and onto because the 2-primary kernel is killed by d^j. Each of the H specified finite Smith factors contributes at least 2^{q−(j−1)b} to |d^j T|. The filtered case uses J' in the same argument. The integral kernel implication is separately Lean-verified in [TransposeTorsion.lean](high-precision-lean/TransposeTorsion.lean). If target rank zero its torsion is trivial and this contradicts H>0. For any integral target, its torsion order is bounded by its maximal nonzero singular product.

Let W=im X^j, r=dim W, M=X|W, D=||M−I_W||_F², T=tr M. The nonzero column block of JC is AᵀY X^j, and of J'C is AᵀY(M−I)X^j. AᵀY|W injective because Yw is in im A (w∈W, Yw=C A^j v for a lift v), hence target ranks are r and r'=rank((M−I)X^j), respectively.

Recall top-l singular volume bounds via nuclear AM–GM and Frobenius AM–GM. For l≤r,
sum of top-l singular values of AᵀY|W ≤ d√(lR)+R,
because AᵀY=d[−U;Xᵀ]+[0;VᵀV] where V=[U;X]; first term Frobenius norm d√R, second nuclear norm ≤R.

## 2. Three-case upper bound

Fix 0<η0<1, 0<δ<1, integer j≥3 (parameters below). Let c=1/[2(d+1)] and define
L1=(d+1)²(1−η0)^j,       m1=j+1, c1=c;
L2=(d+1)²δ,               m2=j+2, c2=c;
L3=d²+d+1+d(1−δ),         m3=j+1, c3=[1+d(1−δ)]/(2L3).
For any i define B_i = c_i + (m_i/2) L_i^(1/m_i) exp(−1−2 c_i/m_i).

The elementary maximization used in all cases is
sup_{z>0} [c z+a+(m/2) ln z]/z = c+(m/2) exp(2a/m−1).
Also ln(d+√z)≤ln(d+1)+c(z−1), by concavity or tangent in z.

Case 1: η≥η0. Put z=R/r. Nuclear volume estimate above, together with ||X||_F²=(1−η)R and exterior submultiplicativity, gives target torsion bound [(d+√z) z^{(j+1)/2}(1−η0)^{j/2}]^r. Taking log and tangent gives log order ≤B1 R.

Case 2: η<η0 and D≤δR. Use J' and r', put z=R/r'. Top-r' exterior volume of each factor Y-multiplier, M−I, X^j gives bound [(d+√z) z^{(j+2)/2}√δ]^{r'}. Thus log order≤B2 R.

Case 3: η<η0 and D>δR. Then 2T < (1−δ−η) R+r because ||M||²≤R−a. Put z=R/r, L=1+d(1−δ). Split AᵀY|W vertically into bottom P=Xᵀ|W(dI_W+M)+UᵀU_W and top Q=−dU_W. Nuclear estimate
||P||_*≤√((R−a)(d²r+2dT+R−a))+a≤r√z S0,
where S0=√((1−η)(d²+d+(L−(d+1)η)z))+η√z.
Also ||Q||²≤d² a.

Use the orthogonal stacked-volume inequality proved in the d=4 q38 note:
vol([P;Q])≤α^r exp(euler ||Q||²/(2α²)) whenever α≥||P||_*/r, α>0.
This follows from Hadamard in a basis diagonalizing PᵀP and scalar ln√(x²+y)≤x−1+(euler/2)y. Taking α=√z S0 and multiplying by the r-volume of X^j yields
log order/R ≤ [ln F + ((j+1)/2) ln z]/z,
F=(1−η)^{j/2} S0 exp(euler d² η/(2 S0²)).

For z≥2 use the unconditional baseline with no η saving:
f(z)=[ln(d+√z)+((j+1)/2) ln z]/z.
Writing its numerator as K(z), we have zK'(z)≤(j+2)/2, whereas K(2)≥ln d+((j+1)/2)ln2. In both parameter sets below this is strictly greater than (j+2)/2, so f decreasing for z≥2. Numeric bounds for f(2) are certified below.

For 0<z≤2 the following conditions suffice:
(i) L−(d+1)η0≥0;
(ii) L+d+1−2(d+1)η0≥0 and (d²+d)/(2√(d²+d+2L))>√2;
(iii) euler d²/[(1−η0)(d²+d)]≤j.
Under (i), S0²≥(1−η)(d²+d)≥(1−η0)(d²+d). Under (ii),
∂η S0
=−[d²+d+(L+d+1)z−2(d+1)ηz]/[2√((1−η)(d²+d+(L−(d+1)η)z))]+√z
≤−(d²+d)/(2√(d²+d+2L))+√2<0.
Hence S0≤√(d²+d+Lz). By (iii), the penalty product satisfies (1−η)^(j/2) exp(euler d²η/(2S0²))≤1. Thus F≤√(d²+d+Lz). Its log tangent at z=1 gives log order≤B3 R.

## 3. Parameters, exact certificates

Use d8,b3,j3, η0=28/1000, δ=86/100.
Here L=53/25=2.12. Conditions (i),(ii) follow from L−9η0=1.868>0, L+9−18η0>0 and 72²>8(72+2L), and (iii) from euler<2.719 and 2.719*64<3*(1−.028)*72.
For z≥2, K(2)≥5 ln2>2.5, and f(2)<(2.25+2*.694)/2=1.819 (sqrt2<1.415 and positive Taylor terms give exp2.25>9.415). This is below the desired bound.

Use d16,b4,j4, η0=13/1000, δ=968/1000.
Here L=189/125=1.512. Conditions (i),(ii) follow from L−17η0=1.291>0, L+17−34η0>0, and 272²>8(272+2L); (iii) from 2.719*256<4*(1−.013)*272.
For z≥2, K(2)≥(4+2.5)ln2>3 and f(2)<(2.86+2.5*.694)/2=2.2975 (sqrt2<1.415 and positive Taylor terms give exp2.86>17.415).

Exact root/exp certificates table:
Columns are d, case i, upper rational a_i for L_i^(1/m_i), lower rational b_i for exp(1+2c_i/m_i).
8, 1, 293678/100000, 279484/100000
8, 2, 233667/100000, 277936/100000
8, 3, 293417/100000, 273778/100000
16,1, 307351/100000, 275045/100000
16,2, 255739/100000, 274506/100000
16,3, 307182/100000, 272128/100000

For each row check (a_i)^{m_i}>L_i and sum_{k=0}^{12} (1+2c_i/m_i)^k/k!>b_i using exact rational arithmetic. Then B_i<c_i+(m_i/2)a_i/b_i. All six checks and target comparisons can be reproduced with [exact Fraction arithmetic](evidence/general-stack-constants.py). For d8 the greatest upper bound is <2.157768, which is <200*(6931/10000)/64. For d16 the greatest upper bound is <2.824801, which is <1044*(6931/10000)/256. Both dominate the z≥2 fallback bounds. The elementary ln2>6931/10000 follows from the first four terms of the positive atanh series 2 atanh(1/3); ln2<.694 follows from its geometric tail. exp2.25>9.415 and exp2.86>17.415 follow from Taylor degree≤12 (positive terms).

Consequently the transfer forces [q−(j−1)b]H ln2≤max B_i R (or the smaller z≥2 bound). For d8 q≥206, q−(j−1)b≥200, so R≥64H. For d16 q≥1056, q−(j−1)b≥1044, so R≥256H. Add d²s to obtain E≥d²h in every dimension and codimension. Diagonal deletion gives exact upper bound d²k whenever n≥k.

The strict comparisons also give R> d²H for H>0. As in the quarter-grid case, equality at cost d²k requires A=−dP for an orthogonal rank-k projection P with integral dP. No assertion is made for smaller q or other b absent separate parameter certificates. These new bounds are written proofs, not end-to-end Lean theorems.

# Refined general stacked-volume transfer: d8 q≥205, d16 q≥1055

JA20261201 and GPT · 25 December 2026 (UTC+8) · Independent research · Unreviewed, no priority claim.

This is a complete written refinement of [General-Stacked-Thresholds.md](General-Stacked-Thresholds.md). Keep its setup, left transfer J=AᵀA^j or J'=AᵀA^j(A−I), orthogonal block A=[−dI U;0 X], C=[0 Y], R=E−d²s, a=||U||², η=a/R, W=im X^j, M=X|W, D=||M−I||², T=tr M, H=h−s. The torsion lower bound is 2^{[q−(j−1)b]H} for both multipliers. The unfiltered and filtered ranks are dim W and dim S, S=im X^j(X−I), by the injectivity argument in that note. We refine the filtered case, not its algebraic transfer, to obtain one further bit at d8 and d16.

## A. Exact energy and trace on S

W and S are X-invariant, S⊂W. Since S=(X−I)W, X induces the identity on W/S. Put g=dim W−dim S≥0. The quotient of the entire X-space by W is nilpotent (X^j vanishes in that quotient). Consequently, on the quotient of the X-space by S, X has eigenvalues 1 with algebraic multiplicity g and all others 0. In an orthonormal decomposition S⊕S^⊥, this quotient matrix is the lower-right diagonal block of X. Schur triangularization gives squared Frobenius energy of that block at least g. Thus
tr X|S=T−g, and ||X|S||²≤||X||²−g=R−a−g.
These do not assume orthogonality of the algebraic invariant splitting, and do not claim an integer matrix on an orthogonal quotient lattice. They are ordinary orthonormal-block energy bounds. They remain valid when X has defective +1 eigenvalue. We also have ||U_S||²≤a and ||Xᵀ|S||²≤R−a.

For S replaced by W, use g=0, T=tr X|W, same bounds. The filtered case differs only by g.

## B. Refined logarithm bounds

Set η0 and δ (values below). Case 1, η≥η0, unchanged from prior note: scalar B1=c+(j+1)/2 exp((ln[(d+1)²(1−η0)^j]−2c)/(j+1)−1), with c=1/[2(d+1)].

For η<η0 use stacked-volume lemma (proved in q38 note) with bottom P=Xᵀ|S(dI_S+X|S)+UᵀU_S and top Q=−dU_S for filtered transfer, or replace S with W for unfiltered transfer. Let r be dimension of the space used (S or W), z=R/r. Put δ'=D/R. The identity defining D on W gives 2T≤R−a+dim W−D; subtracting 2g yields
2tr X|S≤R−a+r−g−D.
Thus bottom nuclear norm ≤√((R−a)(d²r+2d(T−g)+R−a−g))+a. Dropping the favorable −(d+1)g term yields ||P||_*≤r√z S0, where
S0=√((1−η)(d²+d+(L−(d+1)η) z))+η√z,
L=1+d(1−δ').
Top squared Frobenius energy ≤d²a. The stacked inequality bounds its r-volume by (√z S0)^r exp(euler ||Q||²/(2r z S0²))^r. Multiply by exterior r-volume of X^j, at most [(1−η)z]^{jr/2}, and (filtered only) by exterior r-volume of M−I on W, at most (δ' z)^{r/2}. So
log order/R ≤ [ln F+ ((j+1)/2)ln z]/z in unfiltered case;
log order/R ≤ [ln F+ ((j+2)/2)ln z + (1/2)ln δ']/z in filtered case;
F=(1−η)^{j/2} S0 exp(euler d²η/(2 S0²)).
If δ'=0 in filtered case, rank is zero, contradiction to H>0 at these precision thresholds.

For z∈(0,2] and L∈[1,d+1], the following uniform parameter conditions hold in both sets below:
L−(d+1)η0>0;
L+d+1−2(d+1)η0>0;
(d²+d)/(2√(d²+d+2(d+1)))>√2;
euler d²/[(1−η0)(d²+d)]<j.
Exactly as in the preceding note, these imply S0 decreasing in η for η∈[0,η0], and S0²≥(1−η0)(d²+d), so F≤√(d²+d+Lz). In filtered case δ'≤δ≤1, product δ'(d²+d+[1+d(1−δ')]z) is increasing in δ' on [0,1], derivative d²+d+(1+d−2dδ')z≥d²+d−2(d−1)>0. Thus filtered bound may replace δ' by δ. In unfiltered case δ'>δ, replace L by larger coefficient at δ. (If δ'>1, use L actual may be negative, so first make this replacement before applying the uniform parameter conditions: the bottom nuclear estimate only becomes larger and now L=1+d(1−δ)∈[1,d+1].)
Let
L3=d²+d+1+d(1−δ), c3=[1+d(1−δ)]/(2L3).
By tangent ln√(d²+d+[1+d(1−δ)]z)≤(ln L3)/2+c3(z−1),
Case 2 (D≤δR, filtered): B2'=c3+(j+2)/2 exp((ln(δ L3)−2c3)/(j+2)−1).
Case 3 (D>δR, unfiltered): B3=c3+(j+1)/2 exp((ln L3−2c3)/(j+1)−1).
Then log order≤B_i R.

For z≥2 use prior unconditional baseline; in filtered case δ'≤δ≤1, use [ln(d+√z)+((j+2)/2)ln z]/z, which also bounds unfiltered. Its numerator derivative times z is ≤(j+3)/2, while numerator at2 exceeds ln d+((j+2)/2)ln2. In both parameter sets this lower bound > (j+3)/2. Therefore decreases on z≥2. For d8 j3, f(2)<(2.25+2.5*.694)/2=1.9925; for d16 j4, f(2)<(2.86+3*.694)/2=2.471. Both smaller than B_i bounds.

## C. Parameter choices and exact arithmetic

Set d8,b3,j3,η0=31/1000,δ=954/1000. Uniform conditions above follow from d+1=9, L≥1 so L−9η0≥.721>0, (72)²>8(72+18), and 2.719*64<3*(1−.031)*72. Remaining inequalities obvious by positivity.

Set d16,b4,j4,η0=13/1000,δ=1. Uniform conditions follow from L−17η0≥.779>0, (272)²>8(272+34), and 2.719*256<4*(1−.013)*272.

To check B_i use a_i upper bound for root R_i^(1/m_i) and b_i lower bound for exp(1+2c_i/m_i), i.e. B_i<c_i+(m_i/2)a_i/b_i. Here for case1 R1=(d+1)^2(1−η0)^j,m1=j+1,c1=1/[2(d+1)]; case2 R2=δ L3,m2=j+2,c2=c3; case3 R3=L3,m3=j+1,c3 as above.

Columns: d, case i, a_i numerator over 10^6, b_i numerator over 10^6.
8,1,2929977,2794848
8,2,2338897,2728437
8,3,2926690,2730982
16,1,3073501,2750450
16,2,2546990,2719941
16,3,3070666,2720273

Each comparison is exact: a_i^{m_i}>R_i and sum_{k=0}^{12}(1+2c_i/m_i)^k/k!>b_i. (Reproduced by [exact rational arithmetic](evidence/refined-stack-constants.py).) Consequently max B_i <2.152648 for d8 and <2.823852 for d16. Use ln2>69314/100000 (five atanh terms: 2∑_{k=0}^4 (1/3)^{2k+1}/(2k+1)>.69314). Then max B_i <199*.69314/64 for d8; max B_i <1043*.69314/256 for d16. Both dominate respective z≥2 fallback bounds.

Transfer forces [q−(j−1)b]H ln2≤B R with those maxima. For d8 q≥205 gives q−6≥199, so R≥64H. For d16 q≥1055 gives q−12≥1043, so R≥256H. Adding d²s proves E≥d²h; diagonal deletion realizes F_k=d²k for every n≥k.

Strictness for H>0 also gives the equality characterization A=−dP, with P an orthogonal rank-k projection and dP integral. The complete matrix and group arguments remain written proofs. The scalar logarithmic inequality used for the stacked-volume estimate has separately been verified in [StackedVolume.lean](high-precision-lean/StackedVolume.lean); the transpose transfer lemma is separately verified in [TransposeTorsion.lean](high-precision-lean/TransposeTorsion.lean).

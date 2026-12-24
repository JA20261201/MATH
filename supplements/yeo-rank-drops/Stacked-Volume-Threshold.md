# Stacked-volume improvement: uniform q≥38 saturation for d=4

JA20261201 and GPT · 25 December 2026 (UTC+8) · Independent research · Unreviewed, no priority claim.

This sharpens the previously audited left-multiplier threshold q≥39. Let A,C=dI+A be integral n×n matrices, d=4, N=2^{q+2}. Let h count Smith factors of C divisible by N (including zero factors), let s=dim ker C, E=||A||_F². It suffices to prove E≥16h for q≥38. If h=s this follows from AP=−4P for the orthogonal projection P onto ker C. Otherwise write H=h−s>0.

## 1. Orthogonal block decomposition and transfer

Use an orthonormal decomposition ker C ⊕ (ker C)^⊥. In these bases write
A=[−4I U;0 X], C=[0 Y], Y=[U;4I+X].
Here Y is injective. Set a=||U||_F², R=E−16s=a+||X||_F²>0, η=a/R. For J=AᵀA², the map coker C→coker(JC) by [z]↦[Jz] is well defined. Its kernel is killed by 16: if J(z−Cx)=0 then A²(z−Cx)=0, since A²v lies in im A and ker Aᵀ=(im A)^⊥. The polynomial A² is congruent to 16I modulo im C. Thus 2^{(q−2)H} divides the order of the 2-primary torsion of coker(JC). More explicitly, let T be the 2-primary torsion subgroup of coker C. The map J(T) → 16T given by Jx ↦ 16x is well defined and surjective because the kernel is killed by 16. Each of the H finite factors divisible by N contributes at least 2^{q−2} to |16T|. For the filtered multiplier J'=AᵀA²(A−I), the same argument gives a kernel killed by 80, with the same 2-primary loss, because ker J'=ker A²(A−I) and polynomial evaluation at −4 is −80. Multiplication by 5 is invertible on T, hence 80T=16T. The explicit integer-vector kernel transfer is proved in [TransposeTorsion.lean](high-precision-lean/TransposeTorsion.lean).

We have JC=Aᵀ C A², with only nonzero column block AᵀY X². Let W=im X² and r=dim W. Its rank is r: Y is injective, and for v in W, Yv=C A²w in im A, so AᵀYv=0 implies v=0. If r=0 the torsion of target is trivial, contradiction for q≥38. For J'C, the column block is AᵀY (X−I)X², and rank r'=dim im (X−I)X² by the same injectivity. Zero rank is similarly impossible. Any integral rank-l target has torsion order equal to the gcd of its maximal minors, bounded by its nonzero singular product.

For matrices P,Q, write ||P||_* for the nuclear norm. We use ||PQ||_*≤||P||_F||Q||_F; top-l singular product≤(top-l nuclear sum/l)^l; exterior-power submultiplicativity; and top-l singular product≤(||P||_F²/l)^{l/2}. These follow by Cauchy–Schwarz, AM–GM and exterior powers.

## 2. Two baseline cases

For any l≤dim W, the top-l singular sum of AᵀY|W is ≤4√(lR)+R. Indeed, letting V=[U;X], we have
AᵀY=4[−U;Xᵀ]+[0;VᵀV].
The first block has Frobenius norm 4√R, the second nuclear norm ≤R. Therefore its top-l singular product is at most (4√(R/l)+R/l)^l.

Case 1: η≥1/20. With z=R/r, exterior-power submultiplicativity gives
torsion order of JC ≤[(4+√z)z^{3/2}(1−η)]^r,
because the r-volume X²≤(||X||_F²/r)^r=((1−η)z)^r. Concavity gives ln(4+√z)≤ln5+(z−1)/10. Hence log torsion ≤B1 R where
B1=1/10+(3/2) exp((2/3)(ln(19/4)−1/10)−1).
Indeed for positive z, (c z +a+ (j/2) ln z)/z≤c+(j/2)exp(2a/j−1) by elementary one-variable maximization.

Case 2: η<1/20 and D=||M−I_W||_F²≤3R/4, where M=X|W:W→W. Use J' and rank r'. Commutation gives AᵀY|W(M−I)X²; each factor's top-r' volume yields
torsion order ≤[(4+√z) z²√(3/4)]^{r'}, z=R/r'.
Thus log torsion ≤B2 R, with
B2=1/10+2 exp((ln(75/4)−1/5)/4−1).

## 3. Stacked determinant lemma

For any matrices P,Q with the same l columns, and any real α>0 with ||P||_*≤lα,
vol_l([P;Q]) ≤ α^l exp(euler ||Q||_F²/(2α²)),
where euler=exp(1). Proof: orthogonally diagonalize PᵀP; Hadamard's determinant inequality bounds the squared volume by ∏(p_i²+q_i²), with p_i singular values of P and sum q_i²=||Q||_F². Scalar inequality
ln√(x²+y)≤x−1+(euler/2)y (x,y≥0)
is verified by maximizing the difference over y≥0. If x²≥1/euler, the maximum is at y=0 and is ln x−x+1≤0; otherwise y=1/euler−x² gives −x+(euler/2)x²≤0 because √euler/2<1. Apply with x=p_i/α, y=q_i²/α² and sum. The zero-volume case is immediate. This is crucial: the penalty from the orthogonal upper block is quadratic in its Frobenius energy, not linear in its Frobenius norm.

## 4. Remaining case

Assume η<1/20, D>3R/4. On W, put T=tr M. Since ||M||_F²≤R−a,
2T=||M||_F²+r−D < (1/4−η)R+r.
Write AᵀY|W as the vertical stack with bottom P=Xᵀ|W (4I_W+M)+UᵀU_W and top Q=−4U_W (here Xᵀ|W maps W into the whole complement and U_W is U restricted to W). The nuclear bound
||P||_* ≤ √((R−a)(16r+8T+R−a))+a
follows from Frobenius Cauchy–Schwarz for Xᵀ|W,4I_W+M, and UᵀU_W. Also ||Q||_F²≤16a.

Let z=R/r and
S0(η,z)=√((1−η)(20+(2−5η)z))+η√z.
The preceding inequalities give ||P||_*≤r√z S0. Apply the stacked lemma with α=√z S0, then multiply by the r-volume of X². The resulting log torsion bound is
log torsion / R ≤ [ln F(η,z)+(3/2)ln z]/z,
where F=(1−η)S0 exp(8 euler η/S0²).

For z≥2 we instead use the unconditional baseline F≤4+√z (before multiplying by the eta savings): the function [ln(4+√z)+(3/2)ln z]/z decreases for z≥2 because z times the derivative of its numerator is at most 2, while the numerator at z=2 exceeds 2. Its value at 2 is <1.375.

For 0<z≤2, S0²≥20(1−η)≥19. Furthermore for 0≤η≤1/20,
∂η S0=−(20+7z−10ηz)/(2√((1−η)(20+(2−5η)z)))+√z
≤−2−(13/20)z+√z
≤−2+5/13 <−8/5.
Here the denominator is <10, and the last inequality follows by maximizing −(13/20)z+√z over z≥0. Hence
S0≤√(20+2z)−(8/5)η ≤√(20+2z) exp(−(8/25)η),
since √(20+2z)≤√24<5 and 1−w≤exp(−w). Combining 1−η≤exp(−η), exp(8euler η/S0²)≤exp((8euler/19)η), and 8euler/19<1.145 (euler<2.719), the total multiplicative correction is ≤exp((−1−.32+1.145)η)≤1. Thus F≤√(20+2z). Tangent ln√(20+2z)≤(ln22)/2+(z−1)/22 yields
log torsion ≤B3 R, B3=1/22+(3/2) exp((ln22−1/11)/3−1).
This also dominates 1.375.

## 5. Exact numerical certificates and conclusion

All constants are <36 ln2/16. For reproducibility, use ln2>6931/10000 from the positive terms of 2 atanh(1/3). The following inequalities are exact rationals:
- Cube root of 361/16 <282572/100000 (compare cubes); exp(16/15)>290567/100000 from Taylor terms degree 0 through12. Consequently B1<1/10+(3/2)(282572/290567)<1.558728.
- Fourth root of 75/4<2081/1000 (compare fourth powers), exp(21/20)>285765/100000 from Taylor degree≤12. This gives B2<.1+2(2.081)/(2.85765)<1.557; or use sharper exact root bounds if desired.
- Cube root22<2803/1000, exp(34/33)>2801/1000 via Taylor degree≤12; B3<1/22+1.5*2.803/2.801<1.547.
- At z=2 baseline <1.375: sqrt2<1.415; ln(4+sqrt2)<1.69 and ln2<.694, so half[1.69+1.5*.694]=1.3655<1.375. The elementary logarithm comparisons follow by positive Taylor for exp(1.69)>5.415 and atanh geometric tail for ln2<.694. Numerator>2 follows ln(4+sqrt2)>ln4>1.38 plus 1.5 ln2>1.03.

The exact comparisons are reproduced in [stacked-volume-constants.py](evidence/stacked-volume-constants.py). Each bound is strictly below 36×0.6931/16=1.559475.

In every case, the transfer implies (q−2)H ln2≤log torsion≤B R with B<36 ln2/16. For q≥38, obtain R≥16H (strict when H>0), hence E=16s+R≥16h. Diagonal deletion provides sharp upper cost 16k in every dimension n≥k.

When the cost is exactly 16k, strictness for H>0 forces s=h=k and R=0; hence A=−4P for an orthogonal rank-k projection P with integral 4P. Conversely such projections achieve equality. This is a written proof, with the integer-matrix transfer lemma separately formalized. The volume bounds and finite-group argument are not yet end-to-end Lean verified; no priority claim is made. The new stacked-volume estimate is independently reusable for other polynomial transfer bounds.

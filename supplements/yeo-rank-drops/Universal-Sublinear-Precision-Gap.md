# Universal saturation with sublinear additive precision gap

JA20261201 and GPT · 25 December 2026 (UTC+8) · Independent research · Unreviewed, no priority claim.

Two independently reviewed written asymptotic theorems. The stronger polynomial-saving variant in the final section gives an overhead O(d^(7/8)/b^(1/8)+b²) for explicit b≥300. It combines the higher-power norm-aware group estimate, quotient-chain nil entropy, and adjacent-power entropy with a new discriminant-based trace argument. No numerical certificate, no individual finite q claims, no Lean verification.

For d=2^b with b≥300 (so ell=ln d>200), define
K_d = 1+40 d ell^(−1/4),
B_* = (1/2) ln(d²+K_d),
c_* = K_d/[2(d²+K_d)],
L_* = B_*−c_*,
m=floor(2L_*)/2, j=2m−1.
Then the unrestricted all-dimension saturation threshold
q ≥ j b + ceil(d² B_*/ln2)
suffices for F_k=d²k whenever n≥k. In particular this is
bd²+O(d/b^(1/4)+b²)=bd²+o(d).
The explicit b≥300 range is deliberately conservative to avoid fragile finite constants. For smaller d use the previous [universal bd²+O(d) theorem](Universal-Adjacent-Power-Saturation.md) or tighter dedicated finite thresholds. This is not the ideal cutoff bd².

## 1. Coarse rank-energy estimates

Assume contradiction E<d²h. Use earlier notation s=dim ker C, H=h−s>0, R=E−d²s<d²H, A=[−dI,U;0,X], eta=||U||²/R, A0=1−eta=||X||²/R. Both i=j and i=j+1 unfiltered transfers have positive rank r_i and normalized log torsion lower strictly >B_*≥ell because q−jb≥d² B_*/ln2. Put rho_i=r_i/R.

Since log(1+t)≥t/(1+t), L_*≥ell. Also B_*−ell≤K_d/(2d²)<21/d because ell>200. Hence m∈[ell−1/2,ell+21/d], j≥2ell−2≥ell, and m_i=(i+1)/2∈[ell−1,ell+1] for i=j,j+1. The old nuclear baseline tangent uses c0=1/[2(d+1)], L0=ln(d+1)−c0, and gives U_i=c0+rho_i(L0−m_i ln rho_i), with optional additional term (i/2)rho_i ln A0 from X energy. Here |L0−m_i|≤2 since L0 lies between ell and ell+1/d.

Dropping eta saving, U_i>ell. Let f(t)=t ln t−t+1. Subtract ell to get
m_i f(rho_i)<2|rho_i−1|+1/d.
For rho_i≥2, the convex secant f(rho_i)/(rho_i−1)≥f(2)=2ln2−1>1/3. Since m_i≥199 this contradicts the preceding inequality. For rho_i≤1/2, secant f(rho_i)/(1−rho_i)≥2f(1/2)=1−ln2>1/4, again impossible. Therefore 1/2<rho_i<2. On this interval f(t)≥(t−1)²/4 by f''(t)=1/t≥1/2. Solving the resulting quadratic gives |rho_i−1|<8/m_i+2/sqrt(m_i d)≤10/m_i≤12/ell, as d≥m_i. Hence U_i−ell≤2|rho_i−1|+1/d≤25/ell.

The unfiltered baseline including energy saving and ln A0≤−eta gives eta≤(25/ell)/(i rho_i/2)≤100/ell², using i≥ell and rho_i>1/2. In particular A0>0.99. These estimates use only unfiltered transfer lower >ell, so apply independently to both ranks without further assumptions.

## 2. Small spectral rank deficit from quotient-chain entropy

Let a be algebraic multiplicity of −d. If a≥h, Schur E≥d²a contradicts E<d²h; otherwise a<h. Let g=(a−s)/R, x=X_even/R, y=X_odd/R, v=||N||²/R (generalized zero-primary restriction of X), z=J_j/R (rank N^j), rho=r_j/R. Let m_e,m_o count even/odd irreducible residual roots with multiplicity after removing zero and −d. Standard Schur energy gives
d²g+x+y+v≤A0.
The higher-power norm-aware theorem with q'=q−(j−1)b≥bd², alpha=ell, beta=(1/2)ln(d²+d+1), gives necessary
d² T g + C x + z ≥ T,
T=q'/(bd²)≥1, C=beta/[ln2*b(1+2b alpha/q')]≤1+1/(d ell).
Last inequality follows beta=ell+(1/2)ln(1+1/d+1/d²)≤ell+1/d, denominator≥ell.

Use quotient-chain entropy from [Quotient-Chain-Nil-Entropy.md](Quotient-Chain-Nil-Entropy.md), with U_j above dropping eta (valid independent Y upper). Its δ=U_j−req_j≤25/ell, since req_j≥ell. The improved all-j factor penalty gives
z≤(rho/A0)v+sqrt(rho*δ/j).
As v≤A0, rho<2, j≥ell, |rho−1|≤12/ell and eta≤100/ell²,
z−v≤|rho−A0|+sqrt(50)/ell≤12/ell+100/ell²+8/ell≤21/ell.
This is where quotient-chain entropy removes a square-root loss in ell.

Because T≥1 and d²g≤A0≤1, the characteristic necessity implies 1≤d²g+C x+z. Comparing with energy gives
y≤z−v+(C−1)x≤22/ell.
Also rank X^j = J_j+(a−s)+m_e+m_o (nonzero primary unchanged by powers). By AMGM and integer root products, m_o/R≤y, m_e/R≤x. Thus normalized even energy-over-degree
w=x−m_e/R≥0
satisfies w=x−rho+z+g+m_o/R ≤ 1−rho+z−v−(d²−1)g ≤33/ell<1/4.
This says the even residual roots collectively have mean-square energy very close to their degree, while odd residual energy is small.

## 3. Discriminant trace lemma

Let monic irreducible even-constant integer factors f_i of the residual characteristic polynomial be counted with multiplicity (so each occurrence is treated separately). Degree M_i, distinct complex roots lambda, energy-over-degree W_i=sum |lambda|²−M_i, total M=sum M_i, W=sum W_i. Then W_i≥ln|f_i(0)|²≥2ln2>1 by log t≤t−1; thus number N_f of occurrences ≤W. Also M≤R, W=wR≤R. If W=0 there are no factors, trace zero; assume 0<w<1/4.

For a single occurrence, map each root to the closed unit disk by z_lambda=lambda if |lambda|≤1 and z_lambda=1/conj(lambda) otherwise. Set M_lambda=max(1,|lambda|). For any pair,
|lambda_i−lambda_j|/(M_lambda_i M_lambda_j) ≤ |1−z_i conj(z_j)|.
For both roots inside, this is the elementary disk inequality |z_i−z_j|≤|1−z_i conj(z_j)| (difference of squares (1−|z_i|²)(1−|z_j|²)≥0). Both outside reduce to the same inequality upon inversion (normalized pair distance equals |z_i−z_j|); one inside/one outside gives equality directly. For any |u|≤1 and real 0<t<1, |1-u|≤2|1-tu|/(1+t). Indeed 4|1-tu|²−(1+t)²|1-u|² has constant 3−2t−t², |u|² coefficient 3t²−2t−1≤0, and Re u coefficient 2(1−t)²≥0; bound |u|²≤1 and Re u≥−1 to get nonnegative.

The discriminant of the irreducible integer polynomial is a nonzero integer, so sum over ordered unequal pairs ln|lambda_i−lambda_j|≥0. Set L_i=sum ln M_lambda, c_t=ln(2/(1+t)), l_t=ln(1/(1−t)). The two pair inequalities give
0 ≤ 2(M_i−1)L_i+M_i(M_i−1)c_t+ sum_{a≠b} ln|1−t z_a conj(z_b)|.
The absolutely convergent log series yields
sum_{a,b} ln|1−t z_a conj(z_b)|=−sum_{k≥1} t^k |sum_a z_a^k|²/k≤−t |sum z_a|².
Removing diagonal terms costs at most M_i l_t since ln(1−t|z_a|²)≥ln(1−t). Therefore
t |sum z_a|²≤2(M_i−1)L_i+M_i(M_i−1)c_t+M_i l_t.

For x_lambda=|lambda|²≥1, x_lambda−1−ln x_lambda≥(x_lambda−1)²/(2x_lambda) by integrating derivative (x−1)/x. The sum over all roots of x_lambda−1−ln x_lambda is ≤W, since the total ln x_lambda≥0 by integer constant terms and every summand nonnegative. Cauchy therefore gives
sum L_i = sum_{x_lambda≥1}(1/2)ln x_lambda ≤ (1/2)sum_{x_lambda≥1}(x_lambda−1) ≤ sqrt(W(M+W)/2) ≤R sqrt w.
Also sum |lambda−z_lambda| over outside roots =sum (x_lambda−1)/sqrt x_lambda ≤sqrt(2MW).
Taking square roots in the discriminant estimate, summing across occurrences, and applying Cauchy on the three terms gives aggregate absolute trace upper (in fact sum of orbit trace magnitudes)
|T_even|/R ≤ t^(−1/2)[sqrt(2M sum L_i)/R+(M/R)sqrt(c_t)+sqrt(M N_f l_t)/R]+sqrt(2MW)/R.

Choose t=1−sqrt w≥1/2. Then c_t=−ln(1−sqrt(w)/2)≤sqrt w; w l_t=(w/2)ln(1/w)≤sqrt w by ln u≤u−1 with u=1/sqrt w. As M≤R and N_f≤W=wR, this gives
|T_even|/R≤sqrt2*(sqrt2+2) w^(1/4)+sqrt2*w^(1/2) <7 w^(1/4).
This proof avoids any external equidistribution theorem and handles repeated factors by separate discriminants.

Odd residual trace magnitude ≤X_odd (root product gives degree≤sum squared moduli, then Cauchy), and the extra −d eigenvalues contribute nonpositively. Thus tau=tr X/R has positive part bounded by
tau_+≤7 w^(1/4)+y ≤7*(33/ell)^(1/4)+22/ell ≤20 ell^(−1/4).
For last inequality, 33^(1/4)<5/2, and ell≥200 implies 22 ell^(−3/4)≤22/sqrt(200)<2, so sum <19.5. This is the sublinear trace estimate.

## 4. Sharpened stack and adjacent-power contradiction

For i=j,j+1 put Z=1/rho_i∈(1/2,2). The unfiltered orthogonal [stacked estimate](Rank-Norm-Dual-Q36.md) has bottom nuclear scalar
S0=sqrt[A0(d²+(A0+2d tau) Z)]+eta sqrt Z.
Replace tau by tau_+ and then upper bound A0+2d tau_+ by K_d−eta. This gives S(eta)=sqrt[(1−eta)(d²+(K_d−eta)Z)]+eta sqrt Z. For eta∈[0,100/ell²], K_d−eta>0, derivative
S' = −[d²+(K_d+1−2eta)Z]/[2 sqrt((1−eta)(d²+(K_d−eta)Z))]+sqrt Z
≤ −d²/(2 sqrt(d²+2K_d))+sqrt2 <0.
The last strict comparison follows d^4>8(d²+2K_d) using K_d≤1+40d and d≥128 (certain since ell>200). Hence S≤sqrt(d²+K_d Z). Also S²≥(1−eta)d². In stacked bound choose enlarged scalar S and drop bottom nuclear ratio term; penalty product
(1−eta)^(i/2) exp(euler d² eta/(2 S²))
≤exp[−i eta/2+euler eta/(2(1−eta))]≤1
since i≥ell>200, eta<.01, euler<3.

Therefore both unfiltered normalized log uppers may be sharpened to
[ (1/2)ln(d²+K_d Z)+(i+1)ln Z/2 ]/Z.
Concavity tangent of first log at Z=1 gives c_*+rho_i[L_*−m_i ln rho_i]. Both lower transfers exceed B_*=c_*+L_*. The adjacent-power entropy proof from [Universal-Adjacent-Power-Saturation.md](Universal-Adjacent-Power-Saturation.md) applies verbatim with c_*,L_*,m (m≥3): rank r_j≥r_{j+1}, grouped singular volumes charge j and j+1 power losses, and eta cancellation above only drops factor A0 saving, not KL loss. This proves contradiction. In particular no need to combine quotient-nil KL and adjacent-rank KL simultaneously: the former was used earlier only to establish the coarse trace; the latter applied now to the sharpened independent upper.

Thus E≥d²h whenever q≥jb+ceil(d²B_*/ln2); diagonal deletion attains F_k=d²k. Finally
d²B_*/ln2 = bd²+(d²/(2ln2))ln(1+K_d/d²) ≤ bd²+K_d/(2ln2)
=bd²+O(d ell^(−1/4)).
Since j≤2ell+O(1), jb=O(b²). This proves bd²+O(d/b^(1/4)+b²)=bd²+o(d), uniformly in dimension and rank target. All estimates analytic; conservative explicit b≥300 covers the stated constants.

## Stronger polynomial-saving variant by wide-bracket rank control

This addendum gives a stronger version with no different algebraic assumptions. It replaces only coarse rank-energy estimates and constants in Sections 1–2, retaining the discriminant lemma and final sharpened stack/adjacent proof. For b≥300, set
K_d=1+48d(d ell)^(−1/8),
B_*=(1/2)ln(d²+K_d), c_*=K_d/[2(d²+K_d)], L_*=B_*−c_*,
m=floor(2L_*)/2, j=2m−1.
Take q≥(j+1)b+ceil(d² B_*/ln2), just one extra b compared to the earlier statement. Then unrestricted saturation holds and the asymptotic sufficient threshold is
bd²+O(d^(7/8)/b^(1/8)+b²).
This is a polynomial saving in the additive precision gap. It has the same conservative d range and does not claim exact finite cutoff.

Proof modifications:

As above L_*≥ell and B_*−ell≤K_d/(2d²)<25/d, so m∈[ell−1/2,ell+25/d]. Consider bracketing powers i_−=j−1 and i_+=j+2, as well as intermediate j,j+1. Since q−(i_+−1)b=q−(j+1)b≥d² B_*/ln2, all four transfers have normalized lower >ell. The old baseline uses L0=ln(d+1)−1/[2(d+1)], base B0=ln(d+1), epsilon=B0−ell=ln(1+1/d)≤1/d. Put m_-=(i_-+1)/2=m−1/2, m_+=(i_++1)/2=m+1. Then the linear excess coefficients a=L0−m_-, a'=m_+−L0 satisfy 1/3≤a,a'≤2: lower bounds from a≥1/2−25/d, a'≥1/2−1/d; upper from m_-≥ell−1, m_+≤ell+1+25/d and L0∈[ell,ell+1/d]. All powers i≥ell (since ell>200).

Let x=r_{i_-}/R≥y=r_{i_+}/R>0. Both scalar baseline estimates U_-,U_+ exceed ell. The old coarse proof gives 1/2<x,y<2 (m_i≥ell−1, |L0−m_i|≤2). Let Delta=x−y; let s be distance from interval [y,x] to 1 (zero if it contains 1). If x≤1, U_-−B0=a(x−1)−m_- f(x)≤−a(1−x), so lower >B0−epsilon implies s<epsilon/a≤3epsilon; if y≥1 similarly s<epsilon/a'≤3epsilon. Thus always |x−1|,|y−1|≤s+Delta≤3epsilon+Delta.

Consequently the two scalar excess budgets above ell satisfy
U_-−ell≤epsilon+2|x−1|≤7epsilon+2Delta,
U_+−ell≤epsilon+2|y−1|≤7epsilon+2Delta.
Group top singular energies exactly as adjacent-power proof, but use these two more separated powers. With p=y/x≥1/4 and u=top-r_{i_+} fraction of ||X||², first normalized loss is (i_-/2)x KL(p||u), second is (i_+/2)y(-ln u). This follows from exterior volume submultiplicativity for each integer power; adjacency is not required.

If Delta≥7epsilon>0, then 0<p<1, 0<u<1 (positive transfer rank and nonzero volume). Second loss budget gives 1−u≤3Delta/[(i_+/2)y], hence Delta/[x(1−u)]≥(i_+/2)p/3≥ell/24>8. As before first KL≥Delta[ln(Delta/[x(1−u)])−1]>Delta, because ln8=3ln2>2. First loss then >(i_-/2)Delta≥ell Delta/2>3Delta, contradicting its budget ≤3Delta. Therefore Delta<7epsilon. Every intermediate normalized rank rho_i, i=j,j+1 lies in [y,x], so |rho_i−1|≤s+Delta<10epsilon≤10/d.

For intermediate j, baseline U_j−ell≤epsilon+2|rho_j−1|≤21/d. Energy-saving factor gives eta≤(21/d)/(j rho_j/2)≤84/(d ell), as rho_j>1/2 and j≥ell. Quotient-chain nil entropy gives
z−v≤|rho_j−A0|+sqrt(rho_j δ/j)≤10/d+84/(d ell)+sqrt(42/(d ell))≤20/sqrt(d ell),
using ell≥200 and d≥ell. Same norm-aware characteristic and rank comparison as Section 2 then gives y_odd≤21/sqrt(d ell), normalized even energy-over-degree w≤30/sqrt(d ell)<1/4. Discriminant trace lemma (Section 3) implies
tau_+≤7 w^(1/4)+y_odd≤7*(30)^1/4 (d ell)^−1/8+21(d ell)^−1/2≤24(d ell)^−1/8
because 30^(1/4)<5/2 and d ell≥256 gives (d ell)^−3/8≤1/8.

Thus A0+2d tau_+≤K_d−eta for the new K_d. Section 4 sharpened stack proof applies unchanged: K_d≤1+48d; d^4>8(d²+2K_d) for d≥128; eta<.01 and i≥ell guarantee cancellation. Adjacent-power contradiction for j,j+1 (whose lower transfers exceed B_*) closes. Finally d²B_*/ln2≤bd²+K_d/(2ln2)=bd²+O(d^(7/8) ell^−1/8), and (j+1)b=O(b²). This proves the stronger universal polynomial-saving statement. No individual finite q claim and no numerical certificate needed.

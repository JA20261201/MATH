# Active half-root resultant constraint from full integral Gram (j=1)

JA20261201 and GPT · 25 December 2026 · Independent research, not peer reviewed. No priority claim.

Independently audited ordinary-math strengthening of direct active-lattice rational two/three-log lower. No full q34 theorem. It identifies actual half-root multiplicity using the full integral Gram rather than allowing arbitrary rational compression. All notation below normalized by R where indicated.

## 1. The unrestricted two-log coefficient can be sharp

d=4, A=[[1,−1,−12],[−1,1,12],[1,0,−6]], C=A+4I. Let k=(2,−2,1), v=(1,1,0), w=(1,−1,0). Ck=0 and rank C=2 (top-left minor24). Av=e3, Aw=k, Ae3=−6k. Thus CA kills span(w,e3)=v^⊥ and CA v=C e3=(−12,12,−2) is nonzero. Hence E1=(ker CA)^⊥=span v. Its primitive basis v has norm sqrt2, D1²=2; compressed Gram T=(A|E1)ᵀ(A|E1) has sole eigenvalue ||Av||²/||v||²=1/2. Therefore ln D1=(ln2)(r1−tr T), exact equality in rational two-log direct lower. The example has large overall energy and is not near q34 defect or a counterexample to rank-drop.

A scalar resultant-only auxiliary valid for all positive rational roots without half-root treatment cannot improve the two-log denominator coefficient unconditionally: at x=1/2 any integral polynomial of degree l not vanishing there has absolute value >=2^(−l). In a scalar inequality x−1−Σ α_i ln|f_i(x)|>=0 with nonnegative weights α_i and integral polynomials f_i, evaluation at 1/2 forces Σ α_i deg f_i >=1/(2 ln2), the common denominator charge per polynomial being its degree. If an f_i vanishes at half one may strip that rational root, but the example shows its worst denominator cost is actually realized by active compression. Additional structural information is needed; below links it to effective full-Gram deficit and cross energy.

## 2. Exact full-Gram Schur determinant

Let d=4, C=dI+A, K=ker C, V=K⊥, A=[−dI,U;0,X], R=||U||²+||X||²>0. Z1=ker X, W=K1=K⊕Z1=ker CA, E=W⊥⊂V. Split U0=U|Z1, UE=U|E. Let T=(A|E)ᵀ(A|E)=X_EᵀX_E+UEᵀUE positive definite, r=dim E=rank X, b1=r/R, η0=||U0||²/R, ηE=||UE||²/R. Then tr T/R=1−η0. Put G=b1−1+η0=(r−tr T)/R (can be negative outside counterexample domain). D1=primitive determinant of Λ_E and L1=ln D1/R≥0. Exact direct lattice map A|E gives det T>=D1^(−2), so (ln det T)/R>=−2L1.

Write A_W=[−dI,U0;0,0] as restriction to W. Its nonzero Gram eigenvalues are the eigenvalues of D=d²I_K+U0U0ᵀ, all >=d². The full Gram AᵀA in W⊕E coordinates has blocks A_Wᵀ A_W, B=A_Wᵀ UE (regard UE embedded into K), Bᵀ,T. At t=1/2, Schur complement factors the absolute determinant of 2 AᵀA−I as
 |det(2 AᵀA−I)| = det(2D−I) · |det S|,
 S=I−2T+Q, Q=2 UEᵀ D(D−I/2)^−1 UE >=0 .
Indeed A_W (2 A_Wᵀ A_W−I)^−1 A_Wᵀ = (1/2) D(D−I/2)^−1 on K, by singular decomposition. The zero Gram roots of A_W contribute absolute factor1. The minus sign of the Schur factor is irrelevant. The normalized trace q=tr Q/R satisfies
 q<= (64/31) ηE,
because eigenvalues of D(D−I/2)^−1 are at most 16/(16−1/2)=32/31. If s=0 all these blocks have empty dimensions and Q=0.

Let u_full be exact multiplicity of 16 in the full Gram characteristic polynomial, m=s−u_full (not clipped; in intended defect case m>0), t_m=m/R. Since full Gram monic integral, rational half cannot be a root; stripping all factors t−16 gives monic integral, therefore
 |det(2 AᵀA−I)| >=31^{u_full}
by evaluating the remaining polynomial at1/2 and clearing its denominator. Also det(2D−I)<=31^s exp(2||U0||²/31), by positive-eigenvalue product and ln(1+x)<=x. Consequently
 ln|det S|/R >= −t_m ln31−2η0/31.                              (1)
No denominator depending on ambient n, or extra lattice determinant, is used here.

## 3. Upper determinant bound using actual half-root multiplicity

Let h count exact eigenvalues x_i=1/2 of T, ρ=h/R. The unperturbed symmetric I−2T has exactly h zero singular values. Since Q>=0, its nuclear norm tr Q=qR. Mirsky singular-value ℓ1 perturbation bound by nuclear norm (via Hermitian minmax or dilation, audited previously) implies that the sum x of the h smallest singular values of S is <=qR, and total absolute perturbation of the remaining ordered singular values is <=qR−x. All S singulars positive by (1). AMGM on h smallest and monotone 1-Lipschitz function ln^+(σ)=ln max(σ,1) on σ>=0 give
 ln|det S| <= h ln(x/h)+qR−x + Σ_{i: x_i!=1/2} ln^+|1−2x_i|
for h>0. The base nonzero singulars are the |1−2x_i| of nonhalf T roots (ordering immaterial for sum). Maximizing the first three terms over 0<x<=qR gives x=min(h,qR). In normalized form define
 ψ(q,ρ)=ρ ln(q/ρ) if 0<q<=ρ and ρ>0; ψ=q−ρ if q>=ρ; ψ(q,0)=q.
If q=0<ρ then S singular contradiction. Thus
 ln|det S|/R <= ψ(q,ρ) + Σ_nonhalf ln^+|1−2x_i|/R.                (2)
This particular optimizer does not double-count the small singular perturbation: its sum x was removed from the available total.

For every positive x,
 ln^+|1−2x| <= (x−1)+sqrt(2(x−1−ln x)).
Proof for x<=1: left side zero, and x−1−ln x>= (1−x)^2/2 by usual derivative/integral or log Taylor. For x=1+t>1: ln(1+2t)−t <=t/(1+t), since ln(1+2t)<= t+t/(1+t) by derivative 1+1/(1+t)^2−2/(1+2t)>=0 (numerator 2t+3t²+2t³>=0). Also t−ln(1+t)>=t²/(2(1+t))>=t²/(2(1+t)^2) by integrating u/(1+u) for 0<=u<=t. This proves the bound.

Write f0=ln2−1/2>0. Half roots each contribute −1/2 to x−1 and f0 to x−1−ln x. Thus
 Σ_nonhalf (x_i−1)/R=−G+ρ/2,
 Σ_nonhalf (x_i−1−ln x_i)/R <=2L1−G−f0ρ,
by det T lower. In particular latter RHS nonnegative. Cauchy–Schwarz gives
 Σ_nonhalf ln^+|1−2x_i|/R <= −G+ρ/2 + sqrt(2(b1−ρ)(2L1−G−f0ρ)).       (3)
Empty nonhalf group uses zero sqrt and actual sum0; upper safe.

Combining (1),(2),(3) produces a necessary resource
 −ψ(q,ρ) <= t_m ln31 +2η0/31−G+ρ/2 + sqrt(2(b1−ρ)(2L1−G−f0ρ)).      (4)
For q<=ρ, the left-hand side is ρ ln(ρ/q). For q>=ρ, it is ρ−q. q can be replaced by its safe upper 64ηE/31 because ψ nondecreasing in q. This controls actual compression half multiplicity when ηE is tiny; it neither assumes half roots absent nor requires them to be full Gram roots.

## 4. Affine forms and rational three-log combine

For any fixed v>=1 and w>0,
 -ψ(q,ρ) >= (1+ln v)ρ−v q
(by perspective tangent for q<=ρ; for q>=ρ, ln v·ρ<=(v−1)q).
And Young sqrt(2AB)<=w A+B/(2w) for A,B>=0. Thus (4) gives the affine inequality
 (1+ln v)ρ−v q <= t_m ln31+2η0/31−G+ρ/2
                    +w(b1−ρ)+(2L1−G−f0ρ)/(2w).                   (5)
Use any rational v>=1,w>0, q replaced by 64ηE/31. In coherent LP with unknown t_m can safely replace by κ=rank U/R>=t_m (when m clipped nonnegative). This introduces only ρ nonnegative inner coordinate; no extra nonlinear outer dimension.

Combine with the rational three-log direct bound. T has monic rational characteristic numerator det(t G_lat−H_lat), leading coefficient D1² integer. Strip all unit roots using monic t−1, and half-root primitive factors 2t−1 by Gauss lemma. Remaining numerator leading coefficient D1²/2^h integer (h ln2<=2 ln D1). Its monic rational factor has common denominator this leading coefficient; each nonzero evaluation at 0,1,1/2 (scaled by 2^degree for the last) has absolute value >=2^h/D1². Three-log scalar g3>=0 on remaining roots, sum with resultant coefficients .512,.036,.085 totaling .633. Stripped half roots contribute −h/2 to trace-minus-degree, units zero. Thus
 G <= 1.266 L1 + (.5−.633 ln2)ρ,
 ρ ln2<=2L1, 0<=ρ<=b1, f0ρ<=2L1−G.
Together with (5) these are affine necessary constraints using actual shared L1,η0,m. They may strictly improve two-log direct resource if ηE and m small; old direct A/Gram/nested bounds remain alternative constraints, do not subtract penalties twice in a single volume upper. No full-domain closure or numerical threshold claimed. The explicit example in §1 explains why dropping all half-root terms without a structural bound would be unsound.

## 5. Full-Gram Schur at t=0: exact shared X-volume lower

In setup §2, let r=r1 and let λ0=ln vol_r(X)/R, where vol is product of positive singular values (X kills Z1, so X|E has same positive spectrum). The full A Gram rank is s+r. On W the kernel of A is exactly the kernel of A_W, and its orthogonal complement has rank s; the cross block B vanishes on this zero kernel. Remove that kernel orthogonally. Schur determinant at t=0 on remaining K1-active and E blocks gives
 pdet(AᵀA)=det(D)·det(X_EᵀX_E)
           =16^s det(I+U0U0ᵀ/16)·vol_r(X)^2.
Indeed Bᵀ (A_WᵀA_W)^+ B=UEᵀUE because A_W onto K, so the positive Schur complement is T−UEᵀUE=X_EᵀX_E. No rational Euclidean Gram basis is assumed integral here; only full A Gram has integer characteristic.

Strip all exact 16 roots u and zero roots. Remaining positive polynomial monic integral, its product >=1. Also pdet(AᵀA) is sum of squares of all maximal rank minors, hence ≥Δ_A² where Δ_A is gcd of those minors. Thus product after removing 16 roots ≥max(1,Δ_A²/16^u). Taking logs and using ln det(I+U0U0ᵀ/16)<=η0 R/16:
 2 λ0 >= −t_m ln16−η0/16 + (2/R) max(0,ln Δ_A−u ln4).                (6)
This is a direct lower on actual shared first quotient-chain log, independent of previous L1 or I lower. It even covers m negative in other endpoint regimes (with appropriate exact u).

## 6. Full-Gram Schur at t=1: exact unit-resultant lower

For general real t near1 (or .5), upper-left tI−A_WᵀA_W invertible since its eigenvalues are zero or >=16. Schur determinant gives
 det(tI−AᵀA)=det(tI−A_WᵀA_W) det S(t),
 S(t)=tI−X_EᵀX_E + t UEᵀ(D−tI)^−1 UE.
The cancellation of UEᵀUE follows B=A_WᵀUE and A_W(tI−A_WᵀA_W)^−1 A_Wᵀ=−D(D−tI)^−1. In particular
 S(1)=I−X_Eᵀ X_E+UEᵀ(D−I)^−1 UE,
 S'(1)=I+UEᵀD(D−I)^−2 UE >0.
Let u1 be full Gram exact eigenvalue1 multiplicity. Since the W block invertible at1, dim ker S(1)=u1. One may see this via Schur nullity identity (real symmetric full Gram), independently of Taylor multiplicity. In orthogonal kernel+complement coordinates, the leading Taylor coefficient of det S(1+ε) at order ε^u1 is det'(S(1)) det(S'(1)|ker S(1)); proof by Schur of the invertible complement, where offdiag changes O(ε) and their correction O(ε²). This coefficient is nonzero since S' positive definite. For no kernel use empty determinant1.

The integer full Gram characteristic after stripping exact unit roots, zeros and u exact16 roots, evaluates to nonzero integer at1. Thus the coefficient of (t−1)^u1 in full characteristic has absolute value >=15^u. Meanwhile |det(I−A_WᵀA_W)|=det(D−I)<=15^s exp(η0R/15), and det(S'(1)|ker)<=exp((16/225)ηE R), since max eigenvalue of D(D−I)^−2 for D>=16 is 16/225. Hence
 ln|det' S(1)|/R >= −t_m ln15−η0/15−(16/225)ηE.                   (7)
This includes S(1)=zero with empty pseudo-determinant1, and all multiplicity endpoints.

Let x_i>0 be positive squared singulars of X (spectrum X_Eᵀ X_E); let u_X count exact x_i=1. Rank perturbation gives |u1−u_X|<=rank UE=κ_E R since S(1) differs from I−X_Eᵀ X_E by PSD rank at most rank UE. For ε>0 define ℓ_ε(y)=ln max(y,ε) on y>=0; it is 1/ε-Lipschitz. Nuclear perturbation budget tr UEᵀ(D−I)^−1 UE<=ηE R/15. Mirsky singular ℓ1 then yields
 Σ_i ℓ_ε(|1−x_i|) >= Σ_i ℓ_ε(σ_i(S(1))) − ηE R/(15ε)
 >= ln|det' S(1)|+u1 ln ε−ηE R/(15ε).
Subtract u_X ln ε for exact X units. With 0<ε<1, (u1−u_X)ln ε >=κ_E R ln ε. Thus
 R^−1 Σ_{x_i≠1} ln max(|x_i−1|,ε)
 >= −t_m ln15−η0/15−(16/225+1/(15ε))ηE+κ_E ln ε.                 (8)
This bounds regularized product over nonunit X roots, not T roots, and does not worsen with number of exact unit roots. It pays only the difference of multiplicities using off-block rank.

## 7. Full-Gram Schur at half: smoothed X-spectrum resultant

At t=.5 the same S(t) gives
 2 S(.5)=I−2 X_EᵀX_E + UEᵀ(D−I/2)^−1 UE.
This is exactly the earlier S of §2 after cancelling UEᵀUE, but now compared to I−2X_EᵀX_E instead of I−2T. Its PSD correction trace is <=(2/31)ηE R. By (1) and Mirsky/Lipschitz inequality,
 R^−1 Σ_i ln max(|2x_i−1|,ε)
 >= −t_m ln31−2η0/31−2 ηE/(31ε).                            (9)
With ε<1, exact units x=1 contribute log0 anyway. Unlike earlier half-count bound, smoothing here avoids new inner variables and the correction is much smaller because comparing X not T cancels the UE Gram contribution.

## 8. Smoothed three-log scalar remains nonnegative, giving affine shared-log upper

Fix ε=1/8. For x>0, x!=1 define
 g_ε(x)=x−1−.512 ln x−.036 ln max(|x−1|,ε)−.085 ln max(|2x−1|,ε).
Set g_ε(1)=0 (omit exact units). Outside the two disjoint smoothing neighborhoods this is the audited g3 scalar >=0. On half neighborhood |2x−1|<=1/8, x∈[7/16,9/16], the unit log unmodified. Base f=x−1−.512 ln x−.036 ln(1−x) convex; tangent at .5 gives
 f(x)>=−.5+.548 ln2−.048/16.
Adding .085 ln8 gives g_ε>=−.503+.803 ln2>0 (ln2>.6931 suffices). On unit neighborhood |x−1|<=1/8, x∈[7/8,9/8], half log unmodified. Base f=x−1−.512 ln x−.085 ln(2x−1) convex; tangent at1 has f=0, derivative .318. Hence f(x)>=−.318/8, adding .036 ln8 gives g_ε>=−.03975+.108 ln2>0. Thus scalar proof is exact also at x=.5; at exact1 use convention and do not count the smoothed unit log. No numerical optimizer or weakened sign claim.

Sum g_ε>=0 over positive X roots excluding exact units. Trace-minus-rank =R(1−η−b1), sum ln x=2R λ0 with unit contributions zero. Apply the regularized unit resultant (8) and half resultant (9), ε=1/8. Rearrangement yields the fully affine shared-log constraint:
 1.024 λ0 <= −(b1−1+η)
    + .036 [ t_m ln15 + η0/15 + (16/225+8/15)ηE + κ_E ln8 ]
    + .085 [ t_m ln31 + 2η0/31 + (16/31)ηE ].                    (10)
Here κ_E=rank UE/R; m is effective full Gram deficit s−u (positive in intended case). This bounds actual first quotient-chain log already shared by unfiltered/nested volume constraints, independent of L1 or fractional index I. Combine with (6) and prior actual log quotas as separate necessary rows; no sum of duplicate determinant penalties. If LP tracks only total rank κ≥t_m and κ≥κ_E, substituting those caps safely weakens RHS (positive coefficients). The direct rank-only consequence from (6)+(10) may be weaker than three-log full Gram rank constraint, but using actual λ0 can be stronger because that quantity also appears in other independent entropy/torsion rows. No full-domain numerical claim.

An independent alternative half-only scalar: at ε=2/5, ln max(|2x−1|,ε)<=3.5(x−1)−1.5 ln x for all x>0. Proof for x>.5 uses ln(2x−1)<=2(x−1); x<.5 difference against ln(1−2x) strictly convex with min at3/14, where −11/4+1.5ln(14/3)+ln(7/4)>0. RHS min over all positive x at3/7 gives −2+1.5ln(7/3)>ln(.4), so smoothing valid. In (9) this gives 3 λ0<=−3.5(b1−1+η)+t_m ln31+2η0/31+5ηE/31. Keep as optional alternative; (10) is more structured. Both require ordinary exact scalar checks of the displayed logarithms only, not large enumeration.

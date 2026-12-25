# Direct all-power X pseudo-determinant lower via cross rank

JA20261201 and GPT · 25 December 2026 · Independent research, not peer reviewed. No priority claim.

Independent optional analytic resource extending exact first pdet identity. No numerical closure or priority assertion. Let d>=2, A integer, K=ker(dI+A), Euclidean K⊕V with A=[−dI,U;0,X], R=||U||²+||X||²>0, η=||U||²/R, A0=1−η, k=rank U, κ=k/R. For j>=1,
 A^j=[(−d)^j I,U_j;0,X^j],
 U_j=Σ_{t=0}^{j−1}(−d)^(j−1−t) U X^t .
In particular output im U_j⊂im U and the same K0=K∩ker Uᵀ (dimension s−k) reduces A and Aᵀ, hence A^j and its transpose. Write Z_j=ker X^j⊂V, E_j=Z_j⊥ in V.

By the same t=0 Schur identity for A^j as in first-power pdet note, its restriction to K⊕Z_j has image K, nonzero Gram block spectrum from D_j'=d^(2j) I+U_j|Z_j (U_j|Z_j)ᵀ. Remove the orthogonal zero kernel in K⊕Z_j, Schur determinant on E_j cancels its U_j contribution exactly. Thus
 pdet((A^j)ᵀ A^j)= d^(2js) det(I+T_j T_jᵀ) vol(X^j)^2,
 T_j= (U_j|Z_j)/d^j.
Full Gram monic integral, strip all zero roots and at least s−k exact d^(2j) roots from the reducing K0. Product remaining positive roots is nonzero integer ≥1 (when k>s, impossible since U outputs K). Therefore
 2 λ_j >= −2 j κ ln d − (ln det(I+T_jT_jᵀ))/R,              (1)
where λ_j=ln vol(X^j)/R (empty rank gives log0). Strip actual exact multiplicity if known, replacing k by s−u_j (possibly negative), and retain Smith max-charge as in first pdet note if desired. No orthonormal coordinate matrices presumed integral except full A^j.

To bound graph determinant directly, restrict each summand to Z_j and use PSD Cauchy for sum of j matrices:
 T_j T_jᵀ <= j Σ_{t=0}^{j−1} d^(−2t−2) U X^t (X^t)ᵀ Uᵀ.
The orthogonal restriction only decreases each quadratic form. For PSD S,T, det(I+S+T)<=det(I+S)det(I+T): factor I+S and use that T^{1/2}(I+S)^−1 T^{1/2}<=T, then determinant monotonicity and Sylvester identity. Iterate. For each t, exterior norm submultiplicativity gives weak log-majorization of σ_i(U X^t) by σ_i(U)σ_i(X)^t in decreasing order, padded to k with zeros. Therefore
 ln det(I+j d^(−2t−2) U X^t (X^t)ᵀ Uᵀ)
 <= Σ_{i<=k} ln(1+j d^−2 σ_i(U)^2 (σ_i(X)^2/d²)^t).
For self-contained log-majorization step, prefix sums of ordered log singulars are dominated by those of ordered log products because exterior norms multiply submultiplicatively. Hence sums of positive parts above any real threshold are dominated (each is max of prefix sums minus threshold times prefix length). The scalar ln(1+C exp(2x)) is increasing convex and represented by positive integral of (x−threshold)_+ against its second derivative (function and derivative vanish at −∞). Summing gives claimed inequality, with zero singulars treated by −∞ and limiting convention. For t=0 X^0 identity, use σ_i(X^0)=1, or simply product factor ((σ_i(X)^2/d²)^0)=1 even at zero.

For nonnegative a,b and integer t>=0, ln(1+a b^t)<=ln(1+a)+t ln^+ b, by splitting b<=1 or b>=1. Thus for k>0 the last upper is
 <= k ln(1+jηR/(d² k)) + t Σ_{i<=k} ln^+(σ_i(X)^2/d²)
 <= R [κ ln(1+jη/(d²κ))+t A0/(e d²)].
First term Jensen log concavity, second ln^+ z<=z/e for z>=0 and total X energy A0R. Sum t gives
 ln det(I+T_jT_jᵀ)/R <= j κ ln(1+jη/(d²κ)) + j(j−1) A0/(2 e d²).
Combined with (1),
 2 λ_j >= −2jκ ln d − jκ ln(1+jη/(d²κ)) − j(j−1) A0/(2 e d²).      (2)
For k=0 one has U_j=0 exactly, and the stronger λ_j>=0 directly from (1); use that not an artificial positive error. A weaker fully affine upper on the second term is j²η/d² by ln(1+x)<=x. If actual ordered top-k singular energy/log data is available, retain the sum of ln^+(σ_i(X)^2/d²) for sharper last term; do not claim standard integral X coordinates. This is an independent lower on actual all-power log volume, not a determinant penalty to add to previously chosen transfer denominators. It may strengthen shared chain constraints when κ and η tiny; no proof of a strict numeric region yet.

## Stronger factored-polynomial graph determinant bound (Dec25, 02:05 UTC)
Retain the exact pdet and T_j of §1. Factor S_j=Σ_{t=0}^{j−1}(-X/d)^t over complex numbers as a product j−1 factors I−ζ(-X/d), with |ζ|=1 (all nontrivial jth roots of unity, possibly conjugated). Then T_j is ± U S_j|Z_j/d. Weyl's additive singular inequality yields σ_i(I−ζ(-X/d))≤1+σ_i(X)/d. Exterior product inequalities imply weak log-majorization of T_j by σ_i(U)(1+σ_i(X)/d)^(j−1)/d; the restriction |Z_j only decreases singular values. Therefore with a_i=σ_i(U)^2/d² and x_i=σ_i(X)^2/d², i≤k (pad X roots with zeros),
 ln det(I+T_jT_jᵀ) ≤ Σ_{i≤k} ln(1+a_i(1+√x_i)^{2(j−1)}).         (3)
Log-majorization to logdet follows by same increasing convex ln(1+exp(2z)) argument above. This exact ordered sum uses original U and X only. In particular, let m=j−1>0, α=2^m. By (1+√x)^2≤2(1+x), we have ln(1+a(1+√x)^{2m})≤ln(1+αa(1+x)^m). For fixed x and a≥0, maximizing ln(1+αa(1+x)^m)−α a over a gives h_m(x)=m ln(1+x)−1+(1+x)^(-m), since derivative vanishes at αa=1−(1+x)^(-m), which is nonnegative. h_m(0)=0 and h'_m(x)=m[(1+x)^(-1)−(1+x)^(-m−1)], whose global maximum over x≥0 occurs at 1+x=(m+1)^(1/m); its value is β_m=m²/(m+1)^(1+1/m). Thus ln(1+a(1+√x)^{2m})≤α a+β_m x. Summing and using total spectral energy gives
 ln det(I+T_jT_jᵀ)/R ≤ [2^(j−1) η + β_(j−1) A0]/d².        (4)
One can use only the original top-k X energy rather than A0. Exact safe rational values β1=1/4, β2<4/5, β3<3/2 follow by powers. Combining with (1),
 2 λ_j≥−2j κ ln d−[2^(j−1) η+β_(j−1) A0]/d², j≥2.       (5)
For j=1 use exact identity with logdet bound J(κ0,η0/d²) from the independent smoothing note; for k=0 use λ_j≥0. Equation (4) is often tighter for j=2,3,4 than previous weighted Cauchy expansion, but choose min of valid upper bounds, and use precise (3) where known singular energy partition stronger. No numeric q33 closure asserted. All complex factor singular norms are standard Hermitian norms, conjugate polynomial product equals real S_j; no lattice integrality in these coordinates presumed.

## Improved graph determinant via Hölder

Supplement to the independently audited direct all-power pdet note. Same notation, T_j=(U_j|Z_j)/d^j and normalized eta=||U||²/R, A0=||X||²/R. PSD Cauchy and determinant subadditivity give
 ln det(I+T_jT_jᵀ) ≤ Σ_{t=0}^{j−1} ln det(I+j d^{-2t−2} U X^t (X^t)ᵀ Uᵀ).
Weak log-majorization from exterior prefix products bounds each summand by Σ_i ln(1+j d^{-2t−2} σ_i(U)^2 σ_i(X)^{2t}), zero padding understood. For a=1/(t+1), the elementary subadditivity (1+z)^a≤1+z^a and ln(1+w)≤w give ln(1+z)≤(t+1) z^{1/(t+1)}. Hölder on ordered singular product therefore bounds the t-th term divided by R by
 (t+1) j^{1/(t+1)} d^{-2} eta^{1/(t+1)} A0^{t/(t+1)}.
At t=0 this is j eta/d², using identity X^0. Thus the entire graph error tends to zero as eta→0 for each fixed j, independently of cross rank.

At j=2 sharpen ln(1+z)≤√z (derivative of √z−ln(1+z) nonnegative by (√z−1)^2≥0). Then
 ln det(I+T_2T_2ᵀ)/R ≤ 2eta/d² + sqrt(2eta A0)/d².
With actual multiplicity u_2 of exact d^4 roots in full integral Gram (A²)ᵀA², the earlier exact Schur pdet and integer resultant imply
 −2lambda_2 ≤ 4(s−u_2)ln d/R + 2eta/d² + sqrt(2eta A0)/d².
Using s−u_2≤rank U gives a weaker uniform rank version. If eta=0, graph error is zero exactly. No implication that u_2≥s when eta>0; use actual multiplicities only. This is a log-volume lower on the same actual X² determinant, not an additional additive transfer penalty.

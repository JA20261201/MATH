# Direct first-kernel lattice image-volume bound

JA20261201 and GPT · 25 December 2026 · Independent research, not peer reviewed. No priority claim.

Independently audited ordinary-mathematics theorem. It uses the already established kernel K1=ker(CA)=K⊕ker X and its primitive lattice determinant D1. No unrestricted q34 claim. This proof is independent of cross-denominator gluing and may be much stronger in the prior coherent relaxed regime.

## 1. Direct restriction to the integral active lattice

Let A integral, d≥2 integer, C=dI+A, K=ker C, V=K⊥, A=[−dI,U;0,X] in orthogonal coordinates. R=||U||²+||X||²>0, η=||U||²/R, U0=U|ker X, η0=||U0||²/R, r1=rank X, b1=r1/R. As previously audited, C|V=[U;dI+X] is injective since its kernel in V is zero; CA=[0,Y X], so K1=ker(CA)=K⊕ker X is rational. Define E=K1⊥=(ker X)⊥ inside V, of dimension r1. The lattice Λ_E=E∩Z^n is primitive and has covolume D_E=D1=det(Λ_{K1}) by orthogonal complement duality in the unimodular ambient lattice Z^n.

Restrict A to E. It is injective, since its lower block X|E is injective. It sends Λ_E into the ambient integer lattice, so the rank-r1 image lattice AΛ_E has Euclidean covolume at least 1: any integer basis has Gram determinant a positive integer by Cauchy–Binet. On the other hand, by the exact volume ratio of an injective linear map between Euclidean subspaces,
```math
 \mathrm{vol}_{r_1}(A|E)=\frac{\det(A\Lambda_E)}{\det\Lambda_E}
 \ge \frac1{D_1}.
```
The squared Frobenius energy of this restriction is
```math
 \|A|E\|^2=\|X\|^2+\|U|E\|^2=R-\|U_0\|^2=(1-\eta_0)R.
```
Consequently AMGM of its positive squared singular values gives
```math
 \boxed{L_1:=\ln D_1/R\ \ge\ \frac{b_1}{2}\ln\frac{b_1}{1-\eta_0}.}\tag{1}
```
Take max with zero and other independent L1 lower bounds; do not add. If r1=0 the statement is trivial by empty volume; if r1>0 then 1−η0>0 automatically. No semisimplicity, d-specific structure, or cross denominator assumption is required.

One safe affine bound at fixed outer b1 is L1≥(b1/2)(ln b1+η0), using −ln(1−η0)≥η0. Sharper tangents of −ln(1−η0) at any rational anchor also apply. For boxes with b1≥1, the RHS is increasing in b1, so a lower interval endpoint gives valid earlier lower.

## 2. Ordered-group strengthening

A|E=[U_E;X_E] with X_E full positive rank r1, and PSD addition X_EᵀX_E+U_EᵀU_E. Partition descending positive squared singulars of X into groups with normalized counts n_g and energies E_g (sum n=b1, sum E=1−η). Its PSD-increased eigenvalues are individually at least those of X, and the total normalized increase is η−η0. Thus group energies E_g+δ_g with δ_g≥0, sum δ_g=η−η0. AMGM groupwise and the same lattice lower give
```math
 \boxed{L_1\ge -\frac12\sum_g n_g\ln((E_g+\delta_g)/n_g).}\tag{2}
```
In particular waterfill maximizing Σ n_g ln(E_g+δ_g) over total available increase gives a closed upper determinant cap as in the doubled first-power discriminant note, now without extra rank-p0 group or any I_D denominator lower. It can be strict versus (1) if X groups already uneven and η−η0 small.

For any rational α_g>0, let a=max α_g. The log tangent yields the exact affine lower
```math
 \boxed{2 L_1\ge\sum_g n_g(1+\ln\alpha_g)-\sum_g\alpha_g E_g-a(\eta-\eta_0).}\tag{3}
```
No extra energy split variable required. Use max with previous gluing/common discriminant lower bounds, not addition. Since (1) and (2) are lower bounds on the *actual* D1 in the first unfiltered transfer, and that transfer's exact torsion bound divides by D1, it is valid to subtract them once, together with independent numerator upper using X volume/graph factor.

## 3. Prior coherent diagnostic

Newest rounded point b1=1.098279, η0=.050288, L1=.015091 had survived the previous split discriminant test before separate graph constraints. Formula (1) gives L1≥~.0798, contradicting that assigned L1 by >.064. This is conceptually a stronger restriction than the earlier graph and split-discriminant point exclusions, though that specified point was already excluded by other resources. It could potentially close a larger portion of the full relaxation; no coverage asserted. Exact interval diagnostic appended below.


Exact hosted BigInt interval replay [direct restriction diagnostic](evidence/q34-direct-K1-volume-diagnostic.js) PASS (10^9 scale). Direct bound (1) ∈[.079812430,.079812441], assigned L1=.015091, strict exclusion margin≥.064721430. Even elementary affine lower (b1/2)(ln b1+η0)∈[.079093883,.079093892], margin≥.064002883. This checks the single necessary resource on the rounded diagnostic only; no full-domain claim.


## 4. All-power active lattices and stronger integer-Gram image bound

For any j≥1 let Z_j=ker X^j, K_j=K⊕Z_j=ker(C A^j), E_j=K_j⊥=(Z_j)⊥∩V, of dimension r_j, with primitive lattice covol D_j=detΛ_{K_j}=detΛ_{E_j}. The nested relation E_j⊂E_1 holds. The maps A|E_j and AᵀA|E_j are injective: X has no kernel on E_j, hence neither A nor AᵀA. Both are restrictions of integral matrices, so **each** image lattice has covolume at least 1, and each map volume is ≥1/D_j. In particular these are separate lower bounds on L_j=ln D_j/R, not summed.

For A|E_j, the squared Frobenius energy≤R(A_j+η_E), where A_j=A0 u_j is an upper bound on the top r_j squared singular energy of X divided by R (u1=1) and η_E=η−η0. Restriction interlacing and E_j⊂E1 justify the two terms. Thus
```math
 L_j\ge\frac{b_j}{2}\ln\frac{b_j}{A_j+\eta_E}. \tag{4}
```
If actual removed nil-layer energy e=||X|Z_j⊖Z_1||²/R is tracked, use A_j replaced by min(A_j,A0−e). The ordered-group variant (2),(3) also holds with only the first r_j ordered groups, because singular values of X|E_j are bounded by the matching top global singular values; PSD U|E_j addition increases their squares nonnegatively totaling≤η_E. Thus group caps E_g+δ_g with Σδ≤η_E. No lower bound on singular energy is presumed.

**Stronger Gram restriction upper.** In output K⊕Z1⊕E1, write T=X_E1ᵀ X_E1+U_E1ᵀ U_E1 positive definite on E1. Then
```math
 (A^\mathsf TA)|_{E_j}=
 \begin{pmatrix}-d U_E|_{E_j}\\ U_0^\mathsf T U_E|_{E_j}\\ T|_{E_j}\end{pmatrix}.
```
The first two output blocks are isometric to sqrt(d²I+U0 U0ᵀ) U_E|E_j; hence factor through graph scale diag(sqrt(I+U0 U0ᵀ/d²), I) on the normalized orthogonal stack [d U_E|E_j; T|E_j]. The normalized graph scale's log volume cost≤η0R/(2d²), by its full positive singular product (each singular≥1) and ln(1+t)≤t. The stack correction squared Frobenius energy≤d² η_E R. The T block nuclear norm is ≤sum top r_j eigenvalues of positive T, by restriction interlacing. PSD addition U_EᵀU_E gives nonnegative eigenvalue increments whose sum=η_E R, so this nuclear norm≤(A_j+η_E)R. In j=1 equality holds in the latter bound since T square PSD and trace= (1−η0)R.

Apply the same audited scalar orthogonal stack inequality ln sqrt(x²+y²)≤ln L+x/L−1+e y²/(2L²) for arbitrary fixed L>0 in the eigenbasis of T|E_j's Gram, Hadamard on the stack Gram. Then
```math
 R^{-1}\ln\mathrm{vol}((A^\mathsf TA)|E_j)
 \le b_j(\ln L-1)+(A_j+\eta_E)/L+e d^2\eta_E/(2L^2)+\eta_0/(2d^2).
```
By the integral image-lattice lower for this map,
```math
 \boxed{L_j\ge b_j(1-\ln L)-(A_j+\eta_E)/L-e d^2\eta_E/(2L^2)-\eta_0/(2d^2).}\tag{5}
```
This is fully affine in $`\eta_0,\eta,A_j`$ at any fixed L and fixed outer b_j. For j=1 take A1+ηE=1−η0. Strong when η_E small: it gains nearly another factor of negative X log-volume from using integer Gram. No need to assume E1 invariant under Gram; it is only a restriction domain, injective and integral on its primitive lattice.

At latest rounded point b1=1.098279,η=.051107,η0=.050288, L1=.015091, choose L=.901. Bound (5) approximately .1351996, stronger than direct A restriction .0798124. Exact diagnostic follows. If η_E=0, E1 reduces AᵀA and its compressed characteristic polynomial is monic integral; power iteration on the invariant E1 would separately force rank-energy, but no power-based upper beyond (5) is asserted for η_E>0. No unverified amplification or duplicated determinant loss.


Exact hosted BigInt replay [Gram restriction diagnostic](evidence/q34-direct-Gram-volume-diagnostic.js) PASS at scale 10^9. Fixed L=.901, latest rounded b=(1.098279,1.071667,1.047987), A_j=A0(1,.988967,.978155), η0=.050288, ηE=.000819. Direct A lower L_j intervals respectively [.079812430,.079812441], [.070674600,.070674610], [.063159845,.063159854]. Stronger Gram restriction lower intervals [.135199617,.135199658], [.117432778,.117432820], [.102670853,.102670894]. First assigned L1=.015091 violates stronger bound by ≥.120108617. No assignment of L2,L3 is inferred here. These are exact lower resources for the same actual primitive kernel determinants; take maxima with existing lower bounds, never add.

## 5. Arithmetic strengthening of the integral image

Let Δ_r(A) be the positive r-th determinantal divisor of A (the gcd of its rank-r minors), for r≤rank A. Any rank-r_j image lattice AΛ_Ej has covolume at least Δ_rj(A): the exterior coordinates of the image of an integer basis are integer linear combinations of the corresponding minors of A by Cauchy–Binet, and at least one is nonzero. Therefore (4) and its group tangent gain ln Δ_rj(A)/R and twice that in the doubled convention. For G=AᵀA, every r_j minor is an integer sum of products of A minors, so Δ_rj(A)^2 divides all such minors of G. The Gram restriction bound (5) gains 2 ln Δ_rj(A)/R. These are refinements of the two actual image-volume lower bounds, not extra quantities to add to one another.

In the quarter-grid model with d=2^b, C≡A mod d and h high Smith factors of C (including zeros), A has at least h Smith factors of valuation≥b including zeros, by the truncated kernel counts. Thus at most n−h finite factors are low, so
```math
 \ln\Delta_{r_j}(A)\ge\ln d\,\max(0,H-z_A-(r_1-r_j)),\qquad
 z_A=n-\mathrm{rank} A,\quad H=h-s.
```
When z_A is large this extra bound can vanish. It is an arithmetic resource, not a new assumption on actual nullity or a generic threshold.

All these restriction and arithmetic identities were independently audited. Native exact diagnostic outputs match hosted V8. The direct-A and Gram source SHA-256 values are respectively `8c955bb316a19f7fb5dd23ada2ac34da464c4659a7fef4731bd968fff9cea2af` and `8aaf932537b4a15568e01bc6646e94b6b70db622c26ab1610a826f35e2c60971`.

## 6. Four exact local boxes with only the simple active-volume row

The simpler first-power bound (1) has immediate concrete impact. For any fixed positive λ the relative entropy tangent implies
```math
 2L_1\ge b_1(1+\ln\lambda)-\lambda(1-\eta_0).
```
Use λ=11/10, row 72 in the [static exact four-box source](evidence/q34-active-D1-four-box-static-certificate.js). All other support rows are from the [previous reduced 4D row dictionary](Q34-Reduced-Four-Dimensional-Boxes.md), with the fixed joint1:1.5,1.5 entropy tangent at 5/4. Neither adaptive angle rows nor total-U entropy rows are needed. The four closed boxes are under arbitrary b3 and gamma (no geometric +1 multiplicity assumption); outer coordinates in the order (b1,b2,η,τ) use exact scaled integers, here displayed as centers, all with half-width .001:

| Center | Positive rational multipliers | Positive / zero weighted left columns | Approximate negative RHS |
|---|---:|---:|---:|
| (1.117421,1.075409,.048738,.214839) | 12 | 3 / 22 | −.0122658 |
| (1.098279,1.071667,.051107,.211231) | 12 | 3 / 22 | −.0105755 |
| (1.100000,1.050000,.040000,.280000) | 12 | 3 / 22 | −.00962713 |
| (1.1592534,1.1437307,.054385,.209181) | 11 | 4 / 21 | −.0159909 |

Exact RHS fractions and support names are in the [exact hosted receipt](evidence/q34-active-D1-four-box-static-receipt.json). The static source regenerates every support row by outward BigInt arithmetic, checks the coefficients against its saved exact rows, and uses fixed nonnegative rational weights; all weighted columns nonnegative and weighted RHS strictly negative. No variable caps, numeric optimizer or adaptive anchor decisions needed. The first three boxes are new four-dimensional exclusions, the fourth had already been excluded by a more complex 22-row joint-angle proof; the direct simple row certifies it with 11 rows. The native and independent V8 receipt JSON agree exactly. Source SHA-256 `d358bea9e85e2d290eccd232a0ef9d8e933d89f16a64b36638b9405ccec34b5e`. This remains a **local** exclusion, not a proof of the entire q34 domain. No new Lean verification.

## 7. Rational Gram polynomial two-log lower (affine all powers)

For each E_j as above, let integer lattice basis columns B span Λ_{E_j}, G_L=Bᵀ B and H_L=Bᵀ Aᵀ A B both integral positive definite, det G_L=D_j². The positive Gram compression T_j=(A|E_j)ᵀ(A|E_j) in orthonormal E_j coordinates has characteristic polynomial
```math
 \det(tI-T_j)=\det(tG_L-H_L)/D_j^2.
```
Thus the monic rational polynomial has a common coefficient denominator dividing D_j², independent of its degree. Remove all t−1 factors from the integral numerator, preserving integrality because t−1 monic. The remaining polynomial has no roots zero or one. Its corresponding monic rational factor P has |P(0)|,|P(1)|≥1/D_j² whenever evaluated nonzero (empty factor 1 allowed). The previous two-log scalar inequality
g(x)=x−1−a0 ln x−c0 ln|x−1|≥0 on x>0,x≠1, with a0=1/(4ln2)+1/4,c0=1/(4ln2)−1/4 and g(1)=0, does not require roots to be algebraic integers (it is an analytic inequality). Summing over T_j roots gives
```math
 \mathrm{tr} T_j-r_j\ge a0\ln|P(0)|+c0\ln|P(1)|
 \ge-2(a0+c0)\ln D_j=-\ln D_j/\ln2.
```
Since trace T_j≤R(A_j+η_E), we obtain the fully affine lower
```math
 \boxed{L_j\ge (\ln 2)(b_j-A_j-\eta_E).}\tag{6}
```
For j=1 this is L1≥ln2·(b1−1+η0). It dominates the direct AMGM lower (4) whenever 1<b_j/(A_j+η_E)<2, by the elementary monotonicity of k ln k/(k−1) and equality at k=2. Take max with zero and other L_j lower bounds. At the latest rounded b1=1.098279,η0=.050288, this gives L1≥.10297; stronger than (1), weaker than the Gram-stack (5) there. This affine lower remains useful when η_E not tiny. No extra denominator factor per root and no assumption that T_j itself integral. The monic rational resultant common denominator proof is essential.

Optional three-log variant: if exact half roots occur in T_j, remove primitive integer factors 2t−1 from integral numerator (Gauss lemma) h times, so remaining leading coefficient D_j²/2^h integer; all three scaled evaluations lower ≥2^h/D_j², while the removed half roots contribute −h/2 to trace-minus-degree. Worst bound h ln2≤2ln D_j recovers at least (6); if h known small the three-log coefficient may improve. This optional variant is not needed for (6).

The rational-polynomial proof and its endpoint handling passed independent mathematical audit. These lower bounds are alternatives to (4) and (5), not additive.

The arithmetic version of (6) retains the improved constant coefficient: |P(0)|=det(H_L)/D_j²≥Δ_rj(A)²/D_j² by §5, and removing roots 1 does not change its absolute value. Thus its right side gains ((1+ln2)/2) ln Δ_rj(A)/R, independently of the alternative Gram-stack bound. The lower on P(1) remains unchanged.

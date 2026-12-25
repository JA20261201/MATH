# Complementary active cross-block rank resource

JA20261201 and GPT · 25 December 2026 · Independent research, not peer reviewed. No priority claim.
Dec25 q33 bounded cycle, exact independent result.

Use A integral, C=dI+A, K=ker C, A=[−dI,U;0,X] in K⊕K⊥. R=||U||²+||X||²>0. F=K⊕ker X=ker(CA) is rational, E=F⊥=E1, primitive integer lattice determinants detΛ_F=detΛ_E=D1. Let η0=||U|ker X||²/R, η_E=||U|E||²/R, κ_E=rank(U|E)/R, A0=||X||²/R, b_j=rank X^j/R, L1=ln D1/R.
Define complementary projected maps
 B=P_F A P_E (from E to F; domain E extended by zero on F),
 W=P_E A P_E (from E to E),
 V=P_(ker X) X|E, ν=||V||²/R.
Then rank B>=rank(U|E), ||B||²/R=η_E+ν, ||W||²/R=A0−ν. These energies sum exactly 1−η0. Since X_E=X|E injective and X kills ker X, X² restricted to E equals X_E W|E; also X² kills ker X. Thus rank W=rank X²=b2 R. No additional rank assumptions.

## 1. Lattice determinant proof and simple rank sum
Each M=P_target A|E maps Λ_E into P_target Z^n=(Λ_target)^*, where target is F or E. In rank r>0, let domain quotient subspace E∩(ker M)⊥; projection of Λ_E onto it has covol D1/det(Λ_E∩ker M)≤D1, since saturated kernel integer lattice covol≥1. In image rational subspace Y, saturation (Λ_target)^*∩Y is dual to P_Y Λ_target, whose covol equals D1/det(Λ_target∩Y⊥)≤D1. Thus actual image lattice covol≥1/D1. Consequently vol_r M≥D1^-2, and normalized AMGM energy e≥w exp(−4L1/w)≥w−4L1 where w=r/R. Empty ranks satisfy same weaker affine bound, using exponential term0.
Function w exp(−4L1/w) increasing for w>0 (derivative positive), so summing complementary maps and using rank B≥κ_E R yields
 κ_E exp(−4L1/κ_E)+b2 exp(−4L1/b2)≤1−η0,
in particular κ_E+b2≤1−η0+8L1. Also ν≥κ_E−η_E−4L1. These use only integer A and rational E,F. They immediately rule an approximate q33 diagnostic point κ_E=.12,b2=.92,η0=L1=0.

## 2. Sharper rational Gram denominator via all exterior powers
Let T an integer basis matrix of a rational subspace E (or F), G=TᵀT integer metric with det G=D1², P=T G⁻¹Tᵀ. For each k, all entries of ∧^k G⁻¹ are complementary integer minors of G divided by det G, by Jacobi's complementary-minor identity (follows from cofactor formula on exterior powers). By Cauchy-Binet, D1² ∧^k P is therefore integer matrix, including k=0 or k>dim subspace. This uses denominator D1² uniformly, NOT D1^(2k).
For M=P_target A P_E (full square with zeros), the kth unsigned coefficient of its Gram characteristic is tr∧^k(MᵀM). Cyclic trace and ∧^k P_E idempotence give exactly
 tr(∧^k P_E · ∧^k Aᵀ · ∧^k P_target · ∧^k A).
Hence D1⁴ times each coefficient is integer, since only two projection denominators remain; leading coefficient also integer (D1² integer). Strip all factors t and (t−1) by integer monic division of this scaled polynomial. Remaining monic rational factor has nonzero constant and value at1 of absolute magnitude≥D1^−4. Thus for positive squared singular values x_i of M excluding exact units, both Σ ln x_i and Σ ln|x_i−1| are at least −4ln D1; for unit factors omitted logs contribute zero to trace−rank. Empty factors satisfy same inequality.
Apply previously audited rational two-log scalar x−1−a0 ln x−c0 ln|x−1|≥0 for positive x!=1, with a0=1/(4ln2)+1/4, c0=1/(4ln2)−1/4. Their sum=1/(2ln2). Therefore
 ||M||²−rank M ≥−(2/ln2) ln D1.
Apply separately to B and W, summing orthogonal energies. Exact stronger affine rows are
 **κ_E+b2 ≤1−η0+(4/ln2)L1**,                            (R1)
 **ν ≥ κ_E−η_E−(2/ln2)L1**,                           (R2)
 **A0−ν ≥ b2−(2/ln2)L1**.                             (R3)
Since L1>=0 safe rational upward coefficients 5.772,2.886. Each is necessary even when rank B exceeds κ_E R. Combine with §1 exponential bound by intersection; do not add repeated rank-energy costs.

## 3. Optional exact second-power volume penalty and chain-angle use
Because X² on E is X_E W, where W rank r2, exterior submultiplicativity and AM-GM on W give
 ln vol(X²)/R ≤ (1/R)Σ_{i≤r2} ln σ_i(X_E) + (b2/2)ln[(A0−ν)/b2].   (R4)
Equivalently use shared top-r2 energy A0 u2 for first factor, giving ≤(b2/2)[ln(A0 u2/b2)+ln((A0−ν)/b2)]. The first factor is ordered top-volume of original X, and second loses ν. This is an alternative to existing upper using only A0 in both factors, not a repeated subtraction. If rank r2=0 volume1; if r2>0 then A0−ν>0. If tracking exact projection-angle losses, W=P_E X_E and its volume differs from active projection of im X by the familiar factor, apply independently. No q33 whole-domain claim.

## 4. Scope
All results apply arbitrary d, q whenever integer A, rational orthogonal split and R>0; no assumption of semisimplicity at −d or zero. Tested diagnostic only, no matrix enumeration. Independent mathematical audit passed. Complementary to signed unit deficit and rational active Gram nil deficit, which use different spectra.
## 5. Stronger one-projector bottom bound and all-layer extension
F_j=ker(CA^j)=K⊕ker X^j is A-invariant, E_j=F_j⊥, primitive lattice determinant D_j. Define B_j=P_Fj A P_Ej and W_j=P_Ej A P_Ej. Since P_Ej A P_Fj=0, W_j=P_Ej A and W_jᵀ=Aᵀ P_Ej. Its nonzero restriction Aᵀ:E_j→E_(j+1) is the previously audited surjective integral lattice map (also rank r_(j+1), since X^(j+1)|E_j = X^j|E_j ∘ W_j|E_j and X^j|E_j injective). Consequently the stronger reverse rational two-log resource from that note directly gives
 ||W_j||²/R−b_(j+1) ≥ 2a0 L_(j+1)−L_j/ln2,
with a0=1/(4ln2)+1/4. This can also be seen from one-projector Gram char denominator D_j² (cyclic trace) and exact volume lower D_(j+1)/D_j for Aᵀ|E_j. For B_j use §2 two-projector row ||B_j||²/R−rank(B_j)/R ≥−(2/ln2)L_j. Thus at j=1 the strongest simple companion is
 **κ_E+b2 ≤1−η0+(3/ln2)L1−2a0 L2**,                    (R5)
 **ν≤A0−b2+L1/ln2−2a0 L2**,                           (R6)
with lower ν still (R2). For j>=1, rank B_j>=rank(U|E_j) >=(κ_E−(b1−b_j))R, since E_j⊂E1 codim r1−r_j. Total Frobenius energy of complementary projections is ||A|E_j||²/R <= A_j+η_E where A_j any valid top-r_j X energy cap, so
 κ_E+b_(j+1)−(b1−b_j)≤ A_j+η_E+(3/ln2)L_j−2a0 L_(j+1).       (R7)
Use exact actual U restriction if tracked. For rational simpler outward upper 3/ln2<4.329, and 2a0>1.221 (L_(j+1)>=0), or retain exact ln2 intervals. This improvement is strict when L_j>0 or L_next>0. No assumption on nilpotence rank drop. The B_j Gram proof remains two-projector; do not claim it too has just one denominator.

# Nested kernel discriminant propagation to second unfiltered transfer

JA20261201 and GPT · 25 December 2026 · Independent research, not peer reviewed. No priority claim.

Independently audited ordinary proof extending the [first unfiltered D1 loss](Kernel-Discriminant-Torsion-Penalty.md). No full q34 threshold. New resource independent alternative to old rank2 two-factor entropy bound; do not double subtract its first-factor loss and old two-factor cap.

## 1. Nested gluing and image determinant

Use K=ker C,V=K⊥,A=[−dI,U;0,X], π=P_V. For j=1,2 let B_j=ker A^j in ambient, Z_j=ker X^j in V, K_j=K⊕Z_j=K+B_j=ker(CA^j), Λ_W primitive integer lattice in rational W. Let D_j=detΛ_{K_j}, D_K=detΛ_K, E_j'=det πΛ_{B_j} (projection injective on B_j). Define I_j=[Λ_{K_j}:Λ_K⊕Λ_{B_j}]. Then D_j=D_K E_j'/I_j by orthogonal projection of concatenated lattice basis from K and graph B_j.

H_j=Λ_{K_j}/(Λ_K⊕Λ_{B_j}) injects into rational K/Λ_K by K-component along direct K+B_j (not orthogonal). H1 embeds into H2 since B1⊂B2 and Λ_{K1}∩(Λ_K+Λ_{B2})=Λ_K+Λ_{B1}. For z=k+b∈Λ_{K2}, A z=−d k+A b∈Λ_{K1}, with A b∈B1. In K-component quotient this means d H2⊂H1. Also H2/H1 is quotient of Λ_{K2}/Λ_{K1}, free of rank l=dim Z2−dim Z1=r1−r2. Hence its exponent divides d and at most l generators, so I2/I1≤d^l.

X maps πΛ_{B2} into πΛ_{B1}; kernel on this lattice exactly πΛ_{B1}: if X πx=0 with x∈B2 then A x lies in K∩B1=0, so x∈B1. Image Γ=π AΛ_{B2} rank l. Lift AΛ_{B2} is integer lattice in B1 graph T1=U0/d, where U0=U|ker X. Its covolume in real span≥1. Orthogonal π contracts graph volume by factor at least det(I+T1^T T1)^−1/2 ≥exp(−||U0||²/(2d²)); for any subspace of graph same bound since restrict base and trace log ≤||T1||². Thus detΓ≥exp(−||U0||²/(2d²)). Rank-volume formula for X|Z2 on lattice πΛ_{B2} gives
vol_l(T2)≥exp(−||U0||²/(2d²)) E1'/E2',
where T2=X|_{Z2⊖Z1} rank l, image in Z1. Therefore
D1/D2=(E1'/E2')(I2/I1)≤vol_l(T2) exp(||U0||²/(2d²)) d^l.
If l=0, K2=K1 and determinant equality; formula with empty volume1 valid. Normalize R>0, ell=l/R=b1−b2,L1=ln D1/R,L2=ln D2/R,e2=||T2||²/R. AMGM vol gives for ell>0:
L2≥L1−ell ln d−(ell/2)ln(e2/ell)−η/(2d²).
Actual e2>0 if ell>0. Use ||U0||²≤ηR. If ell=0 directly L2=L1 and continuous formula ell log=0, extra η loss weakens safely.

## 2. First X² quotient factor loses exactly first nil-layer energy

A0=1−η, generic rank2 raw transfer upper U2 (before energy/KL lattice losses) uses r2-volume X² with each factor ≤(A0/b2)^(r2/2). Factor X² on quotient chain Q0=V⊖Z2 → Q1=im X modulo im X∩ker X → W2=im X². Both maps isomorphisms dimension r2; determinant product equals volume X². First factor compression of X|Z2⊥, whose Frobenius energy≤R(A0−e2), since X kills Z1 and X|Z2⊖Z1=T2. If generalized zero-primary subspace L0⊂V, X preserves it; Z2⊂L0. Let v=||X|L0||²/R, z2=J2/R, j0=J1/R=z2+ell. First factor nil-primary reps L0∩Z2⊥ (dimension z2) has input energy≤R(v−e2). Orthogonal complement reps L0⊥ energy≤R(A0−v); output projection cannot increase Frobenius energy. Since nil-primary maps to corresponding nil-primary image, block triangular factor on those decompositions; determinant≤product AMGM volumes using nil and complementary energy. Thus normalized log vol(first factor)≤
1/2 [z2 ln((v−e2)/z2)+(b2−z2)ln((A0−v)/(b2−z2))],
zero-count convention zero terms.

Second factor nil reps within im N (N=X|L0), nil energy cap v1=||N|im N||²/R; whole factor energy cap A2=A0 u where u is top r2 singular energy fraction (or outward artificial cap A0 u_cap), as previously audited quotient-chain entropy. Unchanged single-factor variational penalty for μ≥0:
log vol(second)/R ≤ (b2/2)ln(A2/b2)−(1/2)[μ z2−b2 ln(1+(exp μ−1)v1/A2)].
Positive μ and artificial total A2 give valid weakened bound.

Subtract L2 lower from raw torsion bound for J=A^T C A², whose kernel K2, using exact integral volume identity (drop left kernel determinant≥1). Addition +(ell/2)ln(e2/ell) combines with first-factor AMGM:
z2 ln((v−e2)/z2)+ell ln(e2/ell)≤(z2+ell)ln(v/(z2+ell))=j0 ln(v/j0)
by weighted log concavity, optimizing e2=v ell/j0 (endpoints by conventions). Thus first factor plus compensation becomes exactly full rank1 nil-versus-nonnil AMGM on b1,j0, energy A0,v, plus constant −L1+ell ln d+η/(2d²). Uses e2 once; do not subtract again.

## 3. Independent second-transfer resource

Define c2 = L1−ell ln d−η/(2d²)−(b1/2)ln(A0/b1)+(b2/2)ln(A0/b2). For d4 use lower L1 from prior kernel-discriminant loss. Raw U2 originally includes two factor baseline b2 ln(A0/b2). By §2 and second-factor cap only, for any μ1,μ2≥0,
req2 ≤ U2−c2+(b2/2)ln u
−(1/2)[μ1 j0−b1 ln(1+(exp μ1−1)v/A0)]
−(1/2)[μ2 z2−b2 ln(1+(exp μ2−1)v1/A2)].
First AMGM full rank1 determinant gives KL, whose variational lower with μ1≥0 safe also when energies zero by limits. Second as above. Independent of prior U2 resource; uses first-factor energy only in D2 compensation, second-factor top cap once. Cannot simply replace U2 by U2−c2 then old b2 ln u or old two-factor entropy. Retain original U2 and use new inequality separately.

At μ1=μ2=0,u≤1, new necessary req2≤U2−c2, prune if U2 upper minus c2 lower <req2 lower. New u_min≥exp(2(req2−U2+c2)/b2), combine max with old u_min using outward lower (numerator≤0 after prune). Strengthens existing joint top allocation and u_cap inversion from U1.

For exact linear entropy lines, set μ1=μ2=μ>0,t=exp μ−1, δ*=U2−c2+(b2/2)ln u_cap−req2 (upper). After substituting cap, artificial A2=A0 u_cap and variational lower remain valid (combined expression .5 b2 ln(A2/b2)+.5 b2 ln(1+t v1/A2)=.5 b2 ln((A2+t v1)/b2) monotone in A2). If δ* upper negative prune. Tangent log at D1=1+t θ1,D2=1+t θ2, θ positive e.g. .3,.4,.5, constants C_i=ln D_i−1+1/D_i, gives
j0≤B+K_v v+K_v1 v1,
B=ell/2+δ*/μ+(b1 C1+b2 C2)/(2μ),
K_v=b1 t/(2μ D1 A0),
K_v1=b2 t/(2μ D2 A2).
All slopes positive. Since v1≤v, yields affine upper line. Or derive v1 lower=(j0−B−K_v v)/K_v1 and insert earlier joint first entropy analogous old mixed-factor derivation. Exact patch can start with standalone c2,u_min and affine lines only; stronger mixed v1 optional.

## 4. Exact point diagnostic

[Prototype source](evidence/q34-nested-D2-diagnostic.js) adds the independent c2 test, the alternate u_min and affine upper bounds taking v1≤v, retaining the old U2 and old entropy tests. The source does not invoke a whole-domain solver. At the two new exact input points (b1,b2,η,τ), the earlier D1+correlated predicate returns unexcluded for both. With the additional D2 predicate, one is pruned via its LP (reason 8) and the other remains unexcluded (reason −1). The original older witness still prunes by U1. [Native receipt](evidence/q34-nested-D2-diagnostic.json) exactly matches hosted V8 replay. Source SHA-256 `aecc116833fa288eb0932b765862c046a79efd3a34be63bc75242d9e3368ccbb`. These are only exact test points and not actual matrices. The generalization to all powers is given in [the nested all-power resource](All-Power-Nested-Discriminant.md). No unrestricted q34 or extra Lean count.

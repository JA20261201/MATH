# Coordinate-chart active-to-nil energy allocation (exact affine rank resource)

JA20261201 and GPT · 25 December 2026 · Independent research, not peer reviewed. No priority claim.

Ordinary mathematical result using the coordinate chart lemma. It links total cross rank, actual nil-primary cross energy and the existing common discriminator, especially when active determinant L1 is small. No q33 full closure claim; all ranks actual.

Let integral A, d=4, C=4I+A, K=ker C, V=K⊥, orthogonal A=[−4I,U;0,X]. R=||U||²+||X||²>0, s=dim K, r1=rank X, b1=r1/R, k=rank U, κ=k/R, η=||U||²/R. Z=ker X^n generalized zero-primary, η_N=||U|Z||²/R. Put W=K1=K⊕ker X, D1=det Λ_W, L1=ln D1/R. J=|d(Λ_K^*/Λ_K)|, Bdisc=ln J/R.

Choose coordinate chart W graph T over coordinate W0⊕E0, rank r≤2 lnD1/ln2 by [coordinate chart rank theorem](Coordinate-Chart-Rank-Defect.md). Coordinate blocks A=[B0,V0;P0,Y0], where B0 acts W0, E0 dimension r1. The invariance W and graph formula give A|W chart B0+V0T; since its actual kernel of corrected operator has dimension s, rank perturbation implies dim ker(B0+dI)≥s−r. Thus E_B0=||B0||²≥d²(s−r)=16(s−r) by Schur.

## 1. Integer coordinate column accounting

A|E0 is injective because ker A⊂W and W∩E0=0. Therefore each coordinate column in E0 is a nonzero integral vector, squared norm at least1. Let S be the number of E0 coordinate columns for which both V0 and Y0 column are nonzero. Each contributes squared norm at least2, so
S≤E_V0+E_Y0−r1≤R−r1+16r,
using E_B0≥16(s−r) and E_P0≥0.

Let E_zero be the coordinate span of E0 columns with Y0 column zero; let S0=W0⊕E_zero (coordinate subspace). Define M=P_{S0} Uᵀ|K in ambient Euclidean coordinates. For x∈Λ_K, Uᵀx=(Aᵀ+dI)x is integral; projecting onto coordinate S0 preserves integrality. Let p=rank M. Outside S0 are Y0-nonzero columns. Among these the V0-nonzero ones contribute rank at most S. The remaining outside columns have V0=0, so for k=(k0,Tk0)∈K⊂W their row of Uᵀk is
〈(A+dI)e_i,k〉=〈(Y0+dI)e_i,Tk0〉,
which collectively factors through the rank-r map k→Tk0. Thus lost rank at most S+r, and
p≥k−S−r≥k+r1−R−17r.                               (1)

## 2. Large subspace of projected output lies in the nil-primary region

Let S_good=(W0∩W)⊕(E_zero∩ker(TV0)), an orthogonal sum within S0. First component has codimension r in W0. The second has codimension at most r in E_zero. For y in the second component, A y=(V0 y,0) lies in W (T V0 y=0), hence y∈ker(CA²)=K2⊂K⊕Z. First component already lies in W⊂K⊕Z. Thus S_good⊂K⊕Z and its codimension in S0 is at most2r.

Since Uᵀ outputs in K⊥,
||P_{S_good} Uᵀ||²≤||P_{K⊕Z}Uᵀ||²=||P_Z Uᵀ||²=η_N R.
The complementary projected map M_bad into S0⊖S_good has rank at most2r. The full M energy ≤ηR. Thus if p positive singular squares of M are sorted decreasingly, put a=min(p,2r) and l=p−a. By rank-a PSD interlacing for MᵀM=M_goodᵀM_good+M_badᵀM_bad, the lowest l positive squared eigenvalues sum at most η_N R (if 2r≥p tail empty). Their total plus top a sum is ≤η R.

## 3. Exact lower volume and affine consequence

Apply the previously independently audited total-cross rank discriminator argument to M: Kc=ker(M|K), H=Λ_K^*∩Kc⊥, det H=D_Kc/D_K. H'={x∈H: dx∈Λ_K} has index J_H≤J. The mixed pairing d〈H',H〉 integral determinant gives det H≥(d^p J_H)^−1/2≥(d^p J)^−1/2. Since MΛ_K is an integral image lattice in coordinate space S0, its covol≥1. Exact rank-volume formula gives
vol_p M≥(d^p J)^−1/2.
This is why coordinate projection matters; no extra D1 image denominator is needed.

Let e_a,e_l be top/tail singular-square sums, e_a+e_l≤ηR, e_l≤η_NR. AMGM and the volume lower give
a ln(a/e_a)+l ln(l/e_l)≤p ln d+ln J,
with empty factors zero. For any fixed positive λ≤μ, tangent x ln(x/e)≥(1+lnρ)x−ρ e at x=ρe yields
(1+lnμ−ln d)p+(lnλ−lnμ)a ≤ln J+λ ηR+(μ−λ)η_N R.
Assume cμ=1+lnμ−ln d>0. Substitute p lower (1) and a≤2r (coefficient lnλ−lnμ≤0). Divide by R and use r/R≤2L1/ln2 with negative coefficient. Since d=4, the exact affine necessary condition is
cμ (κ+b1−1)−[17cμ+2ln(μ/λ)]·(2L1/ln2)
 ≤ Bdisc+λ η+(μ−λ)η_N.                             (2)
No new nonlinear dimensions: κ,Bdisc,η_N are the existing shared quantities; choose any fixed positive rational λ,μ satisfying coefficient sign. The row can be weak when L1 large. If rank lower in (1) is negative, using it still safely weakens the row. All rank-zero/energy-zero cases follow from empty-group tangent conventions.

At L1=0 (D1=1), r=0 and W=coordinate W0. Then E_V0+E_Y0=R−||U0||², so improve (1) to p≥k+r1−R+η0 R, and a=0. Exact entropy yields p ln[p/(d η_N R)]≤ln J. In particular Bdisc=0 implies
η_N≥(κ+b1−1+η0)_+/d.
This can be stronger than the trivial η_N≥η0. Also the proof works without Bdisc=0 via (2). The direct nil-energy bridge gives original row E_0≥R(v0+η_N), so this interacts with the necessary q33 norm-aware row 928j0−850(v0+η_N)>107(1−16g). No equality or counterexample realization assertion.

This is an independent rank/energy allocation resource, not an added volume subtraction. It keeps the exact dependence on rational chart rank, and uses only integer matrix entries, primitive-lattice determinant and exact projection geometry. The constant 17 arises from d²=16 in E_B0 and one additional graph-rank contribution; if actual coordinate block energies are known, retain S+r instead of the crude 17r.

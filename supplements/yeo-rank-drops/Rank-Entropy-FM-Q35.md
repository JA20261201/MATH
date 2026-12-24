# Unrestricted quarter-grid saturation at q≥35: joint quotient-chain entropy and exact LP

JA20261201 and GPT · 25 December 2026 (UTC+8) · Independent research · Unreviewed, no priority claim.

**Theorem.** In the integral model of Junho Yeo's [First Two Rank Drops](https://hexagonmath.org/pdf/2612.05691v1), d=4 and q≥35 imply exact saturation F_k=16k for every n≥k, without structural or spectral assumptions. We prove this by combining the prior [q36 proof](Rank-Norm-Dual-Q36.md), [higher-power arithmetic](Higher-Power-Norm-Entropy.md), [exception-adjusted trace](Exceptional-Orbit-Trace.md), [quotient-chain entropy](Quotient-Chain-Nil-Entropy.md), [joint entropy](Multi-Power-Joint-Entropy.md), and exact Fourier–Motzkin elimination. The full initial domain has been exhausted with exact BigInt arithmetic; intermediate lower precisions and the full general conjecture remain open. This is a computer-assisted written proof, not end-to-end Lean.

## 1. Setup, transfer, and compact domain

Let d=4, q=35, C=4I+A with integral square A, E=||A||²_F. Let h count Smith factors of C divisible by 2^(q+2), including zero, s=dim ker C, a algebraic multiplicity of −4. By Schur, E≥16a, so h≤a implies E≥16h. Suppose h>a and E≤16h; H=h−s>0. Orthogonal splitting over ker C gives A=[−4I U;0 X], C=[0 Y], Y=[U;4I+X] injective. Write R=E−16s>0, η=||U||²/R, A0=1−η=||X||²/R, τ=tr X/R, r_j=rank X^j, b_j=r_j/R, z_j=1/b_j for j=1,2. If R=0 or relevant target rank zero, transfer below contradicts H>0. R≤16H.

Use the audited [transpose-polynomial transfer](Stacked-Volume-Threshold.md) and [q36 joint volume proof](Rank-Norm-Dual-Q36.md): L_j=AᵀA^j and L'_j=AᵀA^j(A−I) induce maps coker C→coker L_j C and filtered equivalent. Since Aᵀ injective on im A, ker L_j=ker A^j and analogously filtered. Kernel killed by 4^j (extra odd factor5 for filtered). Choose the subgroup of H high finite cyclic Smith factors capped at order 2^(q+2); the induced image subgroup has total order at least 2^[(q+2−2j)H], since its kernel is killed by 4^j; thus each of four targets needs normalized log torsion at least req_j=(35−2(j−1))ln2/16, j=1,2. Maximal-minor gcd≤nonzero singular volume. Target ranks r_j for unfiltered and rank X^j(X−I) for filtered, using Y injective and Y im X^j⊂im A.

Compact rank domain: b1∈[4/5,3], b2∈[1/2,2], 0≤η≤1/5, |τ|≤3/2, b2≤b1 and |τ|≤sqrt(A0 b2). This follows exactly as q36 using baseline f_j(z)=[ln(4+√z)+(j+1)ln z/2]/z, tangent g_j=.1+(ln5−.1+(j+1)ln z/2)/z. Monotone derivative numerator; exact interval prechecks at z1=1/3,5/4 and z2=1/2,2 show endpoint exclusion. For η≥.2, j2 baseline max≤.1+1.5 exp((2ln4−.2)/3−1)<req2, checked exactly. Trace Cauchy on im X² gives |τ|≤sqrt(A0 b2)≤sqrt2. Initial rectangle and clipping use these necessary inequalities.

## 2. Unfiltered, filtered and top-energy bounds

For z=1/b_j, define S0=sqrt[A0(16+(8τ+A0)z)]+η√z. The stack AᵀY|W_j has bottom nuclear bound ≤r_j√z S0, top energy ≤16ηR, where W_j=im X^j. Original stack lemma from q38, in sharpened form before dropping mean term, gives for any L>0 the normalized upper
b_j[ln L+S0/L−1+8eη/L²−(j+1)ln b_j/2+j ln A0/2].
Take minimum with old stack L=S0 and baseline
b_j[ln(4+√z)−(j+1)ln b_j/2+j ln A0/2].
The new code may choose L rational from outward interval approximating (S0+sqrt(S0²+64eη))/2; any positive L valid. If S0 cannot lower-bound positive, use baseline. Denote this upper U_j. No need L optimization proof. Unfiltered U1,U2 <req_j are immediate prunes.

Filtered test uses q37 audited argument unchanged. Let r'=rank X^j(X−I)>0, z'=R/r', t=max(τ,0). Since X−I acts on quotient after removing its kernel (dimension g_1), trace reduced by g_1, energy decreased accordingly. The factor X−I squared energy on relevant domain ≤R D_j, D_j=A0+b_j−2τ. Bound other j X factors by A0R. Put S_f(z')=sqrt[A0(16+(8t+A0)z')]+η√z', c=S_f'(1)/S_f(1). Log S_f concave; tangent at1 and stack penalty ≤eη/(2A0) remove z' by scalar maximization:
F_j=c+(j+2)/2 exp((2ln S_f(1)−2c+j ln A0+ln D_j+eη/A0)/(j+2)−1).
If D_j≤0 cannot have positive rank, otherwise F_j≥req_j necessary. This remains the earlier conservative bound.

Let u fraction of X squared singular energy in top r2 and p=b2/b1. Then u≥p. For X² use top-r2 exterior volume of X twice, gaining b2 ln u relative to U2. For X full rank volume use AMGM on top and bottom groups, gaining −b1 KL(p||u)/2 relative to U1. Thus u≥exp((req2−U2)/b2), and KL(p||u)≤2(U1−req1)/b1. Code computes u_min outward lower; if u_min>p_max, uses monotone KL lower at p_max,u_min to prune. For upper ucap, Pinsker u≤p+sqrt((U1−req1)/b1), then 8 exact KL lower bisection steps at p_max tighten (every lowered upper endpoint proved). ucap≥u and [u_min,ucap] nonempty; δ2'=U2+b2 ln ucap−req2≥0 necessary. No simultaneous summing these penalties with unrelated nil entropy; every additional entropy bound below is independently valid.

## 3. Arithmetic/Schur resources at j=1 and j=2

Let N be X restriction to its generalized zero-primary in orthonormal basis, J=rank N, J2=rank N². Define j0=J/R, l=b1−b2=(J−J2)/R, v=||N||²/R, v1=||N|im N||²/R, g=(a−s)/R. Let x,y be squared spectral energy /R of retained even-constant and odd-constant nonzero irreducible factors after removing −4 and zero. Then rank identity b_j=J_j/R+g+m_e/R+m_o/R; Schur energy 16g+x+y+v≤A0. Elementary trace bounds T_e≤X_e/2, T_o≤X_o imply
(i) 16g+x+v≤A0,
(ii) 20g+x/2+v≤A0−τ.
All variables nonnegative. Use rank-norm bounds m_e≤X_e−2α₂ ln2, m_o≤X_o, α₂=ν₂ f(0) even-factor norm valuation.

[Higher-power truncated torsion theorem](Higher-Power-Norm-Entropy.md): q_j=q−2(j−1), J_j rank N^j, H'=h−a>0. Remove generalized −4 saturated lattice and use exact cokernel sequence with zero primary and invertible remainder. |4^j G0|≤4^{J_j} by image of saturated im N^j lattice. Capped high subgroup G gives L=q_j H', K=G∩G0, quotient Q⊂G'', D_j=4^jG/4^jK quotient of Q exponent≤2^q_j. Then L≤2J_j+ν₂f(−4) and L≤2J_j+(q_j/2)α₂, so α₂/R≥2(1/16−g)−4(J_j/R)/q_j. The [audited normalized auxiliary](Q35-Normalized-Spectral.md) α=69/50, β=1.439 gives ν₂f(−4)+2α α₂≤(β/ln2)X_e. Set Γ_j=2+8α/q_j, T_j=q_j/32, C_1=.897,C_2=.891 (exact rational upper of β/(ln2 Γ_j) checked with ln2>.6931). Combining yields
(iii-j) 16 T_j g+C_j x+j0≥T_j+(b1−b_j).
Rank-norm resources, after J_j/R=j0−(b1−b_j):
(iv-j) A00 g+v≤A0−b1−ln2/4+χ_j j0−(χ_j−1)(b1−b_j),
A00=15−4ln2, χ_j=1+8ln2/q_j.

Strong fourth trace uses the separately [audited exceptional-orbit adjustment](Exceptional-Orbit-Trace.md) to effective r=.665. Away from g0(z)=z²−2z+2, composed cyclotomic resultant scalar certificate gives T_e≤X_e−r m_e−α₂ ln2 (for retained other factors), r=133/200. Exceptional normalized degree z0 has X_g=2z0 R, T_g=z0 R, α_g=z0 R/2; allow extra p0 z0 in trace with p0=.012>r−1+ln2/2. The orbit's ν₂g0(−4)=1 and ν₂g0(0)=1 imply normalized characteristic slack Δ_j z0, Δ_j=2C_j−(1+2α)/(2Γ_j)>.9>C_j p0/r. Define adjusted x'=x−(p0/r)z0≥0. Substituting x' weakens (i),(ii), preserves (iii-j) by slack, leaves (iv-j) unchanged, and removes exceptional extra trace in both fourth rows. Thus for same g,v,j0, x' the following necessary resources hold in addition:
(v-j) H4 g+r x'+(1+r)v ≤(1+r)A0−r b1−ln2/8−τ+K4_j j0−(K4_j−r)(b1−b_j),
H4=20+15r−2ln2, K4_j=r+4ln2/q_j.
This is effective LP resource, not false universal stronger trace for unadjusted x. Rename x' as LP x below.

## 4. Entropy upper lines for j0 (all independently necessary)

Define δ1=U1−req1≥0, A2=ucap A0>0, k=b1/A0, k2=b2/A2, δ2'=U2+b2 ln ucap−req2.

(a) Nil-primary rank-volume split at X: orthogonal ker N complement plus invertible primary coordinates, Gram Schur formula yields normalized loss b1 KL(j0/b1||v/A0)/2; hence j0≤kv+√(b1 δ1) by Pinsker. Variational inequality with μ>0:
j0≤[2δ1+b1 ln(1+(expμ−1)v/A0)]/μ.
For each rational μ and anchor u0, tangent at D=1+(expμ−1)u0 replaces ln by lnD−1+argument/D; gives affine upper slope/offset. If p≤u, analogous one-sided KL bounds hold by Jensen.

(b) Old last-factor nil entropy at M1=X|im X (rank r2), nil restriction N|im N rank J2, energy v1R. Total M1 energy and top-r2 X energy each ≤A2 R. Use artificial total A2 and Gram Schur split to give j0≤l+k2 v1+√(b2 δ2'), and variational j0≤l+[2δ2'+b2 ln(1+(expμ−1)v1/A2)]/μ. Taking v1≤v gives additional j0 upper line. Each tangent yields outward K2,B2 with j0≤K2 v1+B2, hence v1≥(j0−B2)/K2.

(c) [Quotient-chain two-factor entropy](Quotient-Chain-Nil-Entropy.md) (new): Q_i=W_i/K_i (W_i=im X^i, K_i=W_i∩ker X^(2−i)), B_i induced by X is isomorphism dimension r2, det product exactly vol_{r2} X². Each compression squared energy ≤top-r2 X energy≤A2 R. Nil subspace (W_i∩L0)/K_i dimension J2 survives both, nil energy≤vR; last factor input reps lie in imN, giving v1 bound. Separate block triangular determinant AMGM: both factors pay nil KL. Therefore independent j0≤l+k2 v+√(b2 δ2'/2), plus tangent j0≤l+[δ2'+b2 ln(1+(e^μ−1)v/A2)]/μ. More tightly, sum same μ variational with nil upper v and v1, using same tangent D:
j0≤B2+K2(v+v1),
K2=b2(expμ−1)/(2μ D A2), B2=l+[δ2'+b2(lnD−1+1/D)]/μ.
Take outward upper coefficients. Then both j0≤B2+2K2 v and v1≥(j0−B2)/K2−v valid. No sum with unrelated top-group entropy penalty.

(d) Joint three-group first entropy. Bottom L=r1−r2 positive X singular energy ≤A0R(1−u_min). Bottom J singular energy ≤vR by KyFan minimum on kerN⊥. Stronger bottom L ≤(v−v1)R: project im N into ker N⊥, dimension J2, norm of N restriction at least v1 because N=N P and projection contraction; orthogonal complement within kerN⊥ dimension L has energy≤v−v1, and lies in kerX⊥. Split positive singular values into bottom L, next J−L, top r1−J. Normalized energies u0,u1,u2; count fractions l/b1,(j0−l)/b1,1−j0/b1. Group AMGM and variational KL with tilts e^(λ+μ),e^μ,1 give
λ l+μ j0 ≤2δ1+b1 ln[1+(e^μ−1)(u0+u1)+e^μ(e^λ−1)u0].
Let a=e^μ−1,B=e^μ(e^λ−1), u0+u1≤v/A0, u0≤min(1−u_min,(v−v1)/A0).
Use first cap 1−u_min and log tangent for affine upper line. Using second cap and lower v1 from (b) gives log argument ≤1+(a+B)v/A0−B(j0−B2)/(K2 A0); lower from (c) gives same with a+2B. Tangent at any positive anchor D0, move negative j0 coefficient to LHS:
[μ+b1 B/(K2 A0 D0)]j0 ≤ [b1(a+cB)/(A0 D0)]v + 2δ1−λ l + b1[ln D0−1+1/D0+B B2/(K2 A0 D0)],
where c=1 for old last-factor bound and c=2 for mixed chain bound. Positive denominator; take outward slope/offset upper, even if offset negative. Deterministic finite families of rational μ,λ,u0 in code; no optimization assumption. All lines valid individually, use minimum not addition. Include j0≤b1.

## 5. Exact lower-envelope and Fourier–Motzkin prunes

As all resource inequalities become weaker when j0 increases, replace actual j0 by min valid upper lines a_i v+d_i, coefficients fixed at outward upper endpoints per outer box. Sort decreasing slopes and ascending equal-slope offsets, retain lower; exact rational lower-envelope stack with increasing breakpoints covers v≥0 up to A0_hi, activity intervals outward floor/ceil. For each active line, substitute j0=a_i v+d_i.

Rows (i),(ii),(v-1),(v-2) are positive-x-coefficient upper x bounds U_i=(R_i−G_i g−V_i v)/X_i, X_i>0. Weaken RHS upward and coefficients downward since g,v,x≥0. Rows (iii-1),(iii-2) and x≥0 are lower x bounds L_i=(r_i−g_i g−v_i v)/x_i, x_i>0; use exact T_j, larger C_j, lower l. x feasible only if every lower≤every upper: cross multiplication gives (G_i x_k−g_k X_i)g+(V_i x_k−v_k X_i)v≤R_i x_k−r_k X_i. Add two rank-norm rows and g≥0. Eliminate g exactly: for a_pos>0>a_neg in ag+bv≤c pairs, multiply by −a_neg and a_pos then add; include direct a=0 rows. This gives necessary one-dimensional inequalities Bv≤C. Intersect exact rational intervals with v activity bounds; strict emptiness only prunes. If all active line intervals empty, impossible. Two-stage use preliminary entropy lines, then expanded joint mixed lines. Finite exact FM elimination independently audited, with the lower-envelope and elimination approach detailed in [the d16 proof](D16-Q1049-Higher-Power.md). The [q36 three-resource direct dual](Rank-Norm-Dual-Q36.md#7-third-rank-norm-resource-and-exact-dual) using only j1 Pinsker remains as an earlier cheap prune, with q, C updated as above; valid because same weaker resources hold.

## 6. Exact arithmetic, full coverage and conclusion

Exact fixed-point scale10^9 with mathematical floor/ceil all signed endpoints; square root integer Newton. ln range-reduce [1,2), 12-term atanh, rigorous upper tail <1 unit; exp range-reduce [0,1], degree16 Taylor tail <1 unit and squaring/reciprocal. Prechecks prove elementary tails, ln2 lower .6931, Euler upper2.719, normalized C1/C2 and exceptional Δ bounds, rank and η compact cutoffs. Strict lower req checks (req floor) and exact coefficient outward signs. Prune histogram: 0 impossible domain; 1,2 unfiltered req; 3 joint top-energy KL; 4,5 filtered req; 6 old direct dual; 7 impossible cap/budget; 8 preliminary FM; 9 expanded joint FM. Unpruned split integer midpoint on max weighted width [1,1,2,1]; tiny unresolved is failure. Both sides include midpoint; domain clipping only necessary outward constraints. Final assert no pending, no fail, count=2*steps+1, histogram terminal sum=steps+1. No Lean full formalization claim.

**Exact verification.** The [whole-domain checker](evidence/q35-quotient-chain-fm-certificate.js) starts from the single compact-domain root above. Node v24.24.0 completed from that initial root, with only programmatically serialized, count- and geometry-checked checkpoints used on interruption. Final output:

```json
{"count":591711,"hist":[0,6803,13963,55295,13,4,4450,0,206476,8852],"left":0,"steps":295855,"cache":200000,"pending":[]}
```

An independent V8 forest replay of the final 12-root frontier at 474,999 checked nodes (the exact, programmatically captured native prefix) completes 116,712 more nodes. Every root and pruning predicate was independently audited; the six batch outputs agree exactly with the native final count, split count, and full histogram. [Native completion receipt](evidence/q35-quotient-chain-fm-certificate.log) · [Exact frontier and six replay receipts](evidence/q35-trusted-forest-receipt.json). A separate experimental hybrid with manually transcribed checkpoints is explicitly not part of this proof. The executable starts at the original single root and may be run without any checkpoint. Both completed runs use the same outward fixed-point arithmetic; no floating numerical LP decision is used. The matrix reduction and code predicates were independently reviewed, including the compact domain and equality argument.

Thus a contradiction has been proved for E≤16h with h>a at q=35, and Schur handles h≤a. This proves E≥16h. For equality E=16h, the contradiction excludes h>a, and E≥16a≥16h forces a=h. Equality in Schur triangularization means all remaining eigenvalues and off-diagonal entries vanish; real A is then −4P, for an orthogonal projection P of rank h with 4P integral. Conversely, if 4P integral, C=4(I−P) satisfies C²=4C; for z∈im_Q C∩Z^n, Cz=4z, so its finite torsion cokernel is killed by 4. Thus h=rank P for every positive q. For a prescribed rank deficit k, h≥k by Smith equivalence, and E=16k is attained by diagonal deletion with rank-k P; equality forces h=k. Higher q follows by Smith divisibility monotonicity. This is the exact minimum for all n≥k at every q≥35, not a claim that q=34 is impossible or that the entire conjecture is solved.

## Independent full-domain replay

A second independent V8 run started at the original single root and completed all 591,711 nodes, 295,855 splits and 295,856 terminals. All 23 raw intermediate checkpoints passed the forest identities and disjoint-interior check; no hybrid or hand-transcribed checkpoint was used. The [raw final receipt](evidence/q35-independent-full-v8-receipt.json) exactly matches every native whole-domain count and histogram. This is independent computer-assisted corroboration, not a Lean theorem.

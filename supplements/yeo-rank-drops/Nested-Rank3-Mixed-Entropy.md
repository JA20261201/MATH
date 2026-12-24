# Nested rank-three mixed entropy resources

JA20261201 and GPT · 25 December 2026 (UTC+8) · Independent research · Unreviewed, no priority claim.

Independently reviewed written necessary inequalities, no q34 proof or threshold claim. This extends [quotient-chain rank-j entropy](Quotient-Chain-Nil-Entropy.md) and [q35 mixed two-factor entropy](Rank-Entropy-FM-Q35.md) to three powers and nested nil energy caps.

Let r_j=rank X^j, b_j=r_j/R, A0=||X||²/R, j0=J_1/R, J_i=rank N^i for the nilpotent zero-primary restriction N=X|L0. For k=1,2,3 define l_k=b1−b_k=(J1−J_k)/R (l1=0), v_i=||N|im N^i||²/R for i=0,1,2 (v0=v). Then v≥v1≥v2≥0 because invariant images nested and restriction energy monotone. Nil ranks likewise. If desired add l3−l2≤l2, since J_i−J_{i+1} nonincreasing for nilpotent Jordan chains.

## 1. Mixed quotient-chain loss for each rank

Suppose U_j is the old normalized unfiltered bound, req_j=(q−2(j−1))ln2/16 and δ_j=U_j−req_j≥0. With rank j cap ucap_j on top-r_j fraction of ||X||² from earlier rank-pair volume tests, define A_j=ucap_j A0. Each Euclidean quotient chain compression B_i, i=0..j−1, has domain dimension r_j, so its squared Frobenius energy ≤sum top r_j σ(X)²≤A_j R, by restriction and projection contraction. Nil diagonal input representatives lie in W_i∩L0=im N^i, hence nil block energy ≤v_i R. Thus compare each determinant to artificial total A_j R; normalized base improves from U_j to U_j+(j/2)b_j ln ucap_j. Put δ'_j equal this base minus req_j (nonnegative necessary). No double counting with independent top-rank KL tests.

Each quotient-chain factor pays its own binary entropy loss, as in general proof, with nil count p_j=J_j/r_j=(j0−l_j)/b_j. Applying variational KL for μ>0 and summing all j factors gives
j μ (j0−l_j) ≤ 2δ'_j + b_j Σ_{i=0}^{j−1} ln(1+(expμ−1)v_i/A_j).
Replacing actual block energies by v_i enlarges logs even if v_i/A_j>1; no KL evaluation outside [0,1]. For a=expμ−1 choose positive tangent D=1+a u0, c0=lnD−1+1/D. Then the necessary affine line in primal variables j0,v,v1,v2 is
j0 ≤ l_j + (2δ'_j/j+b_j c0)/μ + [b_j a/(j μ D A_j)] Σ_{i=0}^{j−1} v_i.
Different anchors per factor may sharpen, but one common is valid. From v_i≤v also retain ordinary Pinsker j0≤l_j+(b_j/A_j)v+sqrt(b_j δ'_j/j).

## 2. Nested bottom singular-energy bounds at rank 1

Let M=ker N^⊥ within L0, dimension J1. Project im N^i orthogonally onto M. The image M_i has dimension J_{i+1}, because kernel of projection restricted to im N^i is im N^i∩ker N. Since N=N P_M, restriction N|im N^i factors through the contraction P_M|im N^i into M_i, hence ||N|M_i||²≥v_i R. Orthogonal complement of M_i in M has dimension J1−J_{i+1} and energy ≤(v−v_i)R. M⊂ker X^⊥ (ker X=ker N), so minimum principle gives bottom L=J1−J_{i+1} positive singular squared values of X total ≤(v−v_i)R. Thus simultaneously:
- bottom L2=r1−r2 squared energy ≤(v−v1)R;
- bottom L3=r1−r3 squared energy ≤(v−v2)R;
- bottom J1 squared energy ≤vR.
These are cumulative bounds, not three disjoint energy charges. Also top-r_k lower fraction umin_k from higher-power volume (u_k≥exp(−2δ_k/(k b_k))) gives bottom L_k fraction≤1−umin_k, since top r_k and bottom r1−r_k partition all positive singular values of X.

Partition positive singular values into bottom L2, next L3−L2, next J1−L3, remaining r1−J1. All group counts nonnegative as nil rank chains. Let corresponding energy fractions u0,u1,u2,u3, and cumulative U2=u0, U3=u0+u1, U_N=u0+u1+u2. By groupwise AMGM the first-power rank1 volume upper loses b1 KL(count fractions||energy fractions)/2. Variational KL under exponential tilt: for μ,λ2,λ3≥0, tilt bottom L2 by μ+λ3+λ2, next L3−L2 by μ+λ3, next J1−L3 by μ, remainder0. Thus
λ2 l2 + λ3 l3 + μ j0 ≤ 2δ_1 + b1 ln[1+a U_N+B2 U2+B3 U3],
a=e^μ−1, B2=e^{μ+λ3}(e^{λ2}−1), B3=e^μ(e^{λ3}−1).
Use U_N≤v/A0, U2≤min((v−v1)/A0,1−umin2), U3≤min((v−v2)/A0,1−umin3), all simultaneous. Choose either upper for each bottom cumulative separately. For any positive D tangent, log≤lnD−1+arg/D, giving an affine primal constraint in j0,v,v1,v2 (μ>0). For both nil bounds the slope pattern is
j0 ≤ [2δ_1−λ2 l2−λ3 l3+b1(lnD−1+1/D)]/μ
 + [b1/(μ A0 D)] [(a+B2+B3)v−B2 v1−B3 v2].
When choosing one top-fraction bound, replace its term by constant Bk(1−umin_k) inside log and adjust tangent offset accordingly. All coefficients exact if using rational interval logs and exponentials. This improves the earlier two-bottom-group KL using three cumulative nil scales; do not add separate entropy losses for same power.

Finite numerical diagnostics with these nested inequalities, the [joint spectral-trace](Joint-Spectral-Trace-Resource.md) and [norm-rank tangent resources](Strengthened-Norm-Rank-Tangents.md) still exhibit feasible relaxed parameters; they are not actual integer-matrix counterexamples. No exact q34 threshold is claimed. As independently checked, empty groups use the 0 log convention; a positive count with zero singular energy is impossible if the transfer has its required positive rank, and A_j=0 likewise contradicts positive rank. The prior top-rank cap constrains actual energy, not a second entropy subtraction; the rank-1 grouped bound is a separate necessary inequality.

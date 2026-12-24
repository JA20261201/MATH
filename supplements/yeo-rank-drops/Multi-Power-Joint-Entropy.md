# Multi-power joint nilpotent entropy lines

JA20261201 and GPT · 25 December 2026 (UTC+8) · Independent research · Unreviewed, no priority claim.

This is an independently reviewed general extension of the [audited two-power joint entropy lemma](Joint-Entropy-LP-Resources.md) to any finite family of positive powers. It does **not** certify a new threshold. No pre-existing checker was rerun. A small independent coarse numerical single-power scan at d4/q35–34 using j=1..4 did not by itself yield a negative margin; power 2 was strongest among single-power relaxations. The purpose is a simultaneous necessary inequality family.

## Setup and single-power lines
Use prior notation from [Higher-Power-Norm-Entropy.md](Higher-Power-Norm-Entropy.md): normalized residual energy R>0, A0=1−η>0, real orthogonal C-kernel quotient X, nilpotent primary restriction N, r_j=rank X^j, J_j=rank N^j, b_j=r_j/R, z_j=J_j/R, z=z_1, v_i=||N|im N^i||²/R, v=v_0. Since nonzero Jordan primary ranks unchanged, r_1−r_j=J_1−J_j, so l_j=b_1−b_j=z−z_j, a nondecreasing sequence. If positive transfer requirement excludes rank0, assume each selected r_j>0. Let U_j be a valid unfiltered log-torsion upper per R retaining uniform top-r_j AMGM for each of its j X factors; req_j=(q−(j−1)b)ln2/d² under the proposed plateau counterexample. Assume j selected only with q−(j−1)b>0. Let δ_1=U_1−req_1≥0.

Write u_j for fraction of total squared singular energy of X in its largest r_j singular values. Then p_j=b_j/b_1≤u_j≤1 by ordering. First-power X volume by two-group AMGM gives
  req_1 ≤ U_1 − (b_1/2) KL(p_j || u_j).
Consequently an upper cap û_j≥u_j is min(1,p_j+sqrt(δ_1/b_1)) by Pinsker, or any certified sharper monotone KL upper-root bound. The j-power product separately yields
  req_j ≤ U_j + (j b_j/2) ln u_j,
hence lower cap u_min,j=exp(2(req_j−U_j)/(j b_j))≤u_j whenever U_j≥req_j. Any û_j<u_min,j is contradictory.

Set A_j=A0 û_j. In the last X factor M=X|im X^{j−1}, rank is r_j, its nilpotent primary is im N^{j−1} and restriction rank J_j. Frobenius energy of M is at most sum of top r_j squared singular values of X, because rank M=r_j and M is a restriction of X. Hence its total is ≤A_j R, and its nilpotent energy is v_{j−1}R≤A_jR. Use the exact Gram Schur factor bound there, while bounding the other j−1 exterior factors by same uniform cap A_j. This direct artificial-cap argument (not subtracting unrelated entropy corrections) gives
  req_j ≤ U_j+(j b_j/2)ln û_j − (b_j/2) KL(z_j/b_j || v_{j−1}/A_j).
Define δ'_j=U_j+(j b_j/2)ln û_j−req_j. If negative, prune. Otherwise Pinsker yields a linear bound
  z ≤ l_j + (b_j/A_j) v_{j−1}+sqrt(b_j δ'_j).
The entropy variational inequality, for any μ_j>0, also gives
  μ_j z_j ≤ 2δ'_j+b_j ln(1+(e^{μ_j}−1)v_{j−1}/A_j).
Tangent ln y≤ln D_j−1+y/D_j at any positive D_j turns this into
  z ≤ K_j v_{j−1}+B_j^line
where K_j=b_j(e^{μ_j}−1)/(μ_j A_j D_j)>0 and B_j^line=l_j+[2δ'_j+b_j(ln D_j−1+1/D_j)]/μ_j. Either Pinsker or any such tangent provides a valid lower v_{j−1}≥(z−B_j^line)/K_j (negative RHS harmless).

## Nested nilpotent band energies
Let M0=(ker N)^⊥ inside the generalized zero primary of X, and M_i=P_{M0}(im N^i). These are nested subspaces of M0. dim M_i=dim im N^i−dim(im N^i∩ker N)=J_{i+1}. Since N=N P_{M0} and P_{M0}|im N^i is a contraction into M_i, ||N|M_i||²≥||N|im N^i||²=v_i R. The orthogonal complement M0 ⊖ M_{j−1} therefore has dimension J1−J_j and N-energy ≤(v−v_{j−1})R. As ker X=ker N by invertibility of the complementary primary block, M0 is contained in the positive-singular domain of X. Ky Fan minimum principle gives BOTH cumulative bounds on the ascending positive-singular energy fractions:
  u_{≤J1} ≤ v/A0,
  u_{≤L_j} ≤ min(1−u_min,j,(v−v_{j−1})/A0), L_j=r1−r_j.
These all hold simultaneously; the subspaces need not themselves be singular vector spaces. No separate KL losses have been added.

## Multi-threshold variational line in z,v
Partition ascending positive singular values of X by nested cutoffs L_2,...,L_Jmax,J1 (omit empty bands or use endpoint convention). Let p,u denote group count and squared-energy fractions. Groupwise AMGM gives req1≤U1−(b1/2)KL(p||u). For any μ>0 and λ_j≥0, tilt the first J1 slots by μ and the first L_j slots additionally by λ_j. Relative entropy against the tilted probability law gives
  μ z + Σ λ_j l_j ≤ 2δ1+b1 ln Z,
where, by telescoping the nested exponential weights,
  Z=1+a u_{≤J1}+Σ W_j u_{≤L_j},
  a=e^μ−1, W_j=e^{μ+Σ_{k>j}λ_k}(e^{λ_j}−1)≥0.
This equality follows because the cumulative cutoff L_i receives all λ_j with j≥i, and differences of successive exponential tilt weights are exactly W_i.

For any subset S of selected j indices use nilpotent-restriction bounds on prefixes in S and fixed top-energy lower bounds on the others. Put
  W=Σ_{j∈S}W_j,
  M=Σ_{j∈S} W_j/K_j,
  B=Σ_{j∈S} W_j B_j^line/K_j,
  F=Σ_{j∉S}W_j(1−u_min,j).
Using prior v_{j−1} lower lines yields
  Z ≤ Z' = 1+F+[(a+W)v−M z+B]/A0.
Because Z>0, Z'>0 at every feasible point. For any D>0, log-tangent at D gives the **single explicit linear upper line**:
  [μ+b1 M/(A0 D)] z
  ≤ [b1(a+W)/(A0 D)] v
    +2δ1−Σ λ_j l_j
    +b1[ln D−1+(1+F)/D+B/(A0D)].
Denominator coefficient on z is strictly positive. This line can be substituted into every characteristic/rank/trace necessary resource involving z=z1 after replacing each z_j by z−l_j. All positive coefficients on z remain monotone in the relaxed direction. This simultaneously exploits j=2,3,4 and any further j without summing independent KL losses on the same X volume. For Jmax=2, it reduces exactly to the existing two-power joint formula. It introduces no v_i subdivision variables; outer rank ratios b_j can be maintained or separately bounded.

## Scope
No assertion that this family by itself closes d4 q35 or q34; it supplies rigorous stronger simultaneous resources for an eventual exact checker. New coarse independent single-power scan used d4 richer auxiliary α=1.211, c=33/16, j=1,2,3,4, q35/q34, filtered quotient numerically optimized over γ, linear resource relaxation with single Pinsker z≤kv+t. Best sampled objective margins at q35 were +.764,+.168,+.378,+.561 and q34 +1.038,+.273,+.443,+.617, respectively. These are diagnostics only (not interval upper bounds); they motivate simultaneous resource use rather than replacing current exact q35 runs with a higher rank alone. This is a written mathematical lemma, not end-to-end Lean.

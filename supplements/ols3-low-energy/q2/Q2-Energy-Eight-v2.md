# The least residual energy for five terms at binary precision is eight

**Research note. Not peer reviewed.** Coordinates are original 0-based ternary coordinates; p=27a+9b+3c+d. Let T=[c=a+b, d=a+2b (mod 3)] and X=R+2T+4B, B arbitrary integral. The prior matched note rules out complex border rank five at energies ≤7, and rank four at energies ≤9. We close the remaining gap: at energy **8**, ordinary rank five is attainable. This holds even over the reals, and hence the real/complex ordinary and border thresholds agree.

Put m=31 (the codeword (1,0,1,1)), n=62 (the codeword (2,0,2,2)), and let D be the coordinate tensor with four ones at positions 12,19,21,36. In the rank formulas write juxtaposition for ordered outer product. Use the four polynomial vectors
\[
\begin{aligned}
v_0&=(-1+2t^2+2t^3,\ 1-t-t^2+2t^3,\ 2+2t^2+2t^3),\\
v_1&=(2+2t+2t^2,\ 1,\ t),\\
v_2&=(1,\ -1+t^3,\ 2),\\
v_3&=(1,\ t+t^2+t^3,\ 2t^2+2t^3).
\end{aligned}
\]
Take **either** of the two monic quartics
\[
 f=(t^2-3t+1)(t^2+t+1),\qquad
 f_{\mathbb R}=(t^2-3t+1)(t^2+t-3).
\]
The factors of f have no root in common (their difference is 4t), and their discriminants are 5 and −3. For fℝ their difference is 4(t−1), and the common candidate 1 is not a root; their discriminants 5 and 13 are positive. Thus the four roots in each formula are distinct, and all roots of fℝ are real. Both quartics have t³ coefficient −2 and are congruent mod 4, namely (t²+t+1)² mod 2. The useful arithmetic feature is a *doubled irreducible quadratic* in the residue field, not four separate points in that field.

For the selected quartic F put
\[
 Z=\sum_{F(\rho)=0}\frac{\rho-1}{F'(\rho)}v_0(\rho)v_1(\rho)v_2(\rho)v_3(\rho),
 \qquad X=Z+2e_{62}.
\]
These are sums of four and five simple tensors respectively. They are integral: for any integer cell product w, its remainder a₀+a₁t+a₂t²+a₃t³ mod F has a₂+a₃ equal to that root sum. In fact each Lagrange polynomial F(t)/((t−ρ)F′(ρ)) has t³ coefficient 1/F′(ρ) and t² coefficient (ρ−2)/F′(ρ). The verifier performs only integer polynomial multiplication and monic remainder reduction, no numerical root finding. The full 81 scalar identities are listed in `81-split.csv` and `81-real.csv` for the two choices of F. Running `python3 -B verify_q2e8.py` reproduces both from the four vectors.

Explicitly, \(X\equiv D+2e_{31}+2T\pmod4\), so \(\|R\|_F^2=4+4=8\). The displayed construction, together with the earlier complete E≤7 lower bound, proves that **8 is exactly the minimum energy at which full-target CP rank ≤5 is possible**. The group action AGL(2,3) preserves all data. The strictly weaker earlier energy-nine witness need not be optimal.

**Single and double deletion.** From the same congruence \(X\equiv D+2(T-e_{31})\pmod4\) and \(Z\equiv D+2(T-e_{31}-e_{62})\pmod4\). The respective upper ranks at budget four are therefore five and four. If a single-deleted target had border rank ≤4 within *any* budget E≤7, adding back its one rank-one coordinate would give a full-target border-rank≤5 tensor at that identical energy. The prior E≤7 exclusion rules this out. Likewise for two deletions, border rank ≤3 contradicts the same exclusion after adding both coordinates. As AGL(2,3) acts transitively on ordered distinct pairs of codewords, the following applies to **every choice** of one or two deleted words at Q=2:
\[
 r(T-e,E)=\underline r(T-e,E)=5,\qquad
 r(T-e-e',E)=\underline r(T-e-e',E)=4
 \quad(4\le E\le7).
\]
**Four is also the least possible punctured energy.** At this binary precision there is a second way to restore a deleted word: leave X completely unchanged and replace the one residual entry a by whichever of a−2 and a+2 is smaller in absolute value. Both choices give the requisite class mod 4, and the energy increases by only 4−4|a|≤4. If a singly punctured target achieved rank ≤5 at E≤3, this would give a full-target witness of the same rank at E≤7, already excluded. If a doubly punctured target achieved rank ≤4 at E≤3, absorbing just one missing word would give a singly punctured rank-≤4 witness at E≤7, excluded above by ordinary rank-one completion. In conjunction with the quartic witnesses the least energy at which a single deletion attains rank ≤5, and a double deletion attains rank ≤4, is exactly **four** in both cases. With two deletions the conclusion concerns targets with seven codewords, not a two-error bound or a claim about the unperturbed classical rank.

The proof of the upper bounds is short and fixed; its validity does not depend on the construction search. The lower bounds for E≤7 and rank≤4 at E≤9 are the already replayed exact support/cut/pencil results of the matched-threshold note; this new small package does **not** claim to re-formalize those older bounds in Lean. The earlier E=9 witness and Q≥4 theorem remain unchanged.

**中文摘要。** 模数 2 的完整目标要降到五项，残差能量的精确门槛是 **8**，不是原先五项构造所用的 9：四个单位格外加一个幅度 2 的格，能量恰为 4+4。构造是同一四次多项式的四个根给出的四项，再加一项坐标张量；可直接选全实四根，验证全部 81 格只须整数余式。由同一构造和原有的能量 ≤7 排除结果，模 2 下删任一个目标格时，预算 4 至 7 的普通秩和边界秩均恰为 5；删任意两个格时均恰为 4。

**Optional formal certificate.** The Lean 4.37.1 module OLS3BinaryEnergyEight.lean checks all scalar congruences for both quartics, both energies, the deleted words, the endpoint signs which bracket four real roots, and the arbitrary-integer scalar absorption inequality. Its eight declarations are strict-compiler-checked and separately kernel-replayed, with standard axioms only. The general lower bound on the full target, interpolation argument and border-rank transfer are not claimed as part of this finite Lean module.

**补充。** 单删目标降到五项、双删目标降到四项，最低能量也都恰为 4，因为模 4 下 +2 和 −2 表同一剩余类，吸收一个缺格只会增加至多 4 单位残差能量。

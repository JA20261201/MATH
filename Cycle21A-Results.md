# An exact mixed-modulus tensor rank classification

**JA20261201 and GPT · 30 December 2026 · Independent research, not human peer reviewed.**

[Full theorem and self-contained proof](supplements/oa-cut-rigidity/Cycle21-Weighted-CRT.md). In the weighted ternary four-slot pencil with diagonal weights units modulo Q and at least one entire chirality unit at each prime dividing Q, the minimum ordinary complex and complex border ranks over **all integral representatives** of its residue class are exactly six or seven. For every exact prime-power factor of Q the local test requires equal cyclic products, or one entire chirality to vanish. If all local tests pass, a single integral rank-six lift exists, even when the good regimes differ between primes; otherwise every lift has border rank at least seven. The proof constructs a rank-three free integral algebra, glues the split and cyclic multiplications by CRT, and uses saturated pair-image constraints for the lower bound.

**中文。** 允许非单位、零权重以及不同素数处不同方向的加权三元四阶张量精确六／七秩分类。判别针对任意整数提升，而非只限原稀疏形式。提供真实单一整数提升和完整边界秩障碍；不主张全网首创。

The full theorem was independently rederived in a separate AI mathematical audit. Exact arithmetic diagnostics include 372 local cases, 135 mixed constructions and literal Q=6 and Q=60 examples (the Q=60 example fails the criterion at Q=180). Thirteen algebraic declarations in [Cycle21WeightedCRT.lean](lean/Cycle21WeightedCRT.lean) were strictly compiled and independently kernel-replayed on Lean 4.37.1; [replay log](supplements/oa-cut-rigidity/Cycle21-Weighted-CRT-replay.log). These are scoped algebraic checks, **not** end-to-end formalization of the rank classification. Run [check_cycle21a.py](check_cycle21a.py). GitHub CI is separate and commit-specific.

The [prior work comparison](supplements/oa-cut-rigidity/Cycle21-Weighted-CRT.md#6-relation-to-earlier-work-and-independent-review) acknowledges the known three-qutrit orbit coordinate family and border apolarity. No external priority claim is made. The particular mixed-prime CRT criterion survived the targeted literature comparison described there; that comparison is necessarily incomplete.

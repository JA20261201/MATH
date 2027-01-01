# 图判据：先合并重复记录，再判断奇偶 · Graph multiplicities

对照 [Hexagon 2612.13376v1](https://hexagonmath.org/2612.13376v1) 的 graph 定理第 2 项。[原稿源包](https://hexagonmath.org/src/2612.13376v1) 内 main.tex 的 SHA256 已与首批证明清单核对。此处不变更平台版本。

[GraphTotals.lean](GraphTotals.lean) 保留 [GraphBits](https://github.com/JA20261201/MATH/blob/aa6a4f3580fa3a324c8080349536319aaabd2b9a/publications/2027-01-01/verification/lean-01/GraphBits.lean) 的六个审计目标，另加十个。此前每条边要先给出总重数。这里允许将**同一条边代表的同一成分**的重数拆成任意多条，记录端点的顺序也可以颠倒。

例如，分别写作 (u,v,1) 和 (v,u,1) 的两份拷贝，总重数为二，不再施加奇边相等条件。若逐条先判奇偶，就会多加一个条件。不同的独立表示不能仅凭端点相同而合并。

- `merge_total`、`merge_unique`、`merge_odd_iff`：合并保总重数，每对端点至多一条，奇边支撑与总重数判据一致。
- `pairEquation_sum_eq`、`pairEquations_iff`：先逐对相加，再取模二；等价于奇边上的比特相等。
- `raw_graph_bit_iff`、`raw_path_from_records`：实位数和次数同奇偶时，从原记录推出图和路径的可解性判据。

This proves the parity layer for repeated copies of one constituent per undirected edge. It does not combine independent constraints. Arithmetic construction, intrinsic identification, Brauer reciprocity, the passage to the bit model and descent to a represented model are not formalized.

## 复验 · Reproduction

在 Linux x86-64 使用 CPython 3.12.16 和 [Lean 4.37.1 官方发行包](https://github.com/leanprover/lean4/releases/tag/v4.37.1)。将发行包的 bin 目录放在 PATH 首位，需要 lean、leanchecker、leanexport、nanoda_bin。只依赖 Std。核对 [SHA256SUMS](SHA256SUMS) 后在本目录运行；验证程序不是运行不可信代码的沙箱。

```sh
python3 -I -B verify.py
```

正常应退出 0，并与 [expected.txt](expected.txt) 一致。单独运行负例 `python3 -I -B verify.py --negative-fixture` 应退出 1，拒绝 0 = 1。详见 [声明及版本清单](manifest.json) 和 [验证程序](verify.py)。

Linux x86-64; use the official Lean 4.37.1 tools above and Python 3.12.16. Run offline from this directory. The runner checks file pins, compiles with warnings as errors, audits the named declarations, replays them and verifies their exports with the Lean kernel and Nanoda. Only propext, Classical.choice and Quot.sound are allowed. The separate negative control must fail. AI-assisted; not human peer-reviewed. This does not certify the mathematical hypotheses outside the named formal proofs.

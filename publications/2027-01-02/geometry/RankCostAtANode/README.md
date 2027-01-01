# 节点曲线上实现分支长度需要多高的秩？

[英文论文 · PDF](RankCostAtANode.pdf) · [TeX](RankCostAtANode.tex) · [上一篇的存在性判据](https://github.com/JA20261201/MATH/blob/eaf9bdba4a1d6c6d6312fd9cc4e23d7d1f50e15a/publications/2027-01-01/geometry/PrescribedBranchQuotients.pdf)

曲线和节点都不变，改变的是参数空间。取同一个固定源或固定目标，要求每个商都是节点处 d 维向量空间的常值族。对每份可实现的有限清单，先求所需的最小秩，再对同一缺口 t 的清单取最坏值。这里 t 是两个分支矩阵的秩之和相对 d 的最大非负缺口，见论文第一节。

当参数空间维数 m 为正时，仿射柱面上的最坏值是 **m+d−1+t**；若参数空间光滑、整且存在零维周类非挠的闭点，最坏值是 **m+d+t**。所以在后一种底空间上再乘一条仿射直线，维数增加，最坏成本却不变。这里没有给任意底空间或每份清单断言同一精确值。商只有一维时，单份清单的最小秩也能确定。

**The rank cost of branch lengths at a node.** We translate the fixed-end problem into a pair of rank profiles with a joint spanning condition. Synchronized equations give the upper bounds. A one-point rank drop detects a Chow obstruction. This is a research draft checked by AI, not human peer-reviewed.

## 哪些步骤交给了 Lean？

- [NodeWidth.lean](NodeWidth.lean) · Theorem 1.2：给定矩阵模型和可由有限方程表示的零集，证明标量情形的最小秩公式、可达性及任意更大秩。14 项指定声明。
- [ShiftWindow.lean](ShiftWindow.lean) · Proposition 3.2：给定同一首个非零位置和尾部零行，证明逐行错开后所有线性关系恰好支撑于零行。代码中的 m 是每行方程数，即文中 b+1。9 项指定声明。
- [GapFill.lean](GapFill.lean) · Proposition 3.2：已知前后两块张成指定坐标子空间，用周期排列的公共列补齐变动的连续缺口，包括零缺口。10 项指定声明。

三者是分开核对的步骤。几何到矩阵的转换、同步方程的局部化构造、由行独立过渡到列空间、退化轨迹公式及零维周群论证不在这次形式化内。

## 有限复算 · Binary residue replay

```sh
python3 -I -B replay.py
```

[Python 程序](replay.py) 不依赖第三方包。[预期输出](replay-expected.txt)：25 组尺寸（含 d=0 对照），共 43,194 个二元矩阵，对其中 32,735 个满秩矩阵分别从核投影和扩张窗口核对两种长度公式。另测 228 个非零多项式的移位矩阵。单独运行 `python3 -I -B replay.py --negative-fixture` 应退出 1，拒绝把固定目标的值错用到固定源。仅为有限域上的有限验证。

Lean verifies the scalar matrix optimum, triangular independence after shifts and periodic gap filling separately. It does not derive the geometric input, localization, the row-to-column bridge or the cycle obstruction. The Python replay enumerates a finite binary model, not arbitrary complex families.

## 复验 · Reproduction

在 Linux x86-64 使用 CPython 3.12.16 和 [Lean 4.37.1 官方发行包](https://github.com/leanprover/lean4/releases/tag/v4.37.1)。将发行包的 bin 目录放在 PATH 首位，需要 lean、leanchecker、leanexport、nanoda_bin。只依赖 Std。核对 [SHA256SUMS](SHA256SUMS) 后在本目录运行；验证程序不是运行不可信代码的沙箱。

```sh
python3 -I -B verify.py
```

正常应退出 0，并与 [expected.txt](expected.txt) 一致。单独运行负例 `python3 -I -B verify.py --negative-fixture` 应退出 1，拒绝 0 = 1。详见 [声明及版本清单](manifest.json) 和 [验证程序](verify.py)。

Linux x86-64; use the official Lean 4.37.1 tools above and Python 3.12.16. Run offline from this directory. The runner checks file pins, compiles with warnings as errors, audits the named declarations, replays them and verifies their exports with the Lean kernel and Nanoda. Only propext, Classical.choice and Quot.sound are allowed. The separate negative control must fail. AI-assisted; not human peer-reviewed. This does not certify the mathematical hypotheses outside the named formal proofs.

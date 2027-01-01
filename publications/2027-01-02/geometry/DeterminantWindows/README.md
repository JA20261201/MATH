# 仿射曲线上的指定分块秩：行列式判据与五阶障碍

[英文论文 · PDF](DeterminantWindows.pdf) · [TeX](DeterminantWindows.tex) · [前篇：秩成本](https://github.com/JA20261201/MATH/blob/fb98f7f685e5447a3f9daa329db235f3228b86b6/publications/2027-01-02/geometry/RankCostAtANode/RankCostAtANode.pdf) · [前篇：共用商线丛](https://github.com/JA20261201/MATH/blob/f1091ed65fc1d7d383dcc7c46d60854623f0d972/publications/2027-01-02/geometry/CommonQuotientNerves/CommonQuotientNerves.pdf)

在同一条整仿射复曲线上，几组矩阵要共同生成同一个向量丛，每一块还必须在指定位置降到指定秩。定理 1.1 给出充要条件，覆盖奇异曲线。

- 固定目标向量丛时，消失阶未必够用。局部嵌入维数不超过 2 时，理想幂就是行列式条件；从 3 开始，每个嵌入维数都有反例。反例只有一个奇点，换用零点集相同的其他截面也无法解决。这里的 3 是局部嵌入维数，不是曲线的维数。
- 允许为整组条件选择一个共同的目标丛时，取统一张量幂可以消除局部行列式障碍，但仍需满足整体除子类条件。指定目标与允许选择目标的最小秩成本可相差 2。

**Prescribed block ranks on affine curves.** The square-block test is local in finite jets once a determinant section is fixed. A rank-two counterexample on a pinched elliptic curve shows that ideal powers alone do not suffice in general. The common variable bundle problem instead reduces to exact Cartier supports in the rational Picard group. Research manuscript independently checked by AI, not human peer-reviewed.

## 证明对应关系 · Lean

1. [Bidiagonal.lean](Bidiagonal.lean) · 命题 2.1：从一般 Laplace 递归定义开始，证明双对角构造的行列式公式。给出二生成理想幂的表示后，构造实际的有限方阵。9 项声明。
2. [JetObstruction.lean](JetObstruction.lean) · 引理 3.1：给定归一化后迹与行列式的系数关系，推出某行的线性部分独立；从明确写出的二至五阶系数式，排除非零切向量。8 项声明。没有形式化隐函数、半群曲线或椭圆曲线上的全局唯一性。
3. [WidthFrontier.lean](WidthFrontier.lean) · 推论 4.1：给定几何判据，证明四角最优性、额外成本恰为 2 的条件和比较界。23 项声明。固定同一方块测试、只切换饱和条件时的差至多为 1；真正更换行列式可能改变方块测试，不能沿用该界。

These 40 named declarations cover the determinant expansion, two jet arguments and the discrete optimization conditional on the criterion. The classification of presentations, local-to-global patching and Picard argument remain written proofs.

## 有限模型 · Finite checks

```sh
python3 -I -B check_widths.py
```

[复算代码](check_widths.py) · [预期结果](widths-expected.txt)：在有限循环群中检查 65,688 次类归属，比较 57,211 组一至二标签数据的最优解，另在五个有限环中直接展开 144,500 个行列式。负例 `python3 -I -B check_widths.py --negative-fixture` 应退出 1。有限类群并不代替一般 Picard 群。These finite models do not assert geometric existence.

## 复验 · Reproduction

在 Linux x86-64 使用 CPython 3.12.16 和 [Lean 4.37.1 官方发行包](https://github.com/leanprover/lean4/releases/tag/v4.37.1)。将发行包的 bin 目录放在 PATH 首位，需要 lean、leanchecker、leanexport、nanoda_bin。只依赖 Std。核对 [SHA256SUMS](SHA256SUMS) 后在本目录运行；验证程序不是运行不可信代码的沙箱。

```sh
python3 -I -B verify.py
```

正常应退出 0，并与 [expected.txt](expected.txt) 一致。单独运行负例 `python3 -I -B verify.py --negative-fixture` 应退出 1，拒绝 0 = 1。详见 [声明及版本清单](manifest.json) 和 [验证程序](verify.py)。

Linux x86-64; use the official Lean 4.37.1 tools above and Python 3.12.16. Run offline from this directory. The runner checks file pins, compiles with warnings as errors, audits the named declarations, replays them and verifies their exports with the Lean kernel and Nanoda. Only propext, Classical.choice and Quot.sound are allowed. The separate negative control must fail. AI-assisted; not human peer-reviewed. This does not certify the mathematical hypotheses outside the named formal proofs.

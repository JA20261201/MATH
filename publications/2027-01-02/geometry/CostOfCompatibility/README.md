# 实现一种相容模式要删去多少个闭点？

[英文手稿 · PDF](CostOfCompatibility.pdf) · [TeX](CostOfCompatibility.tex) · [前篇：有理节点曲线](https://github.com/JA20261201/MATH/blob/7a277ce519e30d7b341551b7cc40c83df3d76bec/publications/2027-01-02/geometry/RationalNodesAndUnitRank/RationalNodesAndUnitRank.pdf)

前篇问的是：n 个标签，只有全部放在一起才不相容，这要付出多大代价？答案是二次量级。本篇允许任意组合出现冲突，结论不同：**绝大多数标号相容模式的代价至少按指数增长。**

代价 μ 指在有理数域的仿射直线上删去的有限闭点数，每个不可约多项式算一个。标签对应两枚互不共用的分裂节点，要求每个单标签成立。这里的“绝大多数”指在 n 个固定顶点上的所有标号单纯复形中均匀计数，占比随 n 增大趋于 1，不是对随机曲线抽样。

- **定理 1.1** 给出线性表示成本 C。每个标签只需一个局部子空间和至多四个严格线性不等式，且 C−4n ≤ μ ≤ C+2n。
- **定理 1.2** 给出普适常数 c>0，使绝大多数模式需要至少 c·2^(n/2)/n^(3/4) 个闭点。关键是在计数前先消掉等式，只对至多 4n 个不等式构成的矩阵判断符号。没有给出达到该下界的显式复形序列。

**The cost of compatibility.** Minimum puncture cost agrees up to additive linear error with a constrained linear representation cost. Most labeled complexes have exponential cost. The proof uses a positive-kernel test on a projected Gram matrix, not enumeration of all minors of the original equations. AI-checked manuscript; no human peer review.

## 可复验范围

- [ConeCost.lean](ConeCost.lean) · 15 项声明：两方向正系数的有限仿射选择、提升后投影的正确性和维数计费的数值推导。秩模型、坐标读出与线性截面是输入，不包括几何删除构造。
- [PositiveKernel.lean](PositiveKernel.lean) · 10 项声明：由非负非零核向量出发选择最小支撑，并证明限制在该支撑上的核恰为一条直线。没有假设预先给出最小支撑。
- [check_signs.py](check_signs.py) · [预期输出](signs-expected.txt)：精确复算 17,853 个有理数案例，包括 104,736 个 Gram 矩阵元素的极限计算。用独立消元交叉检验伴随矩阵判据。

```sh
python3 -I -B check_signs.py
```

单独运行 `python3 -I -B check_signs.py --negative-fixture` 应退出 1，拒绝把相反的两个严格不等式判作可行。

The formal part covers affine selection, lifting, numerical dimension implications and minimal kernel support. The finite replay does not prove the general geometric comparison, projection formula, polynomial sign bound or asymptotic count.

## 复验 · Reproduction

在 Linux x86-64 使用 CPython 3.12.16 和 [Lean 4.37.1 官方发行包](https://github.com/leanprover/lean4/releases/tag/v4.37.1)。将发行包的 bin 目录放在 PATH 首位，需要 lean、leanchecker、leanexport、nanoda_bin。只依赖 Std。核对 [SHA256SUMS](SHA256SUMS) 后在本目录运行；验证程序不是运行不可信代码的沙箱。

```sh
python3 -I -B verify.py
```

正常应退出 0，并与 [expected.txt](expected.txt) 一致。单独运行负例 `python3 -I -B verify.py --negative-fixture` 应退出 1，拒绝 0 = 1。详见 [声明及版本清单](manifest.json) 和 [验证程序](verify.py)。

Linux x86-64; use the official Lean 4.37.1 tools above and Python 3.12.16. Run offline from this directory. The runner checks file pins, compiles with warnings as errors, audits the named declarations, replays them and verifies their exports with the Lean kernel and Nanoda. Only propext, Classical.choice and Quot.sound are allowed. The separate negative control must fail. AI-assisted; not human peer-reviewed. This does not certify the mathematical hypotheses outside the named formal proofs.

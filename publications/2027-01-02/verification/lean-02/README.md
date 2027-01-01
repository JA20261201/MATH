# Lean 02 · 从假设到证明 / Removing hypotheses

[上一版](https://github.com/JA20261201/MATH/tree/aa6a4f3580fa3a324c8080349536319aaabd2b9a/publications/2027-01-01/verification/lean-01)把证明中若干步骤列为外部输入。这一版针对其中三项，给出可以独立编译的加强版。**素数部分已不依赖区间供给假设；另外两项仍有明确的几何或分析前提。** 不代表两篇论文全文形式化。

三个模块共复核 59 项声明，其中 33 项沿用上一版的目标名，26 项新增。声明包含引理、辅助定义和主结论，不按独立定理计数。证明由 AI 辅助构建，未经人类同行评议。

## 1. 不再假设同一区间有足够多素数

[有限覆盖分离 §4.1](https://hexagonmath.org/2701.00270v1) · [PrimeSupply.lean](PrimeSupply.lean) · `PrimeSupply.unconditional_unbounded_prime_ratio`

对任意起始指数 H 和上界 m，都存在 h ≥ H，使区间 [2ʰ, 2ʰ⁺¹) 内的素数超过 m 个。证明只用有限计数：假定晚期区间都有统一上界，把正整数分为有大素因子的数和其余的数。前者按区间数倍数，后者写成一个平方乘以若干互异小因子的积。两张表都不够长，合起来无法覆盖选定的整个整数区间。

据此对任意自然数 k 构造一张互异奇素数列表，使总和至少为最大项的 k 倍。这里证明的是数论与组合结论，尚未形式化如何将数值识别为表示维数和覆盖的两种最小秩。

## 2. 不再把等变提升作为输入

[有限覆盖分离 §4](https://hexagonmath.org/2701.00270v1) · [FiniteAveraging.lean](FiniteAveraging.lean) · `Vanishing.Evaluation.separator_iff_finite_average`

先在商集合中为每一类任取代表，再对有限群的共轭代表求平均。程序证明平均确实落回原类，并且等变；由此得到点值分离与商上等变单射的等价性。这里构造的是**集合截面**，没有断言任取代表后平均产生线性分裂。仍需非空点集、几何相交条件、群和作用的运算律，以及能除以群阶的标量条件。

## 3. 从不同素数推出周期不可公度

[有限欧拉极点 §5](https://hexagonmath.org/2701.00273v1) · [PrimePeriods.lean](PrimePeriods.lean) · `PrimePeriods.eventual_prime_recovery`

由素数的因子定义及最大公因数性质证明欧几里得引理，排除不同素数的非平凡幂相等，再通过对数运算律推出周期独立，恢复目标方向的极点阶数。对数的单射和乘方律、绝对值规律、周期等式交叉相乘、非目标序列的有限性以及极点阶数可加仍是输入。没有构造完整的复解析 Euler 积。

## Reproduction · 复验

Use Python 3.10+ and the [official Lean 4.37.1 Linux x86-64 release](https://github.com/leanprover/lean4/releases/tag/v4.37.1). Put its actual `bin` directory first on PATH. The runner needs `lean`, `leanchecker`, `leanexport`, and `nanoda_bin` from that directory. Tested on CPython 3.12.16. The modules use only Std. The runner needs no network connection. Use the files together; this is not a sandbox for arbitrary sources.

```sh
python3 -I -B verify.py
```

Compare to [expected.txt](expected.txt). For the **separate negative control**, `python3 -I -B verify.py --negative-fixture` must return 1 because Lean rejects the proposed proof of 0 = 1. A successful ordinary run returns 0. [manifest.json](manifest.json) names the exact targets, hashes the Lean files and identifies the original TeX members of the Hexagon source archives. [SHA256SUMS](SHA256SUMS) covers this package.

Each module is compiled in a fresh directory with warnings as errors. The runner audits printed axiom lists, replays compiled declarations, exports the named targets with dependencies and checks the exports in the Lean kernel and Nanoda. The only permitted axioms are `propext`, `Classical.choice` and `Quot.sound`. Such checks do not prove external hypotheses.

The first file removes the prime-supply assumption entirely via elementary counting. The second constructs an equivariant set section, not a linear splitting, with the geometric intersection input retained. The third deduces independence from distinct primality and stated logarithmic and cross-multiplication laws, not from a hypothesis of independent periods. No claim is made about end-to-end verification of an article or any change in journal status.

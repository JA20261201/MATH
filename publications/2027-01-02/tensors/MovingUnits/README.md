# 未满宽时移动单位：普通子秩的线性缺口

[英文手稿 · 4 页](MovingUnits.pdf) · [TeX](MovingUnits.tex) · [前稿](https://hexagonmath.org/2612.13386v1) · [前稿有序词结论的 Lean 证明](https://github.com/JA20261201/MATH/tree/9c10d2d95e7b536389952344d3e77ac7c2661ea5/publications/2027-01-02/verification/lean-09)

旧结果排除了一个宽度。新稿证明，**固定 a、b 时，普通子秩与宽度 m(b+1) 的差至少随分量数 m 线性增长**。设 k=(b+1)a，考察 m 个分裂局部代数直积的有序 k 输入乘法。每个根基 J 满足 J 的 ab+1 次幂为零，J/J² 维数至多 b。任意域上，令 d=m(b+1)−普通子秩，则

$$
 (a+1)d \ge m,\qquad (b+a+2)d \ge bm.
$$

对截断自由词代数，若 b>(m−1)(a+2)，普通子秩就恰为 mb。b≥3 时，直和份数趋向无穷的每份普通子秩极限严格小于几何边界子秩。这里是直和，不是张量幂。其他参数下，是否存在严格超过 mb 的情形仍未解决。

关键在于同一个输入位置只需选一次要舍去的分量。其余分量的一阶根基坐标就能同时指定。把单位移动到最近的非命中位置时，字母顺序不变，但能贡献的坐标必须落入一个小空间。再把相邻位置的损失合并计数。

**English scope.** For ordered multiplication of products of split local algebras the ordinary width deficit is at least max{m/(a+1), bm/(b+a+2)}. This implies an additive regime and a direct-sum rate strictly below the geometric border value for truncated free words with b ≥ 3. The general bound does not assert exact ordinary additivity for all parameters.

## 验证覆盖

- [BlockProjection.lean](BlockProjection.lean)：给定至多 d 个补向量的张成证书，证明删掉至多 d 个分块后其余坐标可以同时任意指定。这里的 d 是局部余维上限。
- [ProjectedAxes.lean](ProjectedAxes.lean)：在给定隔离条件、核空间缩放封闭以及标量映射的轴表示后，证明投影轴支撑限制、独立标签计数和第一组缺口不等式的算术步骤。
- [WindowBound.lean](WindowBound.lean)：由局部不等式与各项预算，证明窗口重叠计数及第二个缺口不等式。
- [check_shift.py](check_shift.py) · [预期输出](shift-expected.txt)：使用标准库做有限域精确验算，含 32,768 个小型近邻移位、400 个多分量样本、120 组线性系统和 3,044 次实际提升与移位检查。

以上共 19 项指定 Lean 声明。没有把一般代数的根基过滤、维数到补向量的转换、所有收缩及几何前稿结论端到端形式化。有限测试不是一般定理的证明。AI 生成，经过独立 AI 核查，未经人类同行评审。

Run the finite checks separately:

```sh
python3 -I -B check_shift.py
```

负例 `python3 -I -B check_shift.py --negative-fixture` 应退出 1，并出现 `negative fixture rejected: crossing a pure radical reorders xy to yx`。这检验了不能跨过另一个根基位置而假定次序不变。The Lean and Python checks are complementary and partial; the argument for general algebras is written out in the paper.

## 复验 · Reproduction

在 Linux x86-64 使用 CPython 3.12.16 和 [Lean 4.37.1 官方发行包](https://github.com/leanprover/lean4/releases/tag/v4.37.1)。将发行包的 bin 目录放在 PATH 首位，需要 lean、leanchecker、leanexport、nanoda_bin。只依赖 Std。核对 [SHA256SUMS](SHA256SUMS) 后在本目录运行；验证程序不是运行不可信代码的沙箱。

```sh
python3 -I -B verify.py
```

正常应退出 0，并与 [expected.txt](expected.txt) 一致。单独运行负例 `python3 -I -B verify.py --negative-fixture` 应退出 1，拒绝 0 = 1。详见 [声明及版本清单](manifest.json) 和 [验证程序](verify.py)。

Linux x86-64; use the official Lean 4.37.1 tools above and Python 3.12.16. Run offline from this directory. The runner checks file pins, compiles with warnings as errors, audits the named declarations, replays them and verifies their exports with the Lean kernel and Nanoda. Only propext, Classical.choice and Quot.sound are allowed. The separate negative control must fail. AI-assisted; not human peer-reviewed. This does not certify the mathematical hypotheses outside the named formal proofs.

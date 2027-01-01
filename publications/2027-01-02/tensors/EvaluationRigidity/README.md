# 插值为什么能突破逐标签的容量分配？

[英文手稿 · 6 页](EvaluationRigidity.pdf) · [TeX](EvaluationRigidity.tex) · [前稿：不可替代分量](https://github.com/JA20261201/MATH/tree/e3c7b64090bf098a7af4f7963b6f09ac086753a8/publications/2027-01-02/tensors/IndispensableProducts)

**把每个标签单独分配给若干分量，再限制每个分量最多接收 b 个标签，是一种构造方法，但不是必要条件。** 在这篇手稿的模型中，逐标签分配所需的总名额，甚至可以比实际名额大任意倍。实现对角限制的关键是让各分量提供可共用的插值信息。

最小例子之一：a=b=1，两个标签，三个样本。每个标签分别表示至少需要两个样本，硬分配需要四个名额，实际只有三个。把两个输入分别看作一次多项式，取同一组样本点相乘，再从三个值恢复二次多项式，就能同时读回两个目标值。

## 结论及范围

假定 a、b 是正整数，n≥2。在一个域中选择 n 个目标点和 m 个样本点，所有点互异。k=(b+1)a 个输入，前 a 个位置指定拉格朗日求值标量行，后 r=ab 个位置只有根基输入。每个分量的根基满足 J 的 r+1 次幂为零，J/J² 维数至多 b。以下只针对这组指定的标量行。

- 令 K=a(n−1)+1。每个标签的目标标量张量至少需要 K 个样本来表示，任意 K 个样本都够。若逐个分配，总需求是 nK。
- **当 b=1 时，实际最少只需 2K−1 个样本。** 下界允许各个根基输入映射不同。等号时，手稿给出所有最高次分量张量的对角缩放公式，而不是断言代数映射唯一。
- 一般 b 下，必有 m≥K 且 m(m−K+r)≥anK。把标签分组插值，m≥K+r(⌈n/b⌉−1) 即可实现。固定 a、b，让 n 增大并保证域中有足够节点，最小样本数除以 K 的下极限至少为黄金比例，上极限至多为 2。未证明一般极限存在。

这不是普通子秩超过 mb 的例子，不推翻前稿带有支撑假设的判据。拉格朗日插值、约化多项式基等是经典工具，手稿没有宣称首次发现这些方法或已确认优先权。

**English scope.** In the prescribed evaluation model, per-label support packing can overestimate required capacity by an unbounded factor. The paper gives an exact polynomial tensor criterion, a general bound using reduced bases, and a classification of top tensors at the minimum sample count for b=1. The asymptotic bounds concern fixed a,b and sufficiently large fields. This is not a general direct-sum counterexample.

## 形式化与复算

- [Vanishing.lean](Vanishing.lean)：10 项声明。实际把节点切成分块、形成消失乘积，并排除在少量节点上用加权求值恢复目标值的可能。
- [Multiplicity.lean](Multiplicity.lean)：6 项声明。检验二阶子式的根重数预算和单字母情形中取等时的次数刚性。多项式的次数界、重数与因子分解前提仍来自书面证明。
- [Weight.lean](Weight.lean)：9 项声明。从实际列表的分配负载推出平方和界，验证消去中间秩变量的算术步骤。这里消元中使用的余量是 m−K，不是正文中表示多项式次数上界的 d。
- [check_interpolation.py](check_interpolation.py) · [预期输出](interpolation-expected.txt)：8 个单字母构造（含 n=1 边界自检）、5 个分组构造、3,295 次支撑秩检验。对小规模穷举、较大规模固定种子抽样。全部构造均以实际截断词乘法检验基输入。
- [check_rigidity.py](check_rigidity.py) · [预期输出](rigidity-expected.txt)：6 组有限域缩放构造，核对 825 个矩恒等式、825 个分子系数恒等式和 4,686 个多项式子式。在指定的五元域例子中，三个样本对应的 625 组矩方程解中恰有 4 组满足逐分量秩至多一，与缩放公式一致。

这 25 项 Lean 声明未覆盖完整插值理论、多项式模、一般张量构造及刚性证明。AI 生成并经独立 AI 复核，未经人类同行评审。

```sh
python3 -I -B check_interpolation.py
python3 -I -B check_rigidity.py
```

两个脚本分别加 `--negative-fixture` 应退出 1。前者破坏读出权重，输出 `FAIL: interpolated diagonal failed at (0, 0), output 0`；后者改变矩阵系数，输出 `FAIL: matrix enumeration produced non-solution`。The 25 Lean declarations and the finite replays verify selected steps, not the full result.

## 复验 · Reproduction

在 Linux x86-64 使用 CPython 3.12.16 和 [Lean 4.37.1 官方发行包](https://github.com/leanprover/lean4/releases/tag/v4.37.1)。将发行包的 bin 目录放在 PATH 首位，需要 lean、leanchecker、leanexport、nanoda_bin。只依赖 Std。核对 [SHA256SUMS](SHA256SUMS) 后在本目录运行；验证程序不是运行不可信代码的沙箱。

```sh
python3 -I -B verify.py
```

正常应退出 0，并与 [expected.txt](expected.txt) 一致。单独运行负例 `python3 -I -B verify.py --negative-fixture` 应退出 1，拒绝 0 = 1。详见 [声明及版本清单](manifest.json) 和 [验证程序](verify.py)。

Linux x86-64; use the official Lean 4.37.1 tools above and Python 3.12.16. Run offline from this directory. The runner checks file pins, compiles with warnings as errors, audits the named declarations, replays them and verifies their exports with the Lean kernel and Nanoda. Only propext, Classical.choice and Quot.sound are allowed. The separate negative control must fail. AI-assisted; not human peer-reviewed. This does not certify the mathematical hypotheses outside the named formal proofs.

# 自然变换能延伸多远？
## Delayed lifting of natural operations

[六页手稿 / Paper](LiftingDuality.pdf) · [TeX](LiftingDuality.tex) · [校验值](SHA256SUMS)

[前一篇](https://github.com/JA20261201/MATH/tree/6a268489c86c37a01f571f8cc2f9f92745c7c433/publications/2027-01-02/groups/NaturalOperations)计算了指定检验范围内的自然变换。现在扩大检验范围：**一个变换再通过多少层检验，就能确定它能延伸到所有有限维模？** 这里问原变换是否存在全局延伸，不要求每个中间选择都能继续。

- 在特征 2 的平方零变量代数中，把两个非线性项之和的二次部分拆成 r 对变量，余下 c 个变量。二次部分单独造成的障碍只持续一层。更久的障碍由剩余部分控制。
- 若剩余部分非零，最低次数为 s，则固定 c、s 后，统一充分且最坏情形必要的额外检验层数为 max(s−1, c−3)。若剩余部分为零，有二次项时只需一层，完全为零时无需再检验。
- 例如 c=7、s=3：一个单项式的最长延迟是 2，而两个适当的单项式之和能把最长延迟推到 4。手稿给出逐层范围，并刻画乘法秩最小和次小的情形。

The obstruction spaces have a perfect reflected pairing. The finite intervals identify with pieces of Iarrobino’s symmetric decomposition. The paper distinguishes this known duality, quadratic splitting and the pure quadratic computation from the sharp lifting problem. The tower calculation is proved algebraically here; its interpretation as natural operations uses the preceding paper. AI-generated research, independently AI-checked, not human peer-reviewed. No claim of priority or complete formalization. 未经人类同行评议，不主张已确认首创。

### 复验 / Reproduction

Run in this directory on Linux with CPython 3.12 (tested: 3.12.16), standard library only. Put the official [Lean 4.37.1](https://github.com/leanprover/lean4/releases/tag/v4.37.1) Linux bin directory on PATH, including lean, leanchecker, leanexport and nanoda_bin. No Mathlib or downloads during replay. Use the reviewed files together; the runner is not a sandbox.

```sh
sha256sum -c SHA256SUMS
python3 -I -B verify.py > lean-run.txt && diff -u expected.txt lean-run.txt
python3 -I -B check.py > matrix-run.txt && diff -u lifting-expected.txt matrix-run.txt
python3 -I -B -O check.py > opt-run.txt && diff -u lifting-expected.txt opt-run.txt
```

[Lean runner](verify.py) · [Release](lean-toolchain) · [Manifest](manifest.json) · [Lean output](expected.txt) · [Finite checks](check.py) · [Finite output](lifting-expected.txt)

The manifest records the exact TeX digest and source labels. The runner checks Lean file hashes, strict compilation, axiom lists, module replay, export targets, kernel replay and Nanoda. Use SHA256SUMS for the paper and remaining files. The 81 declared targets include definitions, not 81 independent theorems.

- [Duality.lean](Duality.lean) · Proposition 2.1. The quotient pairing, its radicals, adjoint restrictions and unique representation of linear functionals, given an ambient perfect pairing, subspace retractions, self-dual filtration and self-adjoint square-zero map raising filtration by two. 未构造具体顶次配对或一般子空间的线性收缩。
- [Splitting.lean](Splitting.lean) · Proposition 3.1 and the corank bound. Given a split block with the specified filtration, residual support and differential, proves the filtered shear, cancellation and the uniform max(1,c−1) lifting bound. 不包括二次变量的初始分拆。
- [Delay.lean](Delay.lean) · Theorem 4.1. The numerical implications of the interval hypotheses, including the pointwise bounds, a common upper-bound witness and intermediate values on lists. The algebraic construction realizing the intervals and the low-rank classification are written proofs only. 未把完整区间分解、秩分类或自然变换本身形式化。

[check.py](check.py) computes binary multiplication matrices and quotient ranks. It checks all 2,048 inputs of order at least two (including zero) in four variables, 55 residual examples, 39 split cases and 32 nonlinear changes, at most eight variables in total per case. It verifies the sharp delay examples for all 21 parameter pairs 3 ≤ s ≤ c ≤ 8 and 349 pointwise delay checks. The 46 rank lower-bound tests and 10 second-rank examples do not classify all orbits.

负对照 / Negative controls: run each separately. Each must exit **1** with the indicated error, not merely fail.

```sh
python3 -I -B verify.py --negative-fixture
# EXPECTED REJECTION: Lean rejected the false theorem
python3 -I -B check.py --negative-fixture
# negative fixture: c=7 s=3 delay=4 exceeds false bound 3
```

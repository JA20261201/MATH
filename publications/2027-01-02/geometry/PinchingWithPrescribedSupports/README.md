# 把每组例外点合成一个点，保留原来的整数关系

[论文 PDF](PinchingWithPrescribedSupports.pdf) · [TeX](PinchingWithPrescribedSupports.tex) · [前篇：共用商线丛](https://github.com/JA20261201/MATH/blob/f1091ed65fc1d7d383dcc7c46d60854623f0d972/publications/2027-01-02/geometry/CommonQuotientNerves/CommonQuotientNerves.pdf)

在光滑曲线上，如果每个标签两侧都各只有一个例外点，两两相容就足以推出全体相容。本稿证明，换成半正规仿射曲线后，即使每侧仍是单点且各点互异，也能出现**任意包含空集的有限向下封闭相容模式**。这里允许单点拥有多个分支，曲线可随模式改变。

为什么不能直接把点合起来？截面在不同点的值未必能粘合。定理 1.1 通过额外删去有限个点制造可校准的单位，又避免引入新的除子关系。一次构造适用于全部整组支撑的有效除子，保留逐分支消失阶和原有整数关系，包括挠元。可以同时保护预先指定的可数子群，不是说整个 Picard 群都能保留。

**Pinching with prescribed supports.** The interpolation uses a generic parameter over a countable field of definition. One finite set of auxiliary punctures works for all grouped divisors on the marked points. This yields singleton compatibility patterns on seminormal curves with potentially many branches per point. AI-checked draft, not human peer-reviewed.

## Lean 覆盖 · Scope

- [OrbitSums.lean](OrbitSums.lean) · 引理 2.1：从固定点置换的均匀计数、总和为零、加权关系和非零倍数排除条件，推出稳定子求和式、系数全等、关系值为零。11 项声明。
- [Descent.lean](Descent.lean) · 定理 1.1：给定逐批关系条件，在一般阿贝尔群中证明新点生成群与受保护子群交零，取商不丢掉整数关系和挠阶。另证明当关系生成元已被消去且比较映射相容时，提升前后同类等价。14 项声明。

These are the finite averaging and integral group-theoretic implications. The Riemann–Roch interpolation, double transitivity of the geometric cover, line-bundle construction and pinching are not formalized.

## 有限复算 · Finite replay

```sh
python3 -I -B orbits.py
```

[程序](orbits.py) · [预期输出](orbits-expected.txt)。检查 11 个双传递群的 367 项基向量恒等式和 28,429 项有限循环目标群计算；另有 562 个满足假设的有限删除模型，包含挠元对照。使用 `python3 -I -B orbits.py --negative-fixture` 应退出 1，拒绝把仅传递的三阶循环群当作满足对应均匀计数的例子。These are finite tests, not geometric existence proofs.

## 复验 · Reproduction

在 Linux x86-64 使用 CPython 3.12.16 和 [Lean 4.37.1 官方发行包](https://github.com/leanprover/lean4/releases/tag/v4.37.1)。将发行包的 bin 目录放在 PATH 首位，需要 lean、leanchecker、leanexport、nanoda_bin。只依赖 Std。核对 [SHA256SUMS](SHA256SUMS) 后在本目录运行；验证程序不是运行不可信代码的沙箱。

```sh
python3 -I -B verify.py
```

正常应退出 0，并与 [expected.txt](expected.txt) 一致。单独运行负例 `python3 -I -B verify.py --negative-fixture` 应退出 1，拒绝 0 = 1。详见 [声明及版本清单](manifest.json) 和 [验证程序](verify.py)。

Linux x86-64; use the official Lean 4.37.1 tools above and Python 3.12.16. Run offline from this directory. The runner checks file pins, compiles with warnings as errors, audits the named declarations, replays them and verifies their exports with the Lean kernel and Nanoda. Only propext, Classical.choice and Quot.sound are allowed. The separate negative control must fail. AI-assisted; not human peer-reviewed. This does not certify the mathematical hypotheses outside the named formal proofs.

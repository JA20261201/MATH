# 从移位循环到多对数额外秩 · From shifted cycles to polylogarithmic excess for restriction pairs

[论文 PDF](ArithmeticBlocks.pdf) · [TeX](ArithmeticBlocks.tex) · [Lean 验证清单 / Manifest](manifest.json) · [SHA256SUMS](SHA256SUMS)

**主要推导和撰写由 AI 完成，经独立 AI 审读，未经人类同行评议。** AI-generated research manuscript, independently AI-checked, not human peer-reviewed. No priority claim.

## 结果与适用范围 · Scope

设 r ≥ 3 和 q ≥ 3 是同一素数 p 的幂。两个循环群的阶为 r、qr，系数域特征为 p，在第二因子上要求系数模自由。限制到第一因子，以不变上同调类为目标。要在正次限制余核中恰好实现 g 个永久正向配对，令 Δ 为最低自由秩减去 g。

- **定理 1.1：** 固定 q ≥ 3 时，对所有重数 g ≥ 1，Δ 至多为 √r 和 (r/g)(log r)²(log log r)³ 中较小者的常数倍。对每个固定正密度，取 g = ⌊αr⌋，整条序列都有多对数上界。阶比为 2 时不适用。
- **命题 3.1 与定理 1.1：** 当 g ≤ (r−1)^(2/3) 时，Δ 与 min(√r, r/g) 同阶。这里的下界不限构造方式。
- **定理 5.1：** 对几乎每个饱和门槛以下的固定正密度，若只允许使用本文的完整移位块作直和，最低额外秩为 (log r)^(2+o(1))。**没有证明一般系数模也需要这个数量级。**

A rounded potential controls both final powers on a shifted cycle and its parallel paths. Each resulting block admits a range of output sizes. A second positive decomposition reduces the denominator cost, while the adjustable intervals absorb rounding exactly. The logarithmic exponent lower bound is model-specific. The group cohomology inputs are linked at pinned commits in the paper.

## 部分形式化 · Selected Lean proofs

The [manifest](manifest.json) binds 128 named targets, including definitions, to the exact TeX hash and labels. These are separate certificates with explicit mathematical inputs, not one end-to-end theorem.

- [Potentials.lean](Potentials.lean), 41 targets, Theorem 2.1. Integer ceilings with an inverse witness, signed paths and wraps, telescoping, live columns, last-power and unit-input tests, and rank arithmetic. Assumes the parameter and inverse data.
- [Kernels.lean](Kernels.lean), 43 targets, Theorem 2.1. Row collisions, coefficient shifts and lifts for the two kernel reductions, reduction modulo t, representative and size tests. Takes the weight profiles as inputs; the interpretation as modules and the cohomological quotient are not formalized.
- [Packing.lean](Packing.lean), 27 targets, Theorem 4.1. The one-level ceiling and positivity budgets, bounds for rounded blocks and allocation to plain copies. Requires divisibility, binary rows, size and realization bounds.
- [Nested.lean](Nested.lean), 17 targets, Theorem 4.2. Two positive decompositions, cleared numerator identity, rounding and variable-capacity allocation. Requires residue and size bounds, and does not prove prime distribution, binary count estimates or module existence.

尚未完整形式化上同调对应、各项输入之间的衔接、数论存在性、渐近估计或几乎处处下界。The executable tests below are finite checks only.

## 数学验算 · Finite controls

- [paths.py](paths.py) → [expected](paths-expected.txt). 3,360 parameter tuples, including 1,008 with shift greater than one. Checks actual powers, lifted kernels and the signature using the companion restriction formula, not a new cohomology computation.
- [packing.py](packing.py) → [expected](packing-expected.txt). 384 one-level packings representing 9,584,516 blocks with repeated plain copies counted analytically, plus 288 intermediate single-block cases.
- [nested.py](nested.py) → [expected](nested-expected.txt). 399 two-level packings with 309,854 blocks. Requires the adjacent pinned packing.py. Both packing programs check parameter inequalities and exact integer outputs without building the large matrices.

## 复验 · Replay

Linux x86-64, CPython 3.12.16 standard library. Official [Lean version](lean-toolchain) 4.37.1 with lean, leanchecker, leanexport and nanoda_bin from the same bin directory on PATH. No Mathlib. Run in a trusted copy of this directory.

```sh
sha256sum -c SHA256SUMS
python3 -I -B verify.py
python3 -I -B paths.py
python3 -I -B packing.py
python3 -I -B nested.py
```

[verify.py](verify.py) → [expected.txt](expected.txt). Strict compilation, printed axiom dependencies limited to propext, Classical.choice and Quot.sound, kernel replay, export checks and Nanoda. Adding -O to the three mathematical Python checks must preserve their outputs. Hashes check integrity only.

负对照分别检验错误定理、错误路径权重、遗漏一个普通块、移除一个数位块。Run separately. **Each should exit 1** with its corresponding diagnostic.

```sh
python3 -I -B verify.py --negative-fixture
python3 -I -B paths.py --negative-control
python3 -I -B packing.py --negative-control
python3 -I -B nested.py --negative-control
```

```text
EXPECTED REJECTION: Lean rejected the false theorem
FAIL: wrong surviving columns: expected 48, found 47
FAIL: plain block omitted from numerator
FAIL: nested numerator mismatch
```

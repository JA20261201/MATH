# 稀疏系数模的有理逼近障碍 · A rational obstruction for sparse coefficients in paired restriction defects

[研究稿 PDF](CoreObstruction.pdf) · [TeX](CoreObstruction.tex) · [Lean 清单 / Manifest](manifest.json) · [SHA256SUMS](SHA256SUMS)

**主要推导与撰写由 AI 完成，经独立 AI 审读，未经人类同行评议。** AI-generated research manuscript, independently AI-checked, not human peer-reviewed. No priority claim.

## 结论与边界 · Scope

设 r、q 为同一素数 p 的幂，两个循环群的阶为 r、qr。在特征 p 上，系数模对第二因子自由。限制到第一因子，以不变上同调类为目标。若正次限制余核恰好是 g 个永久正向配对，自由秩 f 超出 g 的部分记为 H。

- **定理 1.1：** 固定 q ≥ 3，g = ⌊αr⌋，0 < α < 1/(q−1)。若在某个自由基下，第一个生成元减去恒等算子的矩阵每列至多一个非零元，则几乎每个这样的密度所需的最小 H 为 (log r)^(2+o(1))。允许零列、树、多个环、非单位权和同行碰撞。第 4 节还给出有返回整除条件的矩形块版本。对所有无理密度，这两类中的最小 H 都趋于无穷。
- **定理 3.1：** 不必事先知道构造配方。对含有合适自由子商的系数模，直接从幂的 Smith 指数和相邻 Farey 分数推出分母预算。另有允许部分非收缩方向的外幂判据。
- **定理 5.1：** 不要求稀疏性。在固定门槛以下的正极限密度、H = o(r) 时，去掉可逆部分后的稳定格扩张长度至少为 r²/H 的常数倍。匹配示例的密度趋于指定倒数，并不要求每一步的重数都是固定密度乘 r 再取整。

The logarithmic lower bound applies to the specified classes, **not to arbitrary coefficients**. The unrestricted results concern noncontracting directions and the distribution of lattice weights, not a general matching lower bound on H. Companion inputs are pinned by commit in the paper.

## 部分形式化 · Selected Lean proofs

The [manifest](manifest.json) binds 77 named targets, including definitions, to exact source hashes and labels. Their interfaces use separate mathematical hypotheses. This is not an end-to-end formal proof.

- [Powers.lean](Powers.lean), 19 targets, Lemma 2.1. Intersection of two lists of pulled-back conditions, iteration and remainder obstruction, including exceptional directions. Uses abstract dimension, valuation and Smith-coordinate hypotheses.
- [Farey.lean](Farey.lean), 7 targets, Lemma 2.2. Mediant bracketing, determinant and endpoint bounds in the integer specialization of the lemma, including the final numerator estimate.
- [Aggregate.lean](Aggregate.lean), 7 targets, Theorem 3.1. Aggregates errors and budgets over finite lists with a common multiple, given local bounds and the generator deficit. Not the subquotient reduction or the least-common-multiple asymptotic.
- [Bulk.lean](Bulk.lean), 8 targets, Lemma 3.2. Valuation inequalities, iteration and cleared rational gap arithmetic. Assumes minor product data and upper estimates; does not construct the exterior matrices.
- [Cycles.lean](Cycles.lean), 25 targets, Proposition 4.1. Finite functional paths, cyclic window accounting and the discard budget. Assumes the matrix interpretation and rank witnesses. The rectangular block extension is a written proof.
- [Spread.lean](Spread.lean), 11 targets, Theorem 5.1. Ordered jumps and a quantitative sum bound from rectangle support constraints, with zero-based indexing. The linear algebra and lattice comparison giving those constraints remain inputs.

未在 Lean 中完整构造 Smith 基、上同调对应、格、子商及度量下界。有限算例不取代一般证明。

## 数学复算 · Finite controls

- [cores.py](cores.py) → [expected](cores-expected.txt). 6,055 functional matrices with monomial entries of leading coefficient one. Includes ties, zero columns, multiple cycles and attached trees. Evaluates actual kernel reductions and the companion lifting formulas, not an independent cohomology calculation.
- [obstruction.py](obstruction.py) → [expected](obstruction-expected.txt). 60 matrices ruled out of the functional class by determinant and trace, plus 4 singular examples. Checks 116 Smith product inequalities by binary truncation ranks. Separately tests 418,628 numerical brackets and 2,528 rational sums, not all associated modules.
- [spread.py](spread.py) → [expected](spread-expected.txt). 1,423 weighted examples, 56,717 ordered spread checks, including a scaling test on 29 members of the final family. Uses the long-power column deficit and explicit path costs; no general lattice solver.

## 复验 · Replay

Linux x86-64, CPython 3.12.16 standard library. Official [Lean version](lean-toolchain) 4.37.1 with lean, leanchecker, leanexport and nanoda_bin from the same bin directory on PATH. No Mathlib. Run in a trusted copy of this directory.

```sh
sha256sum -c SHA256SUMS
python3 -I -B verify.py
python3 -I -B cores.py
python3 -I -B obstruction.py
python3 -I -B spread.py
```

[verify.py](verify.py) → [expected.txt](expected.txt). Strict Lean compilation, printed axiom dependencies limited to propext, Classical.choice and Quot.sound, kernel replay, export checks and Nanoda. Adding -O to the three mathematical Python checks must preserve their outputs. Hashes check integrity only.

负对照分别检验错误定理、误保留临界环、篡改矩阵幂及漏做格扩张。Run separately. **Each should exit 1** with its corresponding diagnostic.

```sh
python3 -I -B verify.py --negative-fixture
python3 -I -B cores.py --negative-control
python3 -I -B obstruction.py --negative-control
python3 -I -B spread.py --negative-control
```

```text
EXPECTED REJECTION: Lean rejected the false theorem
FAIL: contractive cycle has no lost column
FAIL: Smith product bound failed
FAIL: lattice is not S-stable
```

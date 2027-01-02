# 每份配对的平均代价何时趋于一？ · When does the average price of a restriction pair approach one?

[研究稿 PDF](DenseCycles.pdf) · [TeX](DenseCycles.tex) · [验证清单 / Manifest](manifest.json) · [文件校验 / SHA256SUMS](SHA256SUMS)

**主要推导和撰写由 AI 完成，另经独立 AI 复核，未经人类同行评议。** AI-generated research manuscript, independently AI-checked, not human peer-reviewed. No priority claim.

## 结论与边界 · Scope

考虑同一素数 p 的幂 r ≥ 3、q ≥ 2。两个循环群的阶为 r 和 qr，系数域特征为 p。限制到第一个因子，以不变类为目标。系数模在第二因子上自由，成本是它的自由秩。要求正次限制余核恰好是 g 个永久正向配对。

**固定 q，令 u = √(r/q)。平均每份的最低秩趋于 1，当且仅当 g/u 趋于无穷。** 这不要求在有限参数处已精确达到秩 g。例如 g = ⌊r^(2/3)⌋ 时，平均成本趋近于一，但对充分大的 r 仍不能精确达界。

- 定理 1.1、2.1：用两处边界修正保留加权循环内部的配对，再分批实现。额外成本对任意重数都有 O_q(u log log r) 上界。
- 定理 4.1 **只针对文中限定的直和模型**。在精确达界门槛以下取固定密度 α，g = ⌊αr⌋。有理密度的最小额外成本与 u 同阶；无理密度下，额外成本与 u 的比值趋于无穷。几乎所有密度以及明确给出的 √2/(2q) 都需要与 u log log r 同阶的额外成本。
- 不能据此断言一般自由系数模也需要这个对数因子。其他构造能否给出统一 O_q(u) 额外成本仍未解决。

The threshold is for all coefficients free over the second group. Only the method-specific lower bound uses the direct-sum model of dense cycles, small batches and exact unit-price summands. The metric statement is with respect to Lebesgue measure on the indicated density interval.

Inputs: [restriction formulas and saturation](https://github.com/JA20261201/MATH/tree/bec8d15f80cef9ccf0bbb4a5555f4e524b1e2d0a/publications/2027-01-02/groups/FreeSaturation) · [multiplicity lower bound and small-batch estimate](https://github.com/JA20261201/MATH/tree/71319472216c18b8c3887eceadedde62bd603641/publications/2027-01-02/groups/SharedCycles).

## 局部形式化 · Partial Lean proofs

74 项检查目标含定义，不是 74 个独立定理。The manifest pins each file to this TeX revision. Not a full formalization.

- [Columns.lean](Columns.lean), 57 targets, Theorem 2.1. Concrete cyclic sums, powers and targets, endpoint tests, row-kernel calculations, matching representative indices and rank accounting. Does not formalize full modules, span and quotient arguments or the companion restriction theorem.
- [Penalty.lean](Penalty.lean), 7 targets, Lemma 3.1. The per-block excess bound, reciprocal discrepancy and aggregation over finite lists after clearing denominators. Does not prove the measure or irrationality statements.
- [Greedy.lean](Greedy.lean), 10 targets, Lemma 3.3. Rounding and remainder inequalities given the batch size bounds, double-exponential descent from the contracting range and telescoping. The batch existence and final asymptotic reasoning remain on paper.

## 有限复算 · Finite controls

- [check.py](check.py) → [check-expected.txt](check-expected.txt). Ten dense cycles in characteristics 2, 3, 5 and 7. Checks monomial powers, actual kernel reductions, the two corrections, obstruction spaces and arrows. Two of these additionally expand the signed tensor calculation: r=64 in characteristic 2 through degree 6 and r=243 in characteristic 3 through degree 3. Adapts the earlier sparse linear algebra control.
- [batch.py](batch.py) → [batch-expected.txt](batch-expected.txt). Integer tests of 5,629 inputs and 4,207 dense batches, including powers as large as 2^1024. Records final small remainders but does not assign their realization costs. No enumeration of the associated large matrices.

有限检验不代替证明。Neither program proves the asymptotic results.

## 复验 · Replay

Linux x86-64, CPython 3.12.16 standard library. Official [Lean version](lean-toolchain) 4.37.1 with lean, leanchecker, leanexport and nanoda_bin from the same bin directory on PATH. No Mathlib. Use a trusted copy; run in this directory.

```sh
sha256sum -c SHA256SUMS
python3 -I -B verify.py
python3 -I -B check.py
python3 -I -B batch.py
```

[verify.py](verify.py) → [expected.txt](expected.txt). Strict compilation, printed axiom dependencies limited to propext, Classical.choice and Quot.sound, kernel replay, export checks and Nanoda. Adding -O to Python for the two finite controls must give identical outputs. Hashes check integrity only.

三项负控分别检出错误定理、移除出口修正、提前一步停止参数选取。Run separately; **each should exit 1** with its corresponding message below.

```sh
python3 -I -B verify.py --negative-fixture
python3 -I -B check.py --negative-control
python3 -I -B batch.py --negative-control
```

```text
EXPECTED REJECTION: Lean rejected the false theorem
FAIL: exit correction: expected E=65, found E=66
FAIL: not the first positive J
```

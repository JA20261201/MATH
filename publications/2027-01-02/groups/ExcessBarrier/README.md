# 配对限制缺陷的额外秩何时改变尺度？ · A change of scale in the excess rank of paired restriction defects

[论文 PDF](ExcessBarrier.pdf) · [TeX](ExcessBarrier.tex) · [Lean 验证清单 / Manifest](manifest.json) · [SHA256SUMS](SHA256SUMS)

**主要推导和写作由 AI 完成，经独立 AI 复核，未经人类同行评议。** AI-generated research manuscript, independently AI-checked, not human peer-reviewed. No priority claim.

## 结论与边界 · Scope

设 r ≥ 3 和 q ≥ 2 为同一素数 p 的幂。两个循环群的阶为 r 和 qr，在特征 p 上考虑到第一因子的限制映射，以不变上同调类为目标。系数模在第二因子上自由。要实现恰好 g 个永久正向配对，最低自由秩比 g 多多少？

- **q = 2：** 即使只要求奇、偶两侧维数均至少为 g ≥ 1，额外秩 H 也满足 r − 1 − g ≤ (5H + 2)H。对任意固定有理密度 0 < α < 1，取 g = ⌊αr⌋，最低额外秩与 √r 同阶。若约化后的实际核与首层像交集为零，则纯正向配对还受线性下界约束。
- **固定 q ≥ 3：** 对所有重数取最坏情形，最低额外秩与 √r 同阶。对几乎每个 0 < α < 1/(q−1)，最低额外秩除以 √r 的下极限为零。在 α = 1/(q+1) 处，沿无限子序列甚至只需常数额外秩。例：q = 4、r = 2^(4j+1) 且 j 足够大时，g = ⌊r/5⌋ 的最低额外秩恰为 1。

The lower estimate transfers large minors between lattices after controlling the negative Smith mass from two layers. For larger ratios a parallel path restores columns while unit inputs remove unwanted odd classes. Adjustable blocks at successive powers of p eliminate the logarithmic loss of the earlier restricted construction. This does not give the same uniform upper bound at q = 2, or claim a full-sequence limit from a subsequence. The four companion inputs are linked at fixed commits in the paper.

## 部分形式化 · Selected Lean proofs

The [manifest](manifest.json) binds all 98 named targets (including definitions) to the exact source and labels. **并非全文形式化。** The following are separate conditional or combinatorial certificates. Their mathematical interfaces are identified on paper, not by one end-to-end Lean theorem.

- [Poles.lean](Poles.lean), 21 targets, Lemma 2.1. Filtered sums and products, resolvent recurrence, lattice weights, complementary minor loss and the two inequalities. Requires the expansion identities, lattice generator data and stable rank constraints, not a construction of Smith bases or the adjugate.
- [Price.lean](Price.lean), 18 targets, Theorem 3.1. Exchange, truncated dimension, pole budget and the square-root barrier. Assumes the column and span data, minor inequality and row estimate; does not derive them all from a module.
- [Rigid.lean](Rigid.lean), 11 targets, Proposition 4.1. Nilpotent orbit, exclusion of high exponents and linear bound for zero reduced actual kernel, using abstract lift laws, injectivity and determinant inputs. Not the full intersection criterion.
- [Contrast.lean](Contrast.lean), 26 targets, Theorem 5.1(3). The one-extra-rank family with replacement weight 2: paths, row collision, shifted coefficient kernels, threshold arithmetic and infinite parameters. The price conclusion uses the saturation obstruction and realization bounds. Not the full multi-column family.
- [Digits.lean](Digits.lean), 22 targets, Theorem 6.1. Digit lists, geometric cost, finite gap allocation and tail arithmetic. Does not prove base expansions for reals, almost-everywhere occurrence, or the coefficient construction. The restriction formulas are external throughout.

## 数学复算 · Finite checks

- [verify_excess.py](verify_excess.py) → [expected](verify_excess-expected.txt). Tests the sharp lattice loss, filters 65,536 polynomial matrices over F₂ (352 with the required divisibility and nilpotent reduction), and tests four further pure examples and their conjugates. Checks include actual kernels, minor valuations and price inequalities in the applicable cases, not all lifts.
- [contrast.py](contrast.py) → [expected](contrast-expected.txt). Replays powers and kernel reductions for 417 constructions (384 periodic, 19 second family, 14 third family). Includes finite periodic examples below the paper's sufficient size cutoff. The third family uses the light-edge version. Both matrix controls evaluate the lifting formulas, not a fresh cohomology computation.
- [digits.py](digits.py) → [expected](digits-expected.txt). Checks 15,551 uniform assemblies and 22,050 finite gap examples. Does not realize the small remainder, prove a measure statement or replace an asymptotic argument.

## 复验 · Replay

Linux x86-64, CPython 3.12.16 standard library. Official [Lean version](lean-toolchain) 4.37.1 with lean, leanchecker, leanexport and nanoda_bin from the same bin directory on PATH. No Mathlib. Run in a trusted copy of this directory.

```sh
sha256sum -c SHA256SUMS
python3 -I -B verify.py
python3 -I -B verify_excess.py
python3 -I -B contrast.py
python3 -I -B digits.py
```

[verify.py](verify.py) → [expected.txt](expected.txt). Strict Lean compilation, printed axiom dependencies limited to propext, Classical.choice and Quot.sound, kernel replay, export checks and Nanoda. Adding -O to the three mathematical Python controls must preserve the outputs. Hashes check integrity only.

四项负对照分别针对错误定理、过小的换格损失、改变替换路径权重、超过允许的扣减范围。Run separately. **Each should exit 1** with its corresponding diagnostic.

```sh
python3 -I -B verify.py --negative-fixture
python3 -I -B verify_excess.py --negative-control
python3 -I -B contrast.py --negative-control
python3 -I -B digits.py --negative-control
```

```text
EXPECTED REJECTION: Lean rejected the false theorem
FAIL: m=2 k=2: minor valuation -4 below -2
FAIL: live X columns: expected 8, found 7
FAIL: block loss 729 outside [1,728]
```

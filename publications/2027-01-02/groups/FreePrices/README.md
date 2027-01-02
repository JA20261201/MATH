# 单个限制配对的代价 · The price of a single restriction pair

[研究稿 PDF](FreePrices.pdf) · [TeX](FreePrices.tex) · [验证清单 / Manifest](manifest.json) · [校验表 / SHA256SUMS](SHA256SUMS)

**主要推导和撰写由 AI 完成，另经独立 AI 复核，未经人类同行评议。** AI-generated research manuscript, independently AI-checked, not human peer-reviewed. No priority claim.

## 结论与边界 · Scope

在同一素数 p 的幂 r ≥ 3、q ≥ 2 下，取阶为 r 和 qr 的循环群直积，特征为 p。限制到第一群并取不变类为目标，考察所有正次数的余核与杯积。系数模在第二群上自由，代价按自由秩算。目标是只有永久正向配对，不夹带其他串。

**单做和合做的差距可以无界。** 例如 r=64、q=2，可以用秩 8 做出一个配对，不断言 8 是最小值。若还要求第一增广作用在模 t 约化后为零，则一个配对最少要秩 32。在两种约束下，63 个一起做都只需秩 63。

- 定理 2.1、3.1 和推论 3.2：不限制约化时，单个最低秩在 ⌈√(r/q)⌉ 和它的两倍之间。固定 q，最低秩与 √(r/q) 的比值趋于 1。另给出无穷多组达到取整下界的参数。
- 定理 4.1、5.1、6.1：约化为零时，任意重数都能用格包含和生成元数判定。固定算子 L 后，两个子空间序列的秩决定精确预算，包括二元域。仍须对 L 优化。
- 定理 7.1：若 r−2 = 2(q−1)u，约化为零时单个配对的最低秩恰为 u+1。特别地，q=2 时为 r/2。不能把这个线性下界挪到不限制约化的情形。

The one-pair cost grows as the square root of r/q for fixed q, whereas [the companion saturation theorem](https://github.com/JA20261201/MATH/tree/bec8d15f80cef9ccf0bbb4a5555f4e524b1e2d0a/publications/2027-01-02/groups/FreeSaturation) gives unit cost per pair for all sufficiently large batches. Under trivial reduction the cost may grow linearly. The extension formula in §6 applies to arbitrary finite-length modules over k[[t]] with a specified quotient observation killed by t. It eliminates the intermediate lattice, not the endomorphism. Neither general field independence of the optimization nor an exact unrestricted price for every parameter is asserted.

## 局部形式化 · Partial Lean proofs

95 个检查目标含定义，不是 95 个独立定理。The manifest binds each module to this TeX revision. These are partial certificates, not a formal proof of the entire paper.

- [Growth.lean](Growth.lean), 11 targets, §2: filtered Cayley–Hamilton recurrence implies power divisibility and the rank barrier. The splitting, stable lattice, scaling and recurrence inputs are not constructed in Lean.
- [Tail.lean](Tail.lean), 13 targets, §3: parameter selection, rank bound and survival of the distinguished path from the path-cost formula. No proof here of the matrix-to-path translation, cohomology or asymptotic estimate.
- [Sandwich.lean](Sandwich.lean), 41 targets, §4: powers, split cancellation, depth and primitive tests, kernel reductions and obstruction factorization under abstract hypotheses. Smith form, basis completion and dimension counts remain on paper.
- [Flags.lean](Flags.lean), 12 targets, §6: two-subspace avoidance, length selection, ascending and descending exchange, conditional minimization. Assumes the span laws, compression, rank bounds and extension-cost inputs, not a construction of finite-length modules.
- [Price.lean](Price.lean), 18 targets, §7: generator and determinant inequalities imply the price bounds, rigidity and critical numerical thresholds. The numerical relaxation does not itself produce coefficient modules.

## 有限复算 · Finite controls

- [check.py](check.py) → [check-expected.txt](check-expected.txt). A 1,792-input binary lattice grid, 131 coefficient tests using signed tensor degrees 1–6 and multiplication, including 4 connecting pairs and 7 cycle-and-tail examples in characteristics 2, 3 and 5. Counts are test inputs, not isomorphism classes. Adapts the companion coefficient control.
- [flags.py](flags.py) → [flags-expected.txt](flags-expected.txt). Over the binary field, enumerate submodules and quotient observations up to kernel for 29 nilpotent types of total dimension at most 6 (excluding six singletons). Checks 61,994 minima in 24,357 cases; in 174 cases the endpoint cuts alone miss the true minimum cut.

有限检验不代替一般证明。No universal conclusion relies on these samples.

## 复验 · Replay

Linux x86-64, CPython 3.12.16 standard library. Official [Lean version](lean-toolchain) 4.37.1 with lean, leanchecker, leanexport and nanoda_bin from the same bin directory on PATH. No Mathlib. Use a trusted copy; run in this directory.

```sh
sha256sum -c SHA256SUMS
python3 -I -B verify.py
python3 -I -B check.py
python3 -I -B flags.py
```

[verify.py](verify.py) → [expected.txt](expected.txt). Strict compilation, printed axiom dependencies limited to propext, Classical.choice and Quot.sound, kernel replay, export checks and Nanoda. Adding -O to Python for the two finite controls must give identical outputs. Hashes check integrity only.

三项负控分别检出错误定理、只查一个格包含、只查两个端点的错误判据。Run separately; **each should exit 1** with its corresponding message below.

```sh
python3 -I -B verify.py --negative-fixture
python3 -I -B check.py --negative-control
python3 -I -B flags.py --negative-control
```

```text
EXPECTED REJECTION: Lean rejected the false theorem
FAIL: false claim: upper inclusion alone suffices
FAIL: false claim: the two endpoint cuts suffice
```

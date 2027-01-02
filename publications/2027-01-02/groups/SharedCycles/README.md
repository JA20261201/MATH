# 多少个配对能共享单个配对的主要成本？ · How many restriction pairs can share the price of one?

[研究稿 PDF](SharedCycles.pdf) · [TeX](SharedCycles.tex) · [验证清单 / Manifest](manifest.json) · [文件校验 / SHA256SUMS](SHA256SUMS)

**主要推导和撰写由 AI 完成，另经独立 AI 复核，未经人类同行评议。** AI-generated manuscript, independently AI-checked, not human peer-reviewed. No priority claim.

## 结果与边界 · Scope

把阶为 r、qr 的两个循环 p 群做直积，r ≥ 3、q ≥ 2 都是 p 的幂。在特征 p 的任意域上，限制到第一因子，以不变上同调类为目标。要求系数模对第二因子自由，成本按自由秩计。目标余核恰为 g 个永久正向配对，不带其他串。不要求第一作用约化为零。

**固定 q，令 u = √(r/q)。合做 g 份和做一份的最低成本之比趋于 1，当且仅当 g/u 趋于 0。** 在这一范围内，r 足够大时，每个最优系数模都绝对不可分解。比值趋于 1 不表示有限参数下成本相同。

- 定理 2.1：偶次余核维数 g 已迫使自由秩 f 满足 r ≤ qf(f−g+1)。命题 2.2 对正向箭头进一步加强。
- 定理 3.1、引理 4.1：用同一加权循环上的重叠窗口，把多个配对安排在一起。例如 r=4096、q=2 时，8 份可用秩 75 实现，分开至少需要 368。没有断言 75 最优。
- 定理 1.1：全范围成本与 max(u,g) 同阶。未给出 g/u 趋于正的有限常数时的精确极限曲线。

The multiplicity threshold follows from counting surviving lattice rows and fitting the omitted windows of a common weighted cycle. It is not an equality criterion for finite ranks. The lower and upper estimates are uniform over the coefficient field, with q fixed for the asymptotics.

Inputs: [free restriction formula](https://github.com/JA20261201/MATH/tree/bec8d15f80cef9ccf0bbb4a5555f4e524b1e2d0a/publications/2027-01-02/groups/FreeSaturation) · [single-pair bounds](https://github.com/JA20261201/MATH/tree/681b3c69f9bb82424526e5137642c779f01d9f3a/publications/2027-01-02/groups/FreePrices).

## 局部形式化 · Partial Lean proofs

49 项检查目标含定义，不是 49 个独立定理。The manifest pins the files to this TeX revision. Not a full formalization.

- [Barrier.lean](Barrier.lean), 9 targets, Theorem 2.1. Derives the weight gaps and row-count bound from coordinate generation, edge and valuation hypotheses. Does not construct the stable lattice or formalize Proposition 2.2.
- [Cycles.lean](Cycles.lean), 39 targets, Theorem 3.1. Connects the concrete sparse weights to window sums and path costs, including active and inactive powers and distinct targets. Also tests kernel conditions symbolically on individual coefficient rows. Does not construct the full module or formalize the cohomology input.
- [Fit.lean](Fit.lean), 1 target, Lemma 4.1. Converts the integer approximation bounds to the window hypotheses. Does not establish the real approximation, the asymptotic passage or absolute indecomposability.

## 有限复算 · Finite controls

- [coeff.py](coeff.py) → [coeff-expected.txt](coeff-expected.txt). Exact monomial paths, reduced kernels, obstruction spaces and arrows for 11 theorem instances in characteristics 2, 3, 5 and 7, including the rank-75 example. Two additional smaller controls use modified weight totals and placement to allow direct signed tensor and cup calculations through degree 6; they are not instances of the full spacing assumptions. Uses sparse linear algebra adapted from the single-pair control.
- [fit.py](fit.py) → [fit-expected.txt](fit-expected.txt). Exact integer arithmetic for 631 parameter inputs (210 designated same-prime power inputs), 3,155 window checks, both phase endpoints and size equalities. No floating point rounding is used.

这些有限检验不代替一般证明。Neither finite control proves a universal assertion.

## 复验 · Replay

Linux x86-64, CPython 3.12.16 standard library. Official [Lean version](lean-toolchain) 4.37.1 with lean, leanchecker, leanexport and nanoda_bin from the same bin directory on PATH. No Mathlib. Use a trusted copy; run in this directory.

```sh
sha256sum -c SHA256SUMS
python3 -I -B verify.py
python3 -I -B coeff.py
python3 -I -B fit.py
```

[verify.py](verify.py) → [expected.txt](expected.txt). Strict compilation, printed axiom dependencies limited to propext, Classical.choice and Quot.sound, kernel replay, export checks and Nanoda. Adding -O to Python for the two finite controls must give identical outputs. Hashes check integrity only.

三项负控分别检出错误定理、扰动一个活跃窗口、提前一步停止逼近。Run separately; **each should exit 1** with its corresponding message below.

```sh
python3 -I -B verify.py --negative-fixture
python3 -I -B coeff.py --negative-control
python3 -I -B fit.py --negative-control
```

```text
EXPECTED REJECTION: Lean rejected the false theorem
FAIL: active columns of D^(r-1) disagree with prediction
FAIL: first crossing
```

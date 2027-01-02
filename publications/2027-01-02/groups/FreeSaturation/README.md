# 配对限制余核何时达到维数下界？ · When do paired restriction defects attain their dimension bound?

[研究稿 PDF](FreeSaturation.pdf) · [TeX](FreeSaturation.tex) · [验证清单 / Manifest](manifest.json) · [校验表 / SHA256SUMS](SHA256SUMS)

**主要推导与撰写由 AI 完成，另经独立 AI 复核，未经人类同行评议。** AI-generated research draft, independently AI-checked, not human peer-reviewed. No priority claim.

## 结论与边界 · Scope

取同一素数 p 的幂 r ≥ 3、s ≥ 2，在任意特征 p 的域上考察从 Cᵣ × Cₛ 限制到第一因子的正次上同调，以不变类为目标。与[允许短块的模型](https://github.com/JA20261201/MATH/tree/400abf5960ad0153bbe1e1f19a46d4463e4dc7db/publications/2027-01-02/groups/BoundedCore)不同，这里要求系数模在第二因子上自由，**一个短块都不能有**。

- **定理 2.1。** 提升矩阵多算一层，就能结合实际核的约化算出奇偶两侧余核及杯积箭头。只保留提升障碍而丢掉实际核不够。
- **定理 3.1、3.2 和第 4 节。** h 个永久正向配对的秩下界为 h，反向为 (r−1)h。能否达界的答案相同：存在整数 d 使 h(s+1) ≤ rd 且 (r−1)d ≤ h(s−1)。任一可行重数都有绝对不可分解的系数模实现。
- s ≤ r 时无正重数达界。s = 2r 时达界重数恰为 r−1 与 r 的非负整数组合。比如 r = 8，7 和 8 可以，9 不行，14 又可以。s = qr、q ≥ 3 时，正重数恰从 ⌈(r−1)/(q−1)⌉ 起全部可行。
- **定理 5.1。** s = 2r 时，正向达界先要求第一增广矩阵能被 t² 整除；除完后只看前两层。给出固定首层时的矩阵计数，不是一般同构类计数。命题 6.1 另给出第一作用约化为零时三个范围的完整维数判据。

We characterize equality in the rank bound for pure forward or pure backward pairs with Q-free coefficients. The integer test is equivalent to a cyclic window problem; primitive periods with a Jordan return map yield absolutely indecomposable realizations. This does not classify all mixed pairs at equality or all profiles at arbitrary ranks. In particular, failure of saturation does not rule out a larger realization.

## 局部形式化 · Partial Lean proofs

79 项检查目标含定义，不是 79 个独立定理。The manifest pins the following modules to the TeX source. Not a full formalization.

- [Lift.lean](Lift.lean), 27 targets, Theorem 2.1: representative kernel, obstruction, image, lift independence and arrows assuming the layer identities and lifted product. No concrete ring construction or group resolution.
- [Windows.lean](Windows.lean), 16 targets, Theorem 3.1: determinant inequalities iff periodic weights of prescribed total satisfying both window tests. Does not prove the matrix reduction or absolute indecomposability.
- [Gaps.lean](Gaps.lean), 25 targets, Theorem 3.2: arithmetic from the integer criterion, including the generators, gaps and conductor.
- [Jets.lean](Jets.lean), 11 targets, Theorem 5.1: excess identity and equivalence on lists assuming the stated Smith and Jordan data identities. The matrix identities, first-order elimination and counting remain on paper.

## 有限复算 · Finite controls

- [coeff.py](coeff.py) → [coeff-expected.txt](coeff-expected.txt). 17 modules over the binary and ternary fields. Compares signed tensor cocycles through degree 6 with the obstruction calculation and multiplication graphs. Includes 8 syzygy comparisons with connecting maps, nonzero obstruction and lift changes. Adapts sparse elimination from the earlier control.
- [jets.py](jets.py) → [jets-expected.txt](jets-expected.txt). All 512 and 65,536 binary first-order terms for fixed single blocks at r = 4, f = 3 and 4 respectively; another 6,636 samples across 16 types; 111,706 integer triples and 3,422 cyclic words. Checks the first-order factor of the count, not an enumeration of arbitrary higher coefficients.

这些是有限样例检验，不代替一般证明。Neither program proves the general results.

## 复验 · Replay

Linux x86-64, CPython 3.12.16 standard library. Official [Lean version](lean-toolchain) 4.37.1 with lean, leanchecker, leanexport and nanoda_bin from the same bin directory on PATH. No Mathlib. Use a trusted copy; run in this directory.

```sh
sha256sum -c SHA256SUMS
python3 -I -B verify.py
python3 -I -B coeff.py
python3 -I -B jets.py
```

[verify.py](verify.py) → [expected.txt](expected.txt). Strict compilation, printed axiom dependencies limited to propext, Classical.choice and Quot.sound, kernel replay, export checks and Nanoda. Adding -O to Python for the two finite controls must give identical outputs. Hashes check integrity only.

三项负控分别检出错误定理、抹去非零障碍、只看 Jordan 块长的错误判据。Run separately; **each should exit 1** with its corresponding message below.

```sh
python3 -I -B verify.py --negative-fixture
python3 -I -B coeff.py --negative-control
python3 -I -B jets.py --negative-control
```

```text
EXPECTED REJECTION: Lean rejected the false theorem
FAIL: obstruction numerator space mismatch
FAIL: false claim: Jordan lengths alone suffice
```

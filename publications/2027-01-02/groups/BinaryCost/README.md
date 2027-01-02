# 二阶第二因子的可加性 · Additive costs with a second factor of order two

[论文 PDF](BinaryCost.pdf) · [TeX](BinaryCost.tex) · [验证清单 / Manifest](manifest.json) · [SHA256SUMS](SHA256SUMS)

**AI 研究稿，经过独立 AI 复核，未经人类同行评议。** 主要推导、写作和验证由 AI 完成，未主张首创。AI-generated draft, independently AI-checked, not human peer-reviewed. No priority claim.

## 要点 · Main result

固定特征二的域，r 是不小于 4 的 2 的幂。考虑从 Cᵣ × C₂ 到第一因子的限制映射，目标取第二因子不变的上同调类。指定全部正次数的余核和杯积作用。我们最小化的是 **第二因子的自由块数**，即 T 的秩，不是系数模的总维数。

- **定理 1.1。** 最小成本对分次模的有限直和可加。把两项放在一起实现，既不会多花，也不能省。与此相反，第二因子换成 C₄ 时，两个配对联合实现的节省量就能任意大。
- **定理 2.1、命题 3.1、4.1。** 用交替关系记录可提升性，把乘积映射沿整条路径传递。临界端点和持续串的后继都必须计入下界。逐块链构造达到该界。
- **定理 5.1、推论 5.2。** 固定第一因子在 TM 上的作用。当长度 r−1 的块数 z 取所需最小值 m 时，三个不等式给出完整判据。r>4 时列出了全部最优 Jordan 型。r=4 时，即使成本最优也可能有 z>m，不能照搬该结论。

Theorem 1.1 gives an additive minimum for the whole positive graded restriction defect, including multiplication. The difference from the dimension-only cost is (r−4)m + F + d + j, with the four counts defined on page 2. The criterion for a specified Jordan type on TM covers the minimum-z stratum. The paper does not classify the entire z>m region.

**Companion inputs.** [Classification and cup maps](https://github.com/JA20261201/MATH/tree/bd87c9743e357d322fa64f70211e491e652de60f/publications/2027-01-02/groups/DefectModules) · [Dimension-only cost](https://github.com/JA20261201/MATH/tree/237c74494f7149d9f8a23baccb80974cc005c5fe/publications/2027-01-02/groups/JointCost) · [Unbounded savings at larger second order](https://github.com/JA20261201/MATH/tree/a1717bf162f3360fa4599a4d488d8fe9f5ee4b22/publications/2027-01-02/groups/MixedCost)

## 局部形式化 · Partial Lean verification

110 项目标含定义，不是 110 个独立定理。文件与本版 TeX 的散列和标签均列在清单中。These targets include definitions. They do not formalize the entire paper.

- [Alternating.lean](Alternating.lean) (44, Theorem 2.1): path transport, quotient inverses, shifts, kernel saturation, compression and extra coordinates. Assumes given projections, sections, transport and coordinate laws. Does not identify group cohomology or build the whole coefficient module.
- [Peeling.lean](Peeling.lean) (22, Proposition 3.1): adapts the earlier padded-sum method to both parities, a terminal lag of zero or one, and the persistent correction. Assumes valid prefixes, parity, lifetimes and separating coordinates on surviving heads.
- [Charge.lean](Charge.lean) (22, Proposition 3.1): relation projections, kernel inclusions, rank losses, price and equality conditions. Requires the path counts, appropriate rank-nullity inputs and monotonicity of dimension.
- [Chain.lean](Chain.lean) (20, Proposition 4.1): finite shift and terminal criterion, two-state persistence, prefix transport and sampled lifetimes in the coordinate model. Does not prove the universal upper bound by itself.
- [Packing.lean](Packing.lean) (2, Theorem 5.1): constructs the extra pair counts and proves the converse capacity bound. The basis splittings and realization remain on paper.

## 有限复算 · Finite controls

[check.py](check.py) → [cup-expected.txt](cup-expected.txt). Constructs 86 coefficient modules over the two-element field at r=4 and 8, recovers the relations and checks prices. Uses the tensor complex in degrees 1–12 and checks 946 degree-one maps and 860 periodicity maps. This tests attainment on examples, not universal minimality.

[slice.py](slice.py) → [slice-expected.txt](slice-expected.txt). Over the two-element field with fixed canonical maps of each admissible rank pair, enumerates both relations at w=1,2. Compares the observed and predicted sets of outputs at z=m. At w=3 it tests necessity on a deterministic sample (10,000 draws, not exhaustive), plus a separate z>m example. No claim about all dimensions follows from those tests.

## 复验 · Replay

Linux x86-64, CPython 3.12.16 standard library; official [Lean version](lean-toolchain) 4.37.1 with lean, leanchecker, leanexport and nanoda_bin on PATH from the same bin directory. No Mathlib. Run from this directory with a trusted copy.

```sh
sha256sum -c SHA256SUMS
python3 -I -B verify.py
python3 -I -B check.py
python3 -I -B slice.py
```

[verify.py](verify.py) → [expected.txt](expected.txt). Checks the pinned Lean modules by strict compilation, printed dependencies restricted to propext, Classical.choice and Quot.sound, kernel replay, export checks and Nanoda. Repeat the two finite checks with Python's -O flag for identical output. Checksums establish file integrity only.

三项负对照分别检出错误定理、抹去反向箭头、遗漏孤立持续奇串的可选配对。Run each separately. **Each must exit 1**, with the corresponding diagnostic below.

```sh
python3 -I -B verify.py --negative-fixture
python3 -I -B check.py --negative-control
python3 -I -B slice.py --negative-control
```

```text
EXPECTED REJECTION: Lean rejected the false theorem
FAIL: cup mismatch at degrees 2 -> 3
FAIL: slice mismatch w=1 P=1 z=0
```

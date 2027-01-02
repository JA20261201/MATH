# 限制缺陷的乘积成本 · The cost of multiplication in restriction defects

[论文 PDF](MixedCost.pdf) · [TeX](MixedCost.tex) · [验证清单 / Manifest](manifest.json) · [SHA256SUMS](SHA256SUMS)

**研究稿，未经人类同行评议。** 主要推导、写作与验证由 AI 完成，修订后经独立 AI 复核。不主张全球首创。AI-generated research draft, independently AI-checked, not human peer-reviewed. No priority claim.

## 要点 · Results

取同一素数的幂 r,s ≥ 3，底域特征为该素数。把直积到第一因子的限制映射取到第二因子不变类，指定全部正次余核及其杯积作用。问第二因子至少要有几个满长约旦块，而非最小总维数。

- **定理 1.1、2.1。** 把问题压缩到两个有界维数的空间。允许的关系、标记及映射不含两群的阶；最小值是 dim A + dim B − rank π + (r−3) rank q 的最小值。证明包含从图到实际交换幂零算子的反向构造。
- **定理 4.1、推论 5.1。** 最小值与 s 无关，随 r 最终为仿射函数。每个反向配对贡献的斜率为奇串长度（偶串有限时）或 1（偶串持续时）。正向配对的共享秩按两侧状态数的较小者计；持续奇串到长度 h>1 的有限偶串只贡献 1。
- **命题 5.2。** 只需两个不可分解块，合做就能比分开最优实现少任意多个满长块。反向偶长 H、奇长 ℓ，正向奇长 H+D、偶长 ℓ+D，其中 H≥ℓ≥2、D≥1。两条延迟映射在复合时抵消，恰好节省 H−ℓ。
- **定理 6.1。** 反向作用为零时，化为固定首列的矩阵秩优化；双向均为零时得到显式公式。一般情形尚不知是否真的发生斜率变化，或同特征换域是否会改变最优值。

For two cyclic p-groups of orders r,s ≥ 3 in characteristic p, prescribe the entire positive graded restriction cokernel, including its cup action. The minimum counts full blocks on the second factor, not total dimension. A bounded diagram problem computes this cost, independently of s, with an explicit eventual slope in r. It is a finite search over finite fields, not an efficiency claim. Two indecomposables can have an unbounded joint saving (Proposition 5.2). Neither order-two regime is treated. Field independence at fixed characteristic and the existence of genuine slope changes remain open here.

Companion inputs: [graded classification and cohomology comparison](https://github.com/JA20261201/MATH/tree/bd87c9743e357d322fa64f70211e491e652de60f/publications/2027-01-02/groups/DefectModules) and [joint dimension problem and rank cuts](https://github.com/JA20261201/MATH/tree/237c74494f7149d9f8a23baccb80974cc005c5fe/publications/2027-01-02/groups/JointCost). The paper cites prior linear-relation and Kronecker rank work separately.

## 局部形式化 · Partial Lean proofs

88 个检查目标，包含定义，不是 88 个独立定理。只核验列明的推理，非全文形式化。The manifest pins each source to this TeX version. Targets include definitions.

- [Compress.lean](Compress.lean) (41): transport of stages and quotient sets, both arrow squares, exact completion in split coordinates, cost, slack and bounds. Assumes the coordinate splittings, rank counts and relevant stage data; no general Jordan theorem or vector-space dimension theory.
- [Markers.lean](Markers.lean) (15): recovers both relations and three marks given projection tables, additivity and generator lifts. Does not derive the tables from the entire grid.
- [Paths.lean](Paths.lean) (11): finite-sum peeling and path independence given incoming and step edges, scalar laws and independence of heads modulo the stages. Obtaining these heads and converting to the rank bound are on paper.
- [Saving.lean](Saving.lean) (21): delayed chain maps, edge preservation, zero compositions, kernel/image and splitting identities, head action and arithmetic of the saving. Does not prove global optimality on its own.

## 有限复算 · Finite checks

- [check.py](check.py) → [cup-expected.txt](cup-expected.txt). Recovers the marks and relations from commuting matrices, solves signed total cocycle equations in degrees 1–10, compares 396 degree-one and 352 periodicity graphs modulo denominators across 44 examples in characteristics 2, 3 and 5. Includes the shared cost 8 versus 9 for H=3, ℓ=2, D=1, r=s=3 and a persistent odd source paired to a finite even target. These samples do not certify an infinite tail or prove minimality.
- [windows.py](windows.py) → [windows-expected.txt](windows-expected.txt). Compares complete sets of small head-constrained relation maps with window matrices over the two- and three-element fields (350,158 candidates); checks the shortened-source cut at zero heads. Not a solver for arbitrary diagrams.

## 复验 · Replay

Linux x86-64, CPython 3.12.16 standard library; official [Lean version](lean-toolchain) 4.37.1 with lean, leanchecker, leanexport and nanoda_bin from the same bin directory on PATH. No Mathlib. Run from this directory, using a trusted copy. Hashes check file identity only.

```sh
sha256sum -c SHA256SUMS
python3 -I -B verify.py
python3 -I -B check.py
python3 -I -B windows.py
```

[verify.py](verify.py) → [expected.txt](expected.txt). Strict Lean compilation, printed dependencies limited to propext, Classical.choice and Quot.sound, kernel replay, export checks and Nanoda. Repeating the two finite checks with Python's -O flag must give identical output.

负对照应分别以状态 1 退出；三项依次拒绝错误命题、抹去反向作用和漏掉源串缩短的错误公式。Run these separately; **each must exit 1**, with the corresponding diagnostic below.

```sh
python3 -I -B verify.py --negative-fixture
python3 -I -B check.py --negative-control
python3 -I -B windows.py --negative-control
```

```text
EXPECTED REJECTION: Lean rejected the false theorem
FAIL: cup graph at degrees 2 -> 3
FAIL: zero-head maximum rank disagrees with source cut
```

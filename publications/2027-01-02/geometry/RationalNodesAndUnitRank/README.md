# 有理节点曲线上的相容性与单位秩代价

[英文研究稿 · PDF](RationalNodesAndUnitRank.pdf) · [TeX](RationalNodesAndUnitRank.tex) · [前篇：捏合](https://github.com/JA20261201/MATH/blob/d3413b330afa1769723fc0dfc55fbf380e5d48ce/publications/2027-01-02/geometry/PinchingWithPrescribedSupports/PinchingWithPrescribedSupports.pdf)

给每个标签指定两个不同的普通节点，标签之间也不共用节点。若有同一条线丛，能为选中标签的每个节点分别给出只在该点为零的截面，就称它们相容。每次考察的子族可以另选线丛。

- **定理 1.1。** 不再需要多分支奇点或正亏格正规化。只用有理数上的分裂普通节点和有理开曲线，就能实现任意含空集的有限向下封闭相容模式。任意特征零扩域都不改变结论，但除有限多个素数外，约化后全部标签相容。
- **定理 1.2。** 让 n 个标签中每个真子族都相容而全体不相容，至少需删去 max(0, 2n²−7n) 个有限闭点，至多 n(2n−3) 个就够。每个不可约多项式算一个有理数域上的闭点，不是说在代数闭包上只删这么多个几何点。

**Singleton supports on rational nodal curves.** One irreducible deleted factor realizes a prescribed relation up to a positive multiple. Explicit lifted witnesses give the faces; a separate projection rules out nonfaces. The asymptotic cost counts closed points over the ground field. Research manuscript checked independently by AI, not human peer-reviewed.

## Lean 核对范围

- [ProjectionWitness.lean](ProjectionWitness.lean) · 24 个声明。整系数投影与商关系模型：从支撑和正总和提取共同极大面，反向用已给出的代表和被消去的关系构造公共商类。专门处理两侧落在相反射线的标签。没有用投影相等代替商类相等。
- [UnitCost.lean](UnitCost.lean) · 7 个声明。在每个坐标的独立向量及维数输入下，证明提升后的所有向量联合独立及成本下界。正比例归一化、仿射独立和一般秩零度定理不在该证明内。

The formal parts are the quotient witness argument and direct-sum independence with explicit inputs. They do not formalize the Picard group, geometric descent, or existence of the actual interpolation polynomials.

## 有理数复算

```sh
python3 -I -B check_nodes.py
```

[程序](check_nodes.py) · [预期结果](nodes-expected.txt)。取 n=2、3、4、5 的单纯形边界，构造共 66 个不同的首一多项式，核对 Eisenstein 条件、1,276 次精确插值和 760 次截面粘合。负例 `python3 -I -B check_nodes.py --negative-fixture` 应退出 1。This is an exact rational replay of four finite examples, not an exhaustive geometric proof.

## 复验 · Reproduction

在 Linux x86-64 使用 CPython 3.12.16 和 [Lean 4.37.1 官方发行包](https://github.com/leanprover/lean4/releases/tag/v4.37.1)。将发行包的 bin 目录放在 PATH 首位，需要 lean、leanchecker、leanexport、nanoda_bin。只依赖 Std。核对 [SHA256SUMS](SHA256SUMS) 后在本目录运行；验证程序不是运行不可信代码的沙箱。

```sh
python3 -I -B verify.py
```

正常应退出 0，并与 [expected.txt](expected.txt) 一致。单独运行负例 `python3 -I -B verify.py --negative-fixture` 应退出 1，拒绝 0 = 1。详见 [声明及版本清单](manifest.json) 和 [验证程序](verify.py)。

Linux x86-64; use the official Lean 4.37.1 tools above and Python 3.12.16. Run offline from this directory. The runner checks file pins, compiles with warnings as errors, audits the named declarations, replays them and verifies their exports with the Lean kernel and Nanoda. Only propext, Classical.choice and Quot.sound are allowed. The separate negative control must fail. AI-assisted; not human peer-reviewed. This does not certify the mathematical hypotheses outside the named formal proofs.

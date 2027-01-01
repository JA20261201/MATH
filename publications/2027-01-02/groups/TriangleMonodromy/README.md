# 三角形上的单值变换与共享系数 · Monodromy on a triangle

[论文 / Paper](TriangleMonodromy.pdf) · [TeX](TriangleMonodromy.tex) · [Lean 清单 / Manifest](manifest.json) · [SHA-256](SHA256SUMS) · [前篇 / Two generators](https://github.com/JA20261201/MATH/tree/1adc2a0b3a228eb4197cec97c6275acdd08d8335/publications/2027-01-02/groups/RestrictionProfiles)

**从两个生成元到三个，哪里失效？** 在特征 2 上，前篇用截断环上的限制余核维数辨认 Klein 四元群模的稳定类型。本篇证明：对三个或更多生成元的初等阿贝尔 2 群，即使允许所有有限维交换系数代数、所有增广平坦映射和所有正上同调次数，这些数值仍可能完全一样，而模并不稳定同构。这里只比较余核维数，并非断言限制映射本身相同。

**为什么换系数有用？** 在论文构造的模族中，矩阵的相似类决定模。只用原域上的全局类，看得见有理特征空间维数，却看不见 Jordan 块的长度。允许每个局部独立选系数，则连这点差别也会丢失。让三条直线上的测量共用同一个截断环的系数，就能在任意一个正次数下恢复全部初等因子。比如同一特征值下的 (1,3) 与 (2,2)，共享截断阶为 1 时核维数都是 2，阶为 2 时分别是 3 和 4。

**Scope.** For elementary abelian 2-groups of rank at least three in characteristic two, the original k-linear cokernel dimensions do not classify stable modules. The examples in Corollary 6.1 still agree after first extending the ground field. The recovery theorem with shared coefficients concerns the triangle family, not all modules. Numerical equality does not assert equality of maps or natural equivalence of restriction functors. The prior results on vector bundles over cycles and node ideals are credited in Section 1.

## 复验 · Replay

Tested on Linux x86-64 with CPython 3.12.16 (standard library only) and the official Lean 4.37.1 distribution. Put its `lean`, `leanchecker`, `leanexport` and `nanoda_bin` on PATH. No Mathlib or network access is needed after installation. In this directory:

```sh
sha256sum -c SHA256SUMS
python3 -I -B verify.py
python3 -I -B check_triangle.py
python3 -I -B check_cones.py
python3 -I -B check_repair.py
```

Each exits 0. Compare [Lean output](expected.txt), [triangle](triangle-expected.txt), [cones](cones-expected.txt) and [repair](repair-expected.txt). The three finite checks give the same results with Python's `-O` option.

### Lean 4.37.1 · 78 项声明 / 78 declarations

- [Cone.lean](Cone.lean) · 12 项，Lemmas 3.1–3.2：锥复形的正合性、非边界类和底层边界判据。Exactness and a bottom boundary criterion with explicit operator hypotheses; no construction of the exterior algebra.
- [Gluing.lean](Gluing.lean) · 16 项，Lemma 4.1：断环时消去过渡变换，完整闭环时化为复合变换的不动点。Endpoint relations after the geometric reduction, with operations preserved.
- [Blocks.lean](Blocks.lean) · 16 项，Corollary 6.1：两种四维构型具有相同的特征向量条件，但不存在单射线性交织映射。The coordinate argument assumes the indicated scalar laws.
- [Repair.lean](Repair.lean) · 34 项，§5 公式 (7)：线性因子上的截断系数递推及互逆映射，给定核维数求和公式后的全部重数恢复。Coefficient recurrence, power-kernel equivalence and numerical inversion. The derivation of the primary summand formula from cohomology is not formalized.

[verify.py](verify.py) checks the pinned modules, strict compilation, axiom lists (only propext, Classical.choice and Quot.sound permitted), leanchecker, export, Lean kernel and Nanoda. The [toolchain](lean-toolchain) and manifest identify the revision; use the supplied package, not an untrusted replacement. The checksum list also pins the PDF and finite replays.

### 有限复算 · Independent finite calculations

- [check_triangle.py](check_triangle.py) · F₄ 上 1,478 组配对比较，含节点、非约化及混合测试，另有 15 组四矩阵联合检验。Direct ranks of the pencil and global evaluation columns.
- [check_cones.py](check_cones.py) · F₂ 上 110 组高秩锥矩阵比较，含非线性项。Tests local homology and the bottom image; not all global evaluations.
- [check_repair.py](check_repair.py) · F₄ 上 336 组共享系数矩阵比较，恢复 84 组 Jordan 数据。The local target is not used as a free choice of source coefficients.

### 负对照 · Negative controls

Run individually. Each must exit **1**, not 0, with the respective stderr message:

```sh
python3 -I -B verify.py --negative-fixture
python3 -I -B check_triangle.py --negative-fixture
python3 -I -B check_cones.py --negative-fixture
python3 -I -B check_repair.py --negative-fixture
```

```text
EXPECTED REJECTION: Lean rejected the false theorem
EXPECTED REJECTION: equal measured defects do not force equal square ranks
EXPECTED REJECTION: ignoring nonlinear terms miscounts the omega image
EXPECTED REJECTION: first-order equality fails to persist at order two
```

**边界 / Limits.** AI 推导撰写，独立 AI 复核，未经人类同行评议。没有形式化完整的上同调比较、层的表示、节点理想约化及全文。有限验算不能取代一般证明。AI-generated, independently AI-checked, not human peer-reviewed. These are partial Lean proofs and finite checks, not a certification of the whole manuscript or of priority.

# 重要定理的 Lean 证明 · Selected formal results, release 1

**6 篇预印本，8 个模块，71 个指定声明。** 这里的 71 项包括辅助引理、定义和数据结构，不是 71 个论文主定理。每个文件只导入 Lean 标准库。下表把机器检查的内容与仍需数学论证的输入分开。

**Scope.** These are proofs of selected mathematical statements, not end-to-end formalizations of six manuscripts. The checks establish the Lean declarations under their stated hypotheses. They do not establish that every geometric or arithmetic input holds. The source and proofs are AI-assisted and have not been human peer-reviewed.

[版本与声明清单](manifest.json) · [复验程序](verify.py) · [预期结果](expected.txt) · [文件校验值](SHA256SUMS)

## 建议先读：近似关系提升

[仿射超曲面形变，§4](https://hexagonmath.org/2701.00272v1) 的关键问题是：知道若干关系在有限精度下成立，为什么就能在特殊纤维上恢复全部元素？

[RelationLifts.lean](RelationLifts.lean) 中的 `approximate_relation_lifts` 证明了引理的抽象代数版本。它先把多项式拆成首项与余项；用关系生成元消去首项，利用参数的正则性约去一次参数，再对余下阶数归纳。最后从生成元恢复推出整个特殊代数的满射性。证明对任意自然数精度成立，不要求把“每一步都能消去”作为假设。

输入是环与同态运算、核的生成条件、正则参数、关系的近似提升、实际恢复式和特殊代数的生成条件。多项式用有限表达式表示。一般多项式环与这套数据的自动对接、几何上恢复式的存在、正规性及整座单生成塔的构造不在这个证明内。`bounded_degree_termination` 只核验给定严格增长与上界后的终止推理。

## 逐项对照 · Proof map

| 稿件与入口 | 已写成 Lean 的内容 | 尚未写成 Lean 的关键部分 |
| --- | --- | --- |
| [极化行列式证书](https://hexagonmath.org/2701.00268v1) §2、§5 · [Certificates](Certificates.lean) | 给定谱秩表、其他模式的存活见证和好素点的可用性，证明必需模式、每种必需模式各选一点的充分性，以及精确最小值 k+1。另证整数进位、能量和秩间距引理。 | Hecke 特征的构造、谱表的算术实现、Hodge 过滤、晶体比较和密度。 |
| [有限覆盖分离](https://hexagonmath.org/2701.00270v1) §2 · [SylowAlignment](SylowAlignment.lean) | 从不变余集构造平均代表，在明确的转移恒等式与互素输入下同时提升局部类，证明跨素数映射消失和联合零检测。 | 群上同调转移公式本身、环路像、Postnikov 塔的拓扑构造与收敛。 |
| [有限覆盖分离](https://hexagonmath.org/2701.00270v1) §4 · [Vanishing](Vanishing.lean) | 证明消失集合的封闭性、商关系、商上的运算与作用、逐点评价单射、等变分离元充要条件及收缩保持分离性。 | 相交性质是几何输入，等变分裂作为输入使用。没有完整的线性表示结构、Chern 类、弱 Lefschetz、维数界或子丛下降。 |
| [有限覆盖分离](https://hexagonmath.org/2701.00270v1) §4.1 · [Weights](Weights.lean) | 一般带权覆盖问题的下界与达到，允许覆盖重叠；在给定足够多互异奇素数的区间供给下证明和与最大值之比无界。 | 素数供给、表示论维数下界、几何和拓扑最小秩与算术优化之间的联系。 |
| [固定素数平方判据](https://hexagonmath.org/2701.00271v1) §4 · [SquareTest](SquareTest.lean) | 图子空间稳定与算子交换的双向等价，以及嵌入任意 m≥2 次幂的论证。给定高度与平面下降、群结构等桥梁，推出平方与全体正整数次幂之间的等价。 | 算子集合不等于代数群的完整形式化。高度有限性与平面下降之间的桥梁、上同调、李理论与特征排除仍是外部输入。 |
| [有限欧拉极点](https://hexagonmath.org/2701.00273v1) §5 · [PoleRecovery](PoleRecovery.lean) | 两个不可公度周期的序列至多相交一次。对任意有限组其他序列，证明越过某个界限后两个方向都能恢复目标贡献，并证明唯一性。 | 实际周期的不可公度性、其他贡献的有限性、极点阶数可加及解析无消去，以及weight–monodromy 猜想的几何输入。 |
| [几何单值群的图判据](https://hexagonmath.org/2612.13376v1) · [GraphBits](GraphBits.lean) | 实位奇偶约束的可解性等价于系数域次数为偶数或奇重边不连通两端。证明任意长路径、真子族和重复边恢复。 | 每条边输入的是合计后的重数，不会自动合并重复记录。相容系的构造、端点的内在识别、Brauer 互反律及有理模型的几何实现未形式化。 |

## 版本与复验 · Reproduction

论文对应关系固定到 Hexagon v1 投稿源包。清单的 `tex_sha256` 指包内 TeX 文件，而不是 ZIP 本身。另列同题论文的 [certXiv 对照及 Python 验算](https://github.com/JA20261201/MATH/blob/48a31a6f30e2b5e444ef7272c8c099a8084051cc/publications/2027-01-01/README.md#版本对照--edition-links)。本包不更改任何平台的稿件、评分或认证等级。

实测环境：Linux x86-64，Python 3.12.16，[Lean 4.37.1 官方发布版](https://github.com/leanprover/lean4/releases/tag/v4.37.1)。使用 Linux 发行包中的工具，把其 `bin` 放在 PATH 首位。无需 Mathlib。复验时不联网。

```sh
python3 -I -B verify.py
```

如只想查看单项推理，可在本目录运行：

```sh
lean -DwarningAsError=true RelationLifts.lean
```

完整复验会把 8 个模块逐个放入临时目录，先编译并检查指定声明使用的公理，再由 Lean 重放证明、导出声明及其依赖，最后由 Lean 内核和另一套检查器 Nanoda 分别检查导出内容。需要 `lean`、`leanchecker`、`leanexport` 和 `nanoda_bin` 来自同一份官方发行包。正常返回 0。另行运行 `python3 -I -B verify.py --negative-fixture` 会故意尝试证明 0 = 1，预期被拒绝并返回 1。

Lean 输出的 `#print axioms` 只列出底层公理，**不会替你检查数学命题中的显式假设是否已在几何对象上成立**。阅读每项定理的参数与结论同样重要。

## What an independent reader can check

The eight files are self-contained and import only Std. From this directory run `python3 -I -B verify.py` with the **actual release bin directory** first on PATH, not a mixture of compiler versions or proxy launchers. The four executables are `lean`, `leanchecker`, `leanexport` and `nanoda_bin`. The tested Linux x86-64 archive `lean-4.37.1-linux.tar.zst` had SHA-256 `dd354d8f12414de3ca9c53290c70c38f4272bd6d6c9b659da24fd3438873bea1`. No binaries are bundled.

1. The runner checks the set of source files and hashes against the pinned manifest. It compiles each module in a fresh directory, treats warnings as errors and checks the axiom reports against the fully qualified target list.
2. Lean's own `leanchecker` replays the compiled declarations. The named targets and dependencies are exported and checked against the manifest. The Lean kernel replays the exports. **Nanoda**, a separate checker implementation, also checks them. Both paths rely on the exported definitions being the intended statements; neither checks correspondence to prose.
3. The only permitted axioms are `propext`, `Classical.choice` and `Quot.sound`. Not every target requires all three. No `sorry` or custom axioms are accepted. The manifest is a version pin, not a sandbox; use a trusted copy of the code.
4. Compare output to [expected.txt](expected.txt). A negative control, `python3 -I -B verify.py --negative-fixture`, must return **1** and report `EXPECTED REJECTION: Lean rejected the false theorem`. This deliberately asks Lean to prove that zero equals one.

The manifest gives each paper's **source URL and hash of the TeX member inside its ZIP**, not the archive hash. The runner does not download the articles. In the printed lists and exports, a declaration can be an auxiliary definition or lemma; the target count is not a count of independent discoveries.

### Entry points and boundaries

- **RelationLifts.approximate_relation_lifts**: the finite elimination and surjectivity lemma in explicit algebraic data. Recovery identities, kernel generators, regularity of the parameter and generation of the special algebra are inputs; the affine deformation theorem is not formalized.
- **Certificates.exact_minimum_from_tables**: the minimum is exactly k+1 given the two survivor tables, other-sector witnesses and availability of places. No construction of a compatible system is claimed.
- **SylowAlignment.simultaneousPrimeAlignment**: invariant cosets and compatible restriction/transfer data give simultaneous lifts. The topological tower and the cohomology identities are external.
- **Vanishing.Evaluation.separator_iff**: works with an evaluation model, an intersection hypothesis and an equivariant lift. It does not prove the geometric intersection theorem or vector-bundle descent.
- **Weights.exact_cover_minimum** and **Weights.unbounded_prime_ratio**: the combinatorial minimum and the implication from a dyadic supply of distinct odd primes. The geometric comparison, representation bounds and prime supply are not proved here.
- **SquareTest.graph_power_stable_iff_commutes** and **SquareTest.square_criterion**: the invariant-graph argument is proved. The second statement requires the height-to-plane equivalence and structural inputs concerning operators; it is not the arithmetic theorem in isolation.
- **PoleRecovery.eventual_recovery**: finite exceptional sets and eventual equality under the additive decomposition and period hypotheses. No analytic noncancellation or weight–monodromy result is claimed.
- **GraphBits.odd_edge_bit_iff**: coherence and parity on a graph with one record per edge and its total multiplicity. It does not construct monodromy representations or prove the arithmetic-to-bit correspondence.

# 从局部同伦不动点恢复整体：两条判据
## Normalizer descent for homotopy fixed points and two-dimensional tests for finite groups

[10 页手稿 / Paper](NormalizerDescent.pdf) · [TeX](NormalizerDescent.tex) · [校验值](SHA256SUMS)

设 G 是非平凡有限群，给定一个非空的有限子群列表，各项均非平凡。每项只保留在正规化子作用下不变的路径分支。问题是：对**任意单连通空间及其 G 作用**，这些局部信息能推出什么？

- **完整恢复（定理 1.1）。** 每组局部选择都唯一对应一个整体分支，当且仅当各子群的阶两两互素、乘积等于群阶，而且每一项的不同共轭子群只交于单位元。也可以只检验由 G 构造的一个有限系数模的二次上同调。
- **仅保证存在（定理 1.2）。** 不指定整体解必须匹配哪个局部分支。对每个整除群阶的素数 p，列表中须有一项包含一个 Sylow p 子群，且该项的不同共轭子群的交的阶不被 p 整除。不同素数可以选不同的项。
- **有限反例。** 两个问题都可以用有限单连通二维复形来检验。若每个素数只列一个相应的 Sylow 子群，两条判据重合。S₃ 通过；S₄ 不通过，因为不同的 Sylow 2 子群会在同一个二阶子群上给出冲突的选择。

[前一篇预印本](https://hexagonmath.org/2701.00270v1)和[后续手稿](https://github.com/JA20261201/MATH/blob/405068e2f75629156771bb1bc98f5283e0ac953e/publications/2027-01-01/geometry/FusionCompatibleSeparators.tex)讨论的是在各有限层匹配。这一次要求完整路径分支匹配。第 8 节举例说明：两个不同分支可能在**每一层**都无法区分。因此证明要同时选择可延伸、彼此相容的路径类，不能只对逐层分支集合取逆极限。

The claims concern the restriction map on components, **not** an equivalence of spaces. The existence test allows redundant labels. No finite-generation assumption on homotopy groups is used. Section 8 qualifies an inverse-limit argument, not the restriction conclusion of the cited paper. The manuscript credits the earlier transfer, averaging, completed fixed-set and stagewise assembly arguments. AI-generated research with independent AI checks, not human peer-reviewed. No priority claim.

## 复验范围 / What is checked

- [PathTowers.lean](PathTowers.lean) · Lemmas 5.1–5.2. The 94 targets cover finite averaging, splitting an extension, and compatible choices using the images of full threads. `C325.Bridge.compatible`, `fixedThread` and `fixedClassesRectified` discharge the two one-step averaging hypotheses of the intermediate abstract tower results. They take a translation-permuted list and Bézout data, bounded abelian transition kernels, extension or torsor data with the indicated initial conditions, and for rectification, a representative repair law. No surjectivity assumption is made on all original transition maps. It is the **classes** that are fixed, not necessarily the paths.
- [Incidence.lean](Incidence.lean) · Lemma 3.2 and §2. The 40 targets include the contributing orbit bijection, the free normalizer quotient action, the intersection criterion given prime-order subgroup supply, and the contradiction for incompatible restriction data. Cauchy's theorem, Shapiro's lemma and the topological origin of the data are not formalized.
- [check.py](check.py) · §§2–3. Exact finite controls on S₃, C₄, A₄, S₄ and S₃ × C₅. All ordered lists of one or two nontrivial subgroups including repetitions, plus triples for S₃ × C₅: 2,459 lists. There are 517 subgroup/prime-order incidence checks and 6,375 list/prime tests. Of the lists, 75 pass the arithmetic test, 45 pass it together with TI, and 809 satisfy the existence criterion. The program also enumerates equivariant Sylow vertex assignments constant across overlaps and checks the smaller S₄ join. These are residue, orbit, assignment and fixed-vertex calculations, not computations of homotopy fixed points.

两份 Lean 文件合计 134 项核查目标，含定义及 98 条定理。未把完成化、局部化、一般上同调、几何层与代数模型的对应或全文形式化。有限枚举不代替一般证明。

## 复验命令 / Reproduction

Use Linux x86-64, CPython 3.12 (tested 3.12.16; standard library only), and the official [Lean 4.37.1](https://github.com/leanprover/lean4/releases/tag/v4.37.1) Linux bin directory on PATH including lean, leanchecker, leanexport and nanoda_bin. Run in this directory with the reviewed files. No Mathlib or downloads needed. The runner is not a sandbox for arbitrary Lean programs.

```sh
sha256sum -c SHA256SUMS
python3 -I -B verify.py > lean-run.txt && diff -u expected.txt lean-run.txt
python3 -I -B check.py > run.txt && diff -u incidence-expected.txt run.txt
python3 -I -B -O check.py > opt.txt && diff -u incidence-expected.txt opt.txt
```

[版本](lean-toolchain) · [清单](manifest.json) · [验证器](verify.py) · [Lean 预期输出](expected.txt) · [有限复算预期输出](incidence-expected.txt)

The manifest pins Lean hashes, TeX version and anchor labels. The runner checks module hashes, strict compilation, axiom lists, leanchecker, export and kernel replay, and Nanoda. Only propext, Classical.choice and Quot.sound are allowed. Use SHA256SUMS for the paper and all remaining files.

负对照 / Negative controls: run separately. Both must exit **1** with the indicated error.

```sh
python3 -I -B verify.py --negative-fixture
# EXPECTED REJECTION: Lean rejected the false theorem
python3 -I -B check.py --negative-control
# FAIL: S3 |H|=3 |L|=3: normalizer descent: slots=2, conjugates=1
```

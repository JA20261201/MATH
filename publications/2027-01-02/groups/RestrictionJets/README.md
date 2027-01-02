# 限制算子的高阶信息：对象、映射与周期连接映射
## Jets of restrictions detected by objects, maps and periodic connecting morphisms

[六页手稿 / Paper](RestrictionJets.pdf) · [TeX](RestrictionJets.tex) · [文件校验 / Checksums](SHA256SUMS)

在特征 2 的初等阿贝尔 2 群上，固定一个非零方向。用模的上同调在该方向的局部投射维数限制检验范围。判据说的是在整个指定范围内，哪些限制算子会给出相同的观测结果。

- 局部界为 t 时，比较同调维数能确定主理想到第 max(1,t) 阶。从平凡模出发的映射秩给出相同判据。
- 把箭头反过来，考察指向平凡模的映射秩，就能确定主理想到第 t+1 阶。这已经足以判定同调函子是否自然同构。源和目标的界分别为 t、s 时，全部映射秩对应的阶数是 max(t+1,s)。
- 若还固定周期为一的同一套识别，保留短正合列的连接映射，就能确定算子本身到第 t+1 阶。不是说所有参数下都能多区分一阶：当群的秩太低时，高阶差异不存在。

The elementary asymmetric example uses a projection from a five-dimensional module with local bound one. For the two operators in §4, **every** object of that class has the same homology dimension under the two tests, yet this projection has induced ranks zero and one. See §5 for the change under a simultaneous bound on the transpose dual. The [preceding filtered model](https://github.com/JA20261201/MATH/tree/fdaa12f212fec74a8589eb56e4eb9f6d729470b6/publications/2027-01-02/groups/MaximalLocus) is reproved here in the form needed over a field.

AI-generated research, independently checked by AI, not human peer-reviewed. No priority or complete formalization claim. 数学证明、写作与复验材料由 AI 生成并经独立 AI 复核，未经人类同行评议。

### 复验 / Reproduction

Run in this directory on Linux with CPython 3.12 (tested: 3.12.16), standard library only. Put the official [Lean 4.37.1](https://github.com/leanprover/lean4/releases/tag/v4.37.1) Linux bin directory on PATH, including lean, leanchecker, leanexport and nanoda_bin. No Mathlib or downloads during replay. Use the reviewed files together; the runner is not a sandbox.

```sh
sha256sum -c SHA256SUMS
python3 -I -B verify.py > lean-run.txt && diff -u expected.txt lean-run.txt
python3 -I -B check.py > matrix-run.txt && diff -u jets-expected.txt matrix-run.txt
python3 -I -B -O check.py > opt-run.txt && diff -u jets-expected.txt opt-run.txt
```

[Lean runner](verify.py) · [Release](lean-toolchain) · [Manifest](manifest.json) · [Lean output](expected.txt) · [Finite checks](check.py) · [Finite output](jets-expected.txt)

The manifest records the exact TeX digest and source labels. The runner checks Lean file hashes, strict compilation, axiom lists, module replay, export targets, kernel replay and Nanoda. Use SHA256SUMS for the paper and remaining files. The 62 declared targets include definitions, not 62 independent theorems.

- [Compression.lean](Compression.lean) · Lemma 2.2 and §3: for filtered square-zero additive operators in characteristic two, compress cycles to filtration t and relations to t+1. Agreement through t+1 yields mutually inverse additive maps on homology, natural for common filtered chain maps. The page-two vanishing criterion is supplied in its representative form: above t, an element with differential dropping at least two steps can be reduced modulo a boundary from one step higher. 从给定的逐层消去条件出发，未在 Lean 中构造谱序列或证明 Tor 与该条件的对应。
- [Witness.lean](Witness.lean) · §4: recursive squarefree multiplication and induced functions on the cycle quotients. It proves the projection is zero versus surjective, and the socle inclusion is injective versus zero. Inputs include the indicated scalar identities, surjectivity of multiplication by the nonzero scalar, and the extra generator action. 形式化的是给定算子和标量条件下的两个分离例，不包括一般坐标变换、模的局部投射维数计算、严格周期和对偶推论。

The Python calculation enumerates all 2,048 operators with linear part T1 for the rank-four group over F₂ (rank four refers to the group, not the matrices). It compares truncated principal ideals by elimination and computes matrices on 26 regular active quotients B and 22 one-dimensional extensions M as in §4, allowing nonlinear choices for the action of T1. There are 16 normal forms up to units. Among their 120 distinct unordered pairs at t = 1, **112** agree on the chosen dimension tests but disagree on projection ranks. It also checks joint rank profiles for 16 source/target bound pairs. These are finite tests, not a proof that all modules or maps behave this way. No Tor, connecting-map or dual-bound computation is claimed.

负对照 / Negative controls: run each separately. Each must exit **1** with the indicated error, not merely fail.

```sh
python3 -I -B verify.py --negative-fixture
# EXPECTED REJECTION: Lean rejected the false theorem
python3 -I -B check.py --negative-fixture
# EXPECTED REJECTION: equal dimensions do not force equal map ranks
```

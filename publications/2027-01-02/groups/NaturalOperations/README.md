# 非线性限制之间的自然变换
## Natural operations between nonlinear restrictions on a homologically bounded test category

[六页手稿 / Paper](NaturalOperations.pdf) · [TeX](NaturalOperations.tex) · [文件校验 / Checksums](SHA256SUMS)

[前一篇](https://github.com/JA20261201/MATH/tree/6038cbe5b53f53eb022ecb4b0a4f4eea95fb8349/publications/2027-01-02/groups/RestrictionJets)问两个同调函子何时自然同构。这一篇计算它们之间的**全部自然变换**，包括不可逆的变换，并给出复合规则。

对特征 2 的初等阿贝尔 2 群，固定一个方向，用上同调模在该处的局部投射维数上界 t 限定检验对象。两个限制写成 T+h 和 T+j，g=h+j，𝔪 为其余变量生成的理想。

- 只需在截断点模 W、它的关系模 I 和平凡模 k 上检验第 3 节列出的箭头。这个有限图上的每个相容变换都唯一扩展到整个指定子范畴。
- 变换由多项式 w 表示，要求 gw 属于 𝔪 的 t+2 次方，再模掉 𝔪 的 t+1 次方与 g 生成的理想之和。复合就是代表元相乘。只在 W 里检验 gw=0 会漏掉一阶条件。
- 当允许群的秩增长时，即便最低次项固定为同一个二次单项式，变换也可能连续扩展很多层后才第一次失败。

This is a classification on the full subcategory with a local projective-dimension bound, not a tensor statement. Ordinary stable Yoneda already handles the unrestricted endpoint. The paper treats the intermediate cutoffs, a finite detecting diagram, composition and extension obstructions. AI-generated research, independently checked by AI; not human peer-reviewed. No priority or full formalization claim. 数学论证、写作和复验材料由 AI 生成并经独立 AI 复核，未经人类同行评议。

### 复验 / Reproduction

Run in this directory on Linux with CPython 3.12 (tested: 3.12.16), standard library only. Put the official [Lean 4.37.1](https://github.com/leanprover/lean4/releases/tag/v4.37.1) Linux bin directory on PATH, including lean, leanchecker, leanexport and nanoda_bin. No Mathlib or downloads during replay. Use the reviewed files together; the runner is not a sandbox.

```sh
sha256sum -c SHA256SUMS
python3 -I -B verify.py > lean-run.txt && diff -u expected.txt lean-run.txt
python3 -I -B check.py > matrix-run.txt && diff -u ops-expected.txt matrix-run.txt
python3 -I -B -O check.py > opt-run.txt && diff -u ops-expected.txt opt-run.txt
```

[Lean runner](verify.py) · [Release](lean-toolchain) · [Manifest](manifest.json) · [Lean output](expected.txt) · [Finite checks](check.py) · [Finite output](ops-expected.txt)

The manifest records the exact TeX digest and source labels. The runner checks Lean file hashes, strict compilation, axiom lists, module replay, export targets, kernel replay and Nanoda. Use SHA256SUMS for the paper and remaining files. The 76 declared targets include definitions, not 76 independent theorems.

- [Operations.lean](Operations.lean) · Proposition 2.2: the filtered descent argument. Under the representative form of page-two vanishing, filtered additive operators intertwining the differentials through filtration t+1 induce maps on homology. Checks include naturality for the given coefficient maps, sums, composition, identity and a low-filtration homotopy criterion. The first 31 targets come from the earlier Compression.lean; 32 are new. 这里形式化的是加法层面的推理，未在 Lean 中构造具体 Koszul 复形、证明 Tor 对应或域上的线性。
- [Detection.lean](Detection.lean) · §3: 13 targets. The abstract argument proves injectivity given the spanning arrows, necessity given coefficient probes, and descent, classification and composition under the corresponding representative hypotheses. 未形式化具体自由分解、检测箭头的构造、系数公式及其与乘法的对应。两份文件是条件性证明，不是定理 1.1 全文的端到端形式化。

[check.py](check.py) solves the naturality equations directly over the binary field for n=3 (group rank four), t=0,1,2,3, and all 256 ordered label pairs per bound. It compares the possible values at 1 with a separate enumeration of polynomial representatives. The projected values agree in all 1,024 cases. Dropping the coefficient arrows enlarges the image in 464 cases. This finite calculation does not prove extension to the full subcategory, Tor membership or the general formula. The negative test compares the first strict case against the weakened prediction; its counts are cardinalities, not dimensions.

负对照 / Negative controls: run each separately. Each must exit **1** with the indicated error, not merely fail.

```sh
python3 -I -B verify.py --negative-fixture
# EXPECTED REJECTION: Lean rejected the false theorem
python3 -I -B check.py --negative-fixture
# EXPECTED REJECTION: t=1 h=0x00 j=0x08 observed=8 weakened=16
```

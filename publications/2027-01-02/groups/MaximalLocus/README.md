# 非线性限制：同调层下降与滤过标准形
## Nonlinear restrictions in characteristic two

[六页研究稿 / Paper](MaximalLocus.pdf) · [TeX](MaximalLocus.tex) · [文件校验 / Checksums](SHA256SUMS)

固定初等阿贝尔 2 群和特征 2 的有限维模。把限制算子中的高次项去掉，哪些信息不变？

- 先在整个参数空间上取同调层，结果只取决于线性部分。这说的是核模掉像，不是分别断言核、像、余核这些层都能下降。
- 先选参数再取同调，则未必如此。在几何最大秩开集上，任意交换系数代数上的全部正次数限制映射都能用同一个模型描述。对域值检验，合并所有正次数后的像张成整个目标，当且仅当方向达到最大秩。
- 开集外，两个线性部分相同的平坦检验甚至能有不同的同调维数。把非线性单项式换成相应的外代数收缩，就能看出差异出现在哪一页。随群的秩增大，首次差异可推迟至任意指定的第 r 页（r ≥ 2）。

The universal **homology quotient** descends to linear directions. This does not identify the homologies of all specialized operators: the obstruction is encoded by a filtered model with higher contractions. See §1 for the distinction from prior Jordan-rank and bundle results. AI-generated research, independently checked by AI, not human peer-reviewed. No claim of priority or full formalization. 数学论证、写作及复算材料由 AI 生成，并经独立 AI 检查，未经人类同行评议，不主张已确认首创。

### 复验 / Reproduction

Run in this directory on Linux with CPython 3.12 (tested: 3.12.16), standard library only. Put the official [Lean 4.37.1](https://github.com/leanprover/lean4/releases/tag/v4.37.1) Linux bin directory on PATH, including lean, leanchecker, leanexport and nanoda_bin. No Mathlib or downloads during replay. Use the reviewed files together; the runner is not a sandbox.

```sh
sha256sum -c SHA256SUMS
python3 -I -B verify.py > lean-run.txt && diff -u expected.txt lean-run.txt
python3 -I -B check.py > matrix-run.txt && diff -u locus-expected.txt matrix-run.txt
python3 -I -B -O check.py > opt-run.txt && diff -u locus-expected.txt opt-run.txt
```

[Lean runner](verify.py) · [Release](lean-toolchain) · [Manifest](manifest.json) · [Lean output](expected.txt) · [Finite checks](check.py) · [Finite output](locus-expected.txt)

The manifest records the exact TeX digest and source labels. The runner checks Lean file hashes, strict compilation, axiom lists, module replay, export targets, kernel replay and Nanoda. Use SHA256SUMS for the paper and remaining files. The 33 declared targets include definitions, not 33 independent theorems.

- [Homotopy.lean](Homotopy.lean) · §2: the derivative rule, commutation and an explicit finite augmentation error imply equality on cycles modulo boundaries after quotient. 不假设微分求导能下降到商。
- [Quotient.lean](Quotient.lean) · Lemma 3.1: cycle lifting and the kernel formula for arbitrarily many successive quotients. Inputs include termwise exactness, injectivity on terms, operator comparison on cycles and regularity on the successive quotients of initial homology. 按链级条件推导，不把长正合列当作结论输入。
- [Gauge.lean](Gauge.lean) · Theorem 4.1: one conjugation and finite iteration as filtered additive chain isomorphisms. Inputs include the scaled derivative identity, commutation, square-zero contraction product, filtration drop and the list of valid moves. 未形式化具体算子的构造、消元次序、层下降、谱序列、最大秩判据或全文证明。

The finite checks use zero-based variable indices. For the square of the augmentation ideal of the rank-four group algebra and its transpose dual they compute full degree-one and degree-two cycle bases. For all 15 nonzero binary directions and all 240 unimodular dual-number directions over the binary field, they compare the joint images modulo boundaries of four evaluations (linear, two lifts of one perturbation, another perturbation). This tests 510 graphs and 4,017,015 pairing entries, not all nonlinear parameters or all modules. In §5 they directly check homology dimensions and 120 folded lift residuals with v = 1 for r = 2 through 5, not an implementation of the whole spectral sequence.

负对照 / Negative controls: run each separately. Each must exit **1** with the indicated error, not merely fail.

```sh
python3 -I -B verify.py --negative-fixture
# EXPECTED REJECTION: Lean rejected the false theorem
python3 -I -B check.py --negative-fixture
# EXPECTED REJECTION: off-locus dimensions differ
```

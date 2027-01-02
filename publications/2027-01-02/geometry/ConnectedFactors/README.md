# 连通和分解：哪些因子能唯一恢复？
## Connected factors of local Gorenstein algebras

[10 页手稿 / Paper](ConnectedFactors.pdf) · [TeX](ConnectedFactors.tex) · [校验值](SHA256SUMS)

把几个局部 Gorenstein 环的底层一维理想（socle）按指定生成元粘在一起，能从结果倒推出原来的因子吗？答案取决于是否固定系数域，也取决于二次因子。

- **固定系数域，剩余域也是这个域（§§1–6）。** 不必假设分次。一个三线性型的最细分块给出 socle 次数至少 3 的不可分解因子数。没有二次因子时，这些因子也唯一到同构与排列。二次部分在特征 2 也能分出，但不能一概对角化。若其配对非交错，改变它的嵌入，剩下的高次因子甚至可以有无穷多个同构类型（定理 5.1，任意无限特征 2 域）。
- **一般局部环（§7）。** 定理 7.1 给出同一个环分成三个或两个不可分解因子的例子。粘合前两个纤维积的长度不同，所以换一个同构也不能提升。定理 7.2 保持因子数不变，因子仍可不同构。定理 7.3 在奇素数剩余特征下重新分配整数 p 的分量，即使每个因子的 socle 次数任意高，也可得到不同的因子列表。

The manuscript addresses the existence question after Iarrobino–Macias Marques, Example 2.14, and gives negative examples for Ananthnarayan–Celikbas–Laxmi–Yang, Questions 5.2 and 5.9. The results on general local rings do not contradict graded uniqueness. Prior work on reconstruction, orthogonal matching modulo the socle and trilinear block uniqueness is credited in §§1–3. The high-factor count in §1 is asserted in the fixed-field category. In §7 the redistribution theorem gives a sufficient condition, not a classification of all local rings.

AI-generated research, independently AI-checked, not human peer-reviewed. No priority claim. 以下是部分形式化和有限实例复算，不是全文形式化或人类同行评议。

### 复验 / Reproduction

Use Linux, CPython 3.12 (tested 3.12.16, standard library only) and the official [Lean 4.37.1](https://github.com/leanprover/lean4/releases/tag/v4.37.1) Linux bin directory on PATH with lean, leanchecker, leanexport and nanoda_bin. No Mathlib or downloads during replay. Run from this directory with the reviewed files; the runner is not a sandbox.

```sh
sha256sum -c SHA256SUMS
python3 -I -B verify.py > lean-run.txt && diff -u expected.txt lean-run.txt
python3 -I -B check.py > small-run.txt && diff -u small-expected.txt small-run.txt
python3 -I -B check_high.py > high-run.txt && diff -u high-expected.txt high-run.txt
```

[Lean runner](verify.py) · [Release](lean-toolchain) · [Manifest](manifest.json) · [Lean output](expected.txt) · [Small examples](small-expected.txt) · [Odd-prime examples](high-expected.txt)

The manifest pins the Lean modules and identifies their TeX version and labels. Use SHA256SUMS for all files including the paper. The runner checks module hashes, strict compilation, axiom lists, module replay, target exports, kernel replay and Nanoda. Its **160 targets include definitions**, not 160 separate theorems.

- [Peeling.lean](Peeling.lean) · Proposition 2.1 and §4. Orthogonal projection, the two socles and the multiplicative change of complement. Inputs include the double-annihilator property, a lift, separation on the socle, representability on the lift and, for the transfer, a half-form operator. 未形式化这些输入的一般存在性。
- [Cubic.lean](Cubic.lean) · Proposition 3.1. Product localization, mixed vanishing and orthogonality of sums of products, given the quotient and pairing identities. 从分块到完整提升的线性代数仍是书面证明。
- [Compression.lean](Compression.lean) · Proposition 3.2. Compression, matching and preservation of both forms for abstract projections with separation and an isotropic trilinear radical. 代数与投影的对应及含 socle 的重构未完整形式化。
- [MixedGram.lean](MixedGram.lean) · Equation (4), Theorem 7.1. Four-element field, basis change, Gram matrix and nondegeneracy. 不包括从环到该矩阵的推导。
- [Tangent.lean](Tangent.lean) · Theorem 7.2. Binary exterior product and the two square counts. 两种环的坐标表示由正文给出。
- [High.lean](High.lean) · Theorem 7.3. The two-factor perturbation identities from a specified product table. 不是任意因子数的形式化。

[check.py](check.py) checks 8 line and 64 alternating-plane lifts over the binary field, the example tensor of Theorem 5.1 including its five projective contraction ranks over the four-element field, and the explicit quotient arithmetic in Theorems 7.1 and 7.2. The output calls the second radical in Theorem 7.1 H (N in the paper). [check_high.py](check_high.py) checks two-factor maps on radical element–generator pairs and independent tangent pairs at (p,d) = (3,3), (3,4), (5,3); the characteristic comparison is between the original and changed factors. Both scripts also give identical results with Python -O. Neither checks the general moduli argument, the exclusion of all degree-one inputs, or arbitrary-r redistribution.

负对照 / Negative controls: run each separately. Each must exit **1** with the indicated error.

```sh
python3 -I -B verify.py --negative-fixture
# EXPECTED REJECTION: Lean rejected the false theorem
python3 -I -B check.py --negative-control
# FAIL: proposed generators miss the orthogonal core
python3 -I -B check_high.py --negative-control
# FAIL: nonzero mixed product h1*h2
```

# 连通和分解：整数 p 能让多少组不同因子产生同一个环？
## The integer prime in connected sums: sharp bounds for high Gorenstein factors

[10 页手稿](PrimeShears.pdf) · [TeX](PrimeShears.tex) · [前篇](https://github.com/JA20261201/MATH/tree/8b9c28ae6cf4db8df7748a9056ba27a76751971d/publications/2027-01-02/geometry/ConnectedFactors) · [复验清单](manifest.json) · [散列](SHA256SUMS)

前篇给了不唯一的反例。这次问：**既然不能总把原来的因子找回来，最坏有多少种可能？** 可以找回的是每个高次因子在公共 socle 取商后的平方部分。歧义来自整数 p 在这些因子间的分配，而不是因子的排列。

### 主要结果

设交换 Artin Gorenstein 局部环的剩余域是素域 Fₚ。假设有一种分解，其不可分解因子的 socle 次数都至少为 3。只计 socle 次数至少为 2 的因子，但判定不可分解时也检查长度为 2 的输入。忽略排列，不忽略同种因子的重数。

- 每个因子取极大理想 I。若整数 p 在切空间 I/I² 里非零，称它为活跃因子。活跃因子个数记为 a，其余因子的切空间维数之和记为 e₀。**因子数、匹配以后的切空间维数和活跃性都不变。**
- a=0 时只有一种因子列表。a>0 时，二元域上最多 2^e₀ 种；奇素数时最多 p^(e₀+a−1) 种。这是给定参数的上界，不是每个环的实际列表数。
- 两个上界都能达到。给定 a≥1 和每个非活跃因子的任意正切空间维数，活跃因子的切空间维数取 2 即可构造达到上界的环。各因子的 socle 次数还能任意高。例如在三元域上，两个活跃因子加一个切空间维数为 3 的非活跃因子，可有 81 组不同的因子。
- 第 6 节另给出指定同构何时能提升到粘合前的纤维积。即使两个分解在粘合后的环里给出相同的理想，指定的恒等映射仍可能无法提升，而改换同构后可以。

The upper bound counts orbits of the explicit shears on orthogonal graph splittings exactly. The passage to unital factor lists gives an **upper bound**, sharp across the stated families. The proof distinguishes specified from modified lifts. The projection argument builds on earlier decomposition methods, in particular Bordemann; the paper credits prior work and makes no priority claim. It is not a classification for arbitrary residue fields or general sums with quadratic components.

### 验证范围 · Verification boundary

| 文件 | 覆盖 | 仍作为输入或未覆盖 |
| --- | --- | --- |
| [Matching.lean](Matching.lean) | 定理 2.3 的投影匹配，有限情形的 Fitting 二分，平方部分、图位移与正交关系 | 输入有限枚举、投影满足的代数律与本原性。图部分还用到 socle 包含在平方内及提升配对的性质。未从原环不可分解性推出全部条件。 |
| [Shear.lean](Shear.lean) | 定理 3.1 中 p 杀掉修正项的提升，根基上的剪切自同构、图平移与含幺延拓 | 输入切空间和配对资料、斜对称及消去条件、加法截面和整数加根基的坐标规律。没有形式化补齐对角块、轨道计数或锐性。 |
| [Lift.lean](Lift.lean) | 定理 6.1 中根基提升的唯一修正项、双射及乘法相容，活跃与非活跃两种提升检验 | 输入基准根基同构、粘合核与平方关系、切空间投影，活跃方向给定归一化泛函和数乘资料。未形式化从纤维积识别各因子或修改同构的完整判据。 |

共 133 项检查目标，含定义，不是 133 个独立定理。**第 4、5 节的一般锐性构造是书面证明**，包括多个变量的进位、同构不变量与吸收 socle 位移。下列程序只复算有限实例。

- [check.py](check.py)：以整数进位和环乘法直接检验两两正交、p 的投影与因子参数。6 个模型共 4,280 个相容图标签、56,908 次生成元替换。检查的不是所有可能的环同构。非活跃例子使用二元域、q=4、n=14。
- [digits.py](digits.py)：对第 5 节的三个截断多项式环模型，直接二项展开并按整数关系进位。遍历 21 组标签、51 次最高次位移和 160 次额外非线性替换。检验最高次的可变性及指定替换保持次高次标签，不穷尽任意变量替换。

AI-generated, independently AI-checked, not human peer-reviewed. The Lean files prove selected implications under explicit data, not a full formalization. Python checks are finite controls only.

### 复验 · Reproduce

Linux x86-64，CPython 3.12.16 标准库。[Lean 4.37.1 官方发行版](https://github.com/leanprover/lean4/releases/tag/v4.37.1) 的 bin 放在 PATH 首位，需 lean、leanchecker、leanexport 和 nanoda_bin。只导入 Std，不需 Mathlib。在本目录执行：

```sh
sha256sum -c SHA256SUMS
python3 -I -B verify.py > lean.log && diff -u expected.txt lean.log
python3 -I -B check.py > graphs.log && diff -u graphs-expected.txt graphs.log
python3 -I -B digits.py > digits.log && diff -u digits-expected.txt digits.log
```

[版本](lean-toolchain) · [验证器](verify.py) · [Lean 输出](expected.txt) · [图分解输出](graphs-expected.txt) · [进位输出](digits-expected.txt)

The manifest pins Lean modules to this exact TeX version and theorem labels. Check the packet hashes separately. The runner checks strict compilation, dependencies on axioms, module and export replay and Nanoda. Only propext, Classical.choice and Quot.sound are permitted. Use the reviewed packet, not untrusted Lean code. Both mathematical Python controls give identical output with -O.

以下负对照分别执行，均应按标明的原因退出 1：

```sh
python3 -I -B verify.py --negative-fixture
# EXPECTED REJECTION: Lean rejected the false theorem
python3 -I -B check.py --negative-control
# FAIL: projections do not sum to p
python3 -I -B digits.py --negative-control
# FAIL: lost a socle shift
```

# 奇数次和偶数次的限制缺陷，能共用多少个满长块？
## Sharing blocks across cohomological degrees: a joint restriction theorem for two cyclic groups

[12 页手稿](JointCost.pdf) · [TeX](JointCost.tex) · [前篇：奇数次问题](https://github.com/JA20261201/MATH/tree/6ebd9c541ea55ca1764e64d4a61edbf41b5f6cae/publications/2027-01-02/groups/BlockCost) · [校验值](SHA256SUMS)

**两边各自最少需要 4 个块，合起来可能需要 5 个。** 例如两个群的阶都大于 2，奇数次缺陷依次为 (3,3,2,2,…)、偶数次为 (2,2,0,0,…)。4 个不够，也不必准备 8 个：最多恰能共用 3 个。

### 研究问题与结论

在特征 p 的任意域上，考虑两个循环 p 群的直积，阶分别为 r、s，均至少为 2。限制到第一因子，目标只取第二因子作用下不变的上同调类。第 j 次的**缺陷**是这个目标模掉限制像后剩下的维数。要用同一对作用实现所有正次数指定的缺陷，第二个生成元写作 1+T，至少要多少个大小为 s 的 Jordan 块？

- **r、s 都大于 2（定理 1.1）。** 奇、偶两列各自只需非负且不增。把两列的下降位置和下降量列出来，两个有限的最小值就给出最多能共用的块数。第 3 节证明两组嵌套的线性关系如何由同一对交换算子实现；第 4 节把节省量化成最大秩；第 5 节构造一个在各域都有效的全幺模 0/1 秩见证。
- **只有第二因子为二阶（定理 6.1）。** 两列仍可各自指定，但不再能节省满长块。下界来自交替路径的反向消元和两个子空间的维数比较，四类直接构造达到下界。
- **第一因子为二阶（第 7 节）。** 两列交织后仍须不增。这里引用并改写前篇定理 6.1，不作为新发现。

最小化时允许增加短块。**这不是最小总维数问题，也没有固定 T 的全部 Jordan 类型。** “共用”指最优数量的差，不是说每个作用都带有唯一的分块标签。

The joint theorem concerns one module and all positive degrees. The finite-string matrices are the two vertex maps in a preinjective Kronecker problem. Han’s generic rank formulas and earlier work on monomorphisms are credited in the paper. The cohomological realization and compression, not a claim of priority for generic rank, are the focus. AI-generated, independently AI-checked, not human peer-reviewed.

### Lean 证明覆盖范围

五个文件共 182 项核查目标，含定义。各文件独立使用显式代数接口，不是整篇论文的形式化。

| 文件 | 对应位置 | 实际证明与外部输入 |
| --- | --- | --- |
| [Parity.lean](Parity.lean) | 引理 2.1 | 在给定算子关系的交替方程模型里，建立两种商空间同构、关系及标记包含、终点条件和后续投影。未形式化从群上同调到方程的比较。 |
| [Universal.lean](Universal.lean) | 定理 3.1 | 给定各层坐标、算子在标记坐标上的恒等式和提升箭头，证明两种关系及三个标记空间的精确恢复。基的构造、幂零、交换与维数计数仍是书面证明。 |
| [Windows.lean](Windows.lean) | 定理 4.1 | 有限串的窗口条件、对偶递推、持久分量、三角满射与图嵌入的若干步骤。输入包含部分线性泛函可延拓、首坐标及投影等资料，不含一般选基与秩零度定理。 |
| [Packets.lean](Packets.lean) | 定理 5.1 | 给定最小路径可行性，证明可达前缀区间递推、最大端点、最小割及整数加权分部求和。矩阵窗口可行性、主元独立性及全幺模性未完整形式化。 |
| [Peel.lean](Peel.lean) | 定理 6.1 | 交替路径、反向消元、模核独立性与保留位置计数。输入适配的首项独立性等条件，未形式化最后的空间维数比较和四类模构造。 |

### 四套有限复算

1. [check.py](check.py) 直接恢复嵌套关系与三个标记空间，再解带符号的周期张量复形方程。226 个模，奇偶各 740 次比较，包含零空间、重复端点和非坐标标记。
2. [glue.py](glue.py) 不预设 Toeplitz 形式，直接枚举小规模线性映射，按关系检验准入，在算出的最小维数上粘合、构造模并解余循环。297 对轮廓，奇偶各 1,045 次复形检验。
3. [packets.py](packets.py) 用矩阵消元核对两个秩。二元域 44,100 对有限串配置，另在 5 个素域各检验 72 个含持久参数的配置。只计算有限配置的秩，不逐项枚举所有子式。
4. [binary.py](binary.py) 单独比较第二因子为二阶时的交替关系和总复形。428 个模，奇偶各 1,296 次比较，含 232 个三维枚举实例、180 个固定种子的样本和 16 个构造。

复算脚本 glue.py、binary.py 会载入同目录的 check.py。不同检验可能使用相同实例，不能把计数相加当作互不重复的模个数。有限检查不代替一般证明。

### 复验 · Reproduce

Linux x86-64，CPython 3.12.16 标准库。将 [Lean 4.37.1 官方发行版](https://github.com/leanprover/lean4/releases/tag/v4.37.1) 的 bin 放在 PATH 首位，需要 lean、leanchecker、leanexport 和 nanoda_bin。仅导入 Std，无需 Mathlib。在已审查的本目录中执行：

```sh
sha256sum -c SHA256SUMS
python3 -I -B verify.py > lean.log && diff -u expected.txt lean.log
python3 -I -B check.py > tensor.log && diff -u tensor-expected.txt tensor.log
python3 -I -B glue.py > glue.log && diff -u glue-expected.txt glue.log
python3 -I -B packets.py > packets.log && diff -u packets-expected.txt packets.log
python3 -I -B binary.py > binary.log && diff -u binary-expected.txt binary.log
```

[版本](lean-toolchain) · [定理清单](manifest.json) · [验证器](verify.py) · [Lean](expected.txt) · [关系](tensor-expected.txt) · [粘合](glue-expected.txt) · [秩](packets-expected.txt) · [二阶](binary-expected.txt)

The manifest pins each module to the exact TeX source and statement label. Check all packet hashes separately. The runner checks strict compilation, axiom lists, module and export replay and Nanoda. Only propext, Classical.choice and Quot.sound are permitted. The runner is not a sandbox. The four finite checks reproduce the same outputs with -O.

以下负对照分别执行，均应按标明的原因退出 1。两项上同调末端检验故意遗漏二次末端方程；另两项分别漏掉第二个割、删掉跨列窗口。

```sh
python3 -I -B verify.py --negative-fixture
# EXPECTED REJECTION: Lean rejected the false theorem
python3 -I -B check.py --negative-control
# FAIL: degree 2: tensor defect 0, relation defect 1
python3 -I -B glue.py --negative-control
# FAIL: admissible rank 3, cut prediction 4
python3 -I -B packets.py --negative-control
# FAIL: full matrix rank missed first cut
python3 -I -B binary.py --negative-control
# FAIL: degree 2: tensor defect 0, relation defect 1
```

# 哪些分次模能成为限制缺陷？
## Which graded modules occur as restriction defects?

[9 页手稿](DefectModules.pdf) · [TeX](DefectModules.tex) · [前篇：只指定各次维数](https://github.com/JA20261201/MATH/tree/237c74494f7149d9f8a23baccb80974cc005c5fe/publications/2027-01-02/groups/JointCost) · [校验值](SHA256SUMS)

**知道每一层缺多少维，不等于知道缺失的部分怎样相连。** 比如每个正次数都缺一维，第一因子的阶大于二时，既可能相邻各层的杯积全为零，也可能只有奇数到偶数、或只有偶数到奇数的箭头非零。这三种都能出现。

差别还能影响实现所需的空间。设两个群的阶 r、s 都至少为 3，奇数次、偶数次缺陷都为 (1,1,0,0,…)。若只指定维数，第二个算子最少需要 2 个满长 Jordan 块；若再要求一对长度均为 2 的反向配对，最少需要 **2(r−1)** 个。这个比值可以任意大。

### 判据与构造

在特征 p 的域上，取两个非平凡循环 p 群的直积，限制到第一因子。目标是第二因子作用下的不变上同调类，除去整体限制像得到缺陷空间。把所有正次数一起看，并保留第一因子上同调环的乘法作用。

- **定理 1.1**：第一因子阶 r>2 时，在每次有限维的正分次模中，二次周期算子 u 必须在每个正次数上满射。除此之外，只需检验前三次：从第二次经一次生成元 α 到达第三次的每个向量，都可由第一次中被 α 杀掉的向量经 u 得到。仅有 α²=0 不够。r=2 时则只需 α 满射。
- **定理 3.1**：r>2 时可把这些模唯一分成孤立奇串、孤立偶串和两类带箭头的配对，允许无限串。两张子空间交的维数表的双重差分恢复配对重数。只记录每个箭头的秩仍可能遗漏配对关系。
- **第 4、5 节**：用截断多项式模和附加向量直接实现偶串与反向配对，再把所得模嵌入自由模并取商（cosyzygy），实现其余情形。无须增大第二因子的阶。
- **命题 6.1**：r、s 都大于二时，给出有限反向配对和孤立有限偶串的直和所需的最小满长块数。不声称已解决任意混合配对的最小成本。

This is a realization theorem for positive restriction **cokernels**, not a claim that these modules occur as summands of Tate cohomology. The paper distinguishes these questions using the cyclic group of order three and cites Benson–Krause–Schwede. It also distinguishes ordinary single-arrow matching from the simultaneous action and its realization by group representations. AI-generated and independently AI-checked, not human peer-reviewed. No priority claim.

### Lean 证明边界

四份独立文件共 171 项核查目标，含定义。它们使用各自的显式代数接口，并非全文形式化。

| 文件 | 覆盖 | 仍需书面证明或外部输入 |
| --- | --- | --- |
| [Cup.lean](Cup.lean) | 引理 2.1 相关的交替方程商、乘法与投影相容、平方为零、端点条件和线性提升 | 给定算子与幂关系、加法及标量恒等式；构造提升使用有限坐标展开。未形式化 Yoneda 识别和坐标存在性。122 项中有 77 项沿用前篇模型。 |
| [Flags.lean](Flags.lean) | 定理 3.1 的端点最大像在集合映射层面的判据，累计表的双差与有限标签上的可恢复性 | 未形式化两旗同时适配基与一般线性分解；无限长度使用独立的末标签。 |
| [Grid.lean](Grid.lean) | 命题 4.1 的标记坐标传递、末端消失时间与箭头检验，包括第二因子二阶时的额外坐标 | 输入单项式坐标规律与指定提升向量，未从头构造网格基或证明全部起点空间的张成性。 |
| [Price.lean](Price.lean) | 命题 6.1 的有限线性组合、幂层独立性与合并计数所需的独立性 | 两组沿过滤得到的独立性作为输入；维数换算、最优构造不在该文件内。 |

### 有限复算

- [check.py](check.py)：解带符号的张量复形方程，在限制像的商上检验 α、u、端点包含关系和重数恢复。76 个单独构造、9 个混合直和，第 1 至 10 次共核对 5,112 个秩表项。检验到有限次数不能证明无限尾部。
- [price.py](price.py)：载入同目录 check.py 的计算例程，检验最优构造。56 个单独构造、8 个混合直和，核对满长块数和 5,256 个秩表项。没有用有限例子替代一般下界证明。
- [diagrams.py](diagrams.py)：不使用网格，在二元域上令每种奇偶性至多有两条串，长度取 1、2、3 或无穷。枚举 225 组长度配置下满足平方为零与周期相容性的映射，直接穷举适配基变换。1,976 个可延伸图表给出 846 个配对轨道，另有 130 个图表不满足端点条件。

### 复验 · Reproduce

Linux x86-64，CPython 3.12.16 标准库。将 [Lean 4.37.1 官方发行版](https://github.com/leanprover/lean4/releases/tag/v4.37.1) 的 bin 放在 PATH 首位，需要 lean、leanchecker、leanexport 和 nanoda_bin。只导入 Std，无需 Mathlib。使用已审查的本目录文件：

```sh
sha256sum -c SHA256SUMS
python3 -I -B verify.py > lean.log && diff -u expected.txt lean.log
python3 -I -B check.py > cup.log && diff -u cup-expected.txt cup.log
python3 -I -B price.py > price.log && diff -u price-expected.txt price.log
python3 -I -B diagrams.py > diagrams.log && diff -u diagrams-expected.txt diagrams.log
```

[工具链](lean-toolchain) · [定理清单](manifest.json) · [验证器](verify.py) · [Lean 输出](expected.txt) · [杯积](cup-expected.txt) · [成本](price-expected.txt) · [图表](diagrams-expected.txt)

The manifest pins the modules and labels to this exact TeX source. Verify all file hashes separately. The runner checks strict compilation, axiom lists, module and export replay and Nanoda; only propext, Classical.choice and Quot.sound are permitted. The verifier is not a sandbox. The three Python controls give identical output with -O.

以下负对照分别运行，各按指定原因退出 1。数学程序依次故意抹掉第二次的 α 箭头、少算一个满长块，以及把平方为零误当成充分条件。

```sh
python3 -I -B verify.py --negative-fixture
# EXPECTED REJECTION: Lean rejected the false theorem
python3 -I -B check.py --negative-control
# FAIL: degree 2 alpha rank 0, expected 1
python3 -I -B price.py --negative-control
# FAIL: full-block cost 1, expected 0
python3 -I -B diagrams.py --negative-control
# FAIL: square zero alone misses the endpoint
```

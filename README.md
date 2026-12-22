# 算术张量几何与双重误差下的张量秩

**JA20261201 与 GPT** · 独立研究 · 未经同行评审 · 不主张首创

允许两种误差时，表示一张表最少需要多少个乘积项？一种误差很小，另一种可以很大，但每个位置都必须是 $Q=2^q$ 的整数倍。各篇论文研究网格精度、误差预算和表的结构如何影响最小秩。

[从拉丁方的基本模型读起](Latin-Square-Tensor-Rank.md) · [查看 Lean 覆盖范围与复验命令](FORMAL-VERIFICATION.md) · [下载三篇论文的证明包](MATH-Lean-proofs.zip)

## 降秩比例与整数修正的代价

[论文与证明](Rank-Saving-Law.md) · [精确整数检查](verify_rank_law.py) · [Lean 定理 A、B](RankSavingBlocks.lean) · [核验范围与复验命令](FORMAL-VERIFICATION.md#rank-saving-law) · 未经同行评审

每组从 $r+1$ 项降到 $r$ 项，整数修正需要多大？对每个固定整数 $r\ge2$，本文给出达到高度下界的张量族。对具有有理对角分解的目标，允许一次与精度无关的固定整数缩放后，在输入对称的条件下得到三项最优量级。

| 临界修正高度 | 该高度下的最小相对误差 | 同时满足两项预算的最少小数位数 |
| --- | --- | --- |
| $\Theta(Q^{1/r})$ | $\Theta(Q^{-1/r})$ | $2q/r+O(1)$ |

**三比特异或的例子**　把目标固定放大 45 倍，可从八项降到七项。论文第 6 节证明，在文中指定的固定有理节点插值构造内，缩放倍数必须是 45 的倍数。其他方法能否直接处理未缩放目标仍待解决。

**Lean 4.37.1 已验证定理 A、B。** [一般下界](RankSavingBounds.lean)覆盖输入对称的复边界秩。[分块构造](RankSavingBlocks.lean)给出实际的复 CP 分解。定理 B 只断言高度最优，误差和小数位数给出上界。

[任意比特数的异或推论](RankSavingScale.lean)与[三比特实例和模板限制](RankSavingXor.lean)也已验证。45 倍实例在所有 $q\ge15$ 时有七项构造，对充分大的 $q$，其复 CP 秩和复边界秩都恰为 7。五个模块可用[同一脚本](check_rank_saving.sh)从源码复验。

## OLS3 的精确秩

两张三阶正交拉丁方给出一个四阶张量，精确复 CP 秩为 9。把近似值限制在 $1/Q$ 网格上，扣除 $Q$ 的整数倍修正后，要求相对 Frobenius 误差至多为 $1/Q$。

| 二进制精度 | 最小复 CP 秩 | 证明进展 |
| --- | --- | --- |
| $q\ge 3$ | **恰为 6** | 六项构造给出上界，计算辅助证明排除五项及以下 |
| $q=2$ | 5 或 6 | 五项解若存在，残差只能落在四个候选轨道中 |
| $q=1$ | 5 或 6 | 已有六项构造，五项能否实现仍未知 |

Lean 已核验六项构造、部分代数恒等式和末轮 48 个输入的模运算。完整下界还需形式化上游枚举的完备性，以及从张量秩到切片条件的推导。

[论文与证明](OLS3-Exact-Rank.md) · [完整复算包](OLS3-Reproduction.zip) · [Lean 证书与独立核查](OLS3-Verification.zip) · [验证详情](FORMAL-VERIFICATION.md#ols3)

## 其他研究

下表列出各篇在自身假设下的结果。点击篇名查看具体条件，点击验证项查看 Lean 覆盖的定理。

| 论文 | 主要结果 | Lean 验证范围 |
| --- | --- | --- |
| [拉丁方张量的秩稳定性](Latin-Square-Tensor-Rank.md) | 当相对误差和 $b/q$ 趋于零时，$D$ 阶拉丁方的近似秩至少为 $(1-o(1))D$。这里 $b$ 是网格的小数位数 | [定理 1、引理 2、推论 3](FORMAL-VERIFICATION.md#latin-square) |
| [异或张量的等精度降秩](XOR-Tensor-Rank-at-Equal-Precision.md) | 至少两比特且 $b=q\ge 7$ 时，显式构造可节省四分之一的乘积项 | [定理 1](FORMAL-VERIFICATION.md#xor) |
| [圆锥曲线与张量秩 v1.1](Conics-and-Two-Error-Rank-v1.1.pdf) | 对文中的张量族，精度充分高时，参数能写成两个整数的平方和则最小秩为 3，否则为 4 | [定理 1、2 与推论 5 等](FORMAL-VERIFICATION.md#conics) |
| [S₃ 群乘法张量](S3-Matched-Two-Error-Rank.md) | [16 位精度起](S3-Precision-Threshold-16.md)最小秩恰为 6，最低门槛未知 | [六项构造的系数恒等式与误差计数](S3SixTerm.lean) |
| [异或张量的整数修正下界](Height-Rigidity.pdf) | 两比特、秩至多 3、误差至多 $4/\sqrt Q$ 时，修正乘数高度至少为 $\Omega(Q^{1/6})$ | 暂无 |
| [异或张量的高度、误差与精度](XOR-Height-Tradeoff.pdf) | 固定位数、输入对称且修正高度 $H\le 10Q^{1/3}$ 时，秩至多为原秩的四分之三所需的最小误差为 $\Theta_n(Q^{-1/3})$ | 暂无 |

## 复算与源码

- **降秩比例**的[五模块复验脚本](check_rank_saving.sh)与[说明](FORMAL-VERIFICATION.md#rank-saving-law)覆盖定理 A、B 和异或推论。
- **拉丁方、等精度异或与圆锥曲线**共用 [Lean 4.37.1 证明包](MATH-Lean-proofs.zip) 和[源码复验说明](FORMAL-VERIFICATION.md)。OLS3 和 S₃ 的独立证书使用 Lean 4.37.0。
- **异或张量**有[等精度论文 PDF](XOR-Tensor-Rank-at-Equal-Precision.pdf)、[构造验证脚本](verify_xor_rank.py)、[整数修正论文源码与脚本](Height-Rigidity-source.zip)和[精度权衡论文源码与脚本](XOR-Height-Tradeoff-source.zip)。
- **圆锥曲线**提供 [v1.1 LaTeX 源码](Conics-and-Two-Error-Rank-v1.1.tex)，另保留 [v1.0 论文](Conics-and-Two-Error-Rank.pdf)与[原版数值检查](check_conics.py)。
- **S₃** 可分别复算[渐近下界](S3-Rank-Reproduction.zip)和 [16 位充分门槛](S3-Precision-Threshold-16-Reproduction.zip)。[早期门槛推导](S3-Effective-Precision-Threshold.md)保留供对照。

## 尚未解决的问题

- **OLS3** 在前两档精度下能否只用五项？第二档的四个轨道只是残差候选。
- **S₃** 从哪一档开始，最小秩一直等于 6？
- **异或张量** 在两比特、输入对称、秩至多 3、相对误差至多 $4/\sqrt Q$ 时，最小修正高度的增长指数是多少？[后续论文](XOR-Height-Tradeoff.pdf)给出的范围是 $cQ^{3/8}\le H_{\min}\le Q/8$，适用于充分大的 $q$。
- **[六点 Pasch 交换](Pasch-Trade-Fixed-Power-Two-Error.md)** 的分离结果已覆盖固定份数。份数趋于无穷时是否仍成立？

## OLS3 早期笔记

以下笔记记录了不同阶段的构造与排除方法。当前的最小秩结论见[精确秩论文](OLS3-Exact-Rank.md)。

- [从九项到七项](OLS3-seven-terms.md) · [精确复算](verify_ols3_seven_terms.py)
- [第一档精度的六项构造](OLS3-first-grid-six-terms.md) · [逐格复算](verify_ols3_first_grid_six_terms.py)
- [有限精度下的展开下界与二阶反例](OLS3-finite-balanced-cut-criteria.md) · [奇偶矛盾复算](verify_ols3_finite_balanced_cut_example.py)
- [三个展开同为秩 6 仍不够](OLS3-Residue-Class-Obstruction.md)

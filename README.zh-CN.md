[English](README.md) · 简体中文

# 算术张量几何、双重误差下的张量秩与有限图

**JA20261201 与 GPT** · 独立研究 · 未经人类同行评审 · 不主张首创

本仓库研究算术秩刚性与降秩构造，另有独立的有向三角形研究。请先阅读下面的代表性成果；迭代计算与已被改进的旧结果均保留在详细历史中。

**许可：** [MITNC-1.1（MIT + No Capture）](LICENSE)，非标准 MIT。[许可范围与第三方声明](LICENSE-SCOPE.md)。

**[研究进度](RESEARCH-PROGRESS.md)** · [1 月 1 日手稿：PDF 与 TeX](publications/2027-01-01/README.md) · [文件校验清单](publications/2027-01-01/SHA256SUMS)

**[12 月 31 日手稿归档](publications/2026-12-31/README.md)** · [互反与几何单值群](publications/2026-12-31/langlands/INDEX.md) · [张量手稿](publications/2026-12-31/tensors/INDEX.md)。收录五篇已提交稿及其余研究稿。部分工作相互覆盖或有明确前提。证明和文本主要由 AI 生成，收件不代表已发表或通过同行评审。

## 代表性成果与验证范围

| 成果 | 数学范围与验证情况 |
| --- | --- |
| [高距离编码张量的多切面精度保护](supplements/oa-cut-rigidity/lean437/README.md) | 在指定严格能量门槛与整除条件下，精确证明最小秩等于支撑大小。四项普通复 CP 题面端到端 Lean 验证。[certXiv v2](https://certxiv.org/abs/certxiv:2612.00184v2) 获 TCB-0，Lean 4.37.1 独立重验 20/20 声明，AI 评审 84/100（小修）；[Hexagon v2](https://hexagonmath.org/2612.07876v2) 正式公开。两者均不等于人类同行评审。 |
| [规范三元 OLS3 第三次降秩的精确代价](supplements/oa-cut-rigidity/All-Dividing-Precision-Exact-Four.md) | 整数 d,Q≥2，普通及边界 CP 第三次降秩代价为 3 当且仅当 d≡±1 (mod Q)，为 4 当且仅当 Q 整除 d，其他至少 5（书面证明和精确证书）。[统一 Lean 定理](supplements/oa-cut-rigidity/lean437/current/OAMatchedFourBridge.lean) 端到端验证匹配普通秩最优值为四；[混合精度桥接](supplements/oa-cut-rigidity/lean437/current/OAMixedFourBridge.lean) 验证全整除可达四及指定赋值条件下的最优性；通用混合下界和边界秩尚未 Lean 形式化。 |
| [无缩放双重误差降秩律](Unscaled-Rank-Saving.md) | 指定对角构造族的尖锐降秩与最优尺度，[主定理端到端 Lean](lean/Unscaled.lean)；自适应星形障碍为书面证明，不排除一般 CP。 |
| [通用 Mirsky 解析饱和定理](supplements/yeo-rank-drops/Universal-Mirsky-Saturation.md) | 在任意维数、任意降秩数及二幂 d≥4 下，q≥bd²+4d 是精确饱和充分条件；无区间搜索的书面证明，完整 Lean 尚未实现。 |
| [Seymour 第二邻域定理](lean/CHSeymour.lean) 与[有向三角形特例](CH-Three-Parts.zh-CN.md) | 具体定理端到端 Lean，非一般 Caccetta–Häggkvist 猜想的证明。[形式化范围](lean/README.md#directed-triangles)。 |

[OA v1 冻结证明包](publications/oa-rigidity-v1/README.md)包含 23 个原始模块。v2 独立重验冻结提交 `271e1a8a7f8d931190f5b4abcc141006fc53227e`，20 项声明包含新对应的五项正文核心结论；v1 凭证独立保留。[详细验证边界](FORMAL-VERIFICATION.md)。[v2 仓库准备归档、评审答复及中文导读（非平台正式版本）](publications/oa-rigidity-v2-draft/README.md)。

## 12 月 28 日新结构定理

以下四项均为独立复核的**书面证明**，尚非新 Lean 定理，不主张首创。

- [临界降秩的循环对称性障碍](supplements/unscaled-rank-saving/Critical-Symmetry-Breaking.md)：任意四阶及以上对角张量，修正若保持长度至少三的轴置换循环，则无法在临界高度、误差预算下令该循环中的展开降秩。三阶有理三次方程及二次型障碍；同一例子仅要求前两轴对称时，在全部 q≥2 的二进精度都能达到预算。
- [Smith 扭群的尖锐能量预算](supplements/yeo-rank-drops/Sharp-Prime-to-d-Torsion.md)：任意整数 d≥2 和任意维数，统一控制所有 Smith 因子并完整刻画等号；[无谱传递证明](supplements/yeo-rank-drops/Spectral-Free-Transfer.md)与[对齐谱精确格缺陷](supplements/yeo-rank-drops/Aligned-Cokernel-Lattice-Defect.md)。
- [自适应公共星形的阶乘充要条件](supplements/unscaled-rank-saving/Adaptive-Star-Factorial-Criterion.md)：叶权为二幂时，中心权除以 (r−1)! 为二进有理数当且仅当此类构造可达临界网格。不是一般 CP 排除定理。
- [有限域特征与最优降秩的跃迁](supplements/oa-cut-rigidity/Characteristic-Onset.md)：d=2 且模数充分大，少于 h 次降秩只能删除支撑坐标（h=p 或 p²）；斜率的域扩张次数至多二时，首次非坐标最优解恰在 h 次出现；更高次数仍开放。

**第 23 轮（已恢复 OLS3 及混合精度成果）：**[低模数尖锐能量、全整数模数删格阈值及最优残差分类](Cycle23-Results.md)。统一四实点代数构造、整数证书、已回读原版 Lean 源码及精确验证范围均随文。混合精度真六秩能量≥13，三割可在精确相位达到12。

**第 22 轮：**[匹配与混合精度 OLS3、Klein 最优残差分类、模数笔局部整体定理、临界实复秩跃迁与挠群反例](Cycle22-Results.md)。独立复核书面定理及精确计算；明确列出的代数子证书经 Lean 核验，非全部端到端验证，不主张首创或同行评审。

**第 21B 轮：**[有理群核、交替输出障碍与非单位支点](Cycle21B-Results.md)。Q8 高精度精确最低秩8；克莱因四元群展开最优能量64与49,152个标号极值残差；任意维数交替展开定理及新原始支点六／七判据。独立书面证明、精确计算和28项分层 Lean 检查。

**第 21A 轮：**[混合素幂六／七秩精确分类](Cycle21A-Results.md)。不同素数处可为不同手性或平衡情况，统一构造单个整数提升；任何局部判据失败均排除所有复普通／边界六秩提升。独立书证、相关先例比较与 13 项分层 Lean 检查。

**第 20 轮：**[低精度的精确跃迁与高阶兼容性](Cycle20-Results.md)。指定三元负号交换的全部精度已分类：Q=1 时最小真秩为4，Q≥2 时恰为7；连续权重与单位模数均得到精确乘积判据。另有四槽兼容性反例，对任意非平凡整数模数都能排除七项，而全部三槽维数检验均无法排除。一般定理为独立复核书面证明，另附分层 Lean 证据。

**第 19 轮：**[六种重组秩与真实张量秩的严格差距、二进制乘法障碍和四维挠群定理](Cycle19-Results.md)。三元负号交换在零提升下真秩恰为7而六种三阶重组均为6；Q≥3 时任意整数提升仍至少为7。辅助秩预算在四维有反例，但原挠群上界在四维及以下对所有位移成立。

**第 18 轮：**[特征起点、全局 CP 高损失端刚性与尖锐矩阵格上界](Cycle18-Results.md)。三切面起点推广至任意有限域；真 CP 与边界秩的高损失端新排除；格因子的尖锐界和高位移矩阵证书。明确区分书面证明和形式化范围。

**第 17 轮：**[无坐标核限制的位移二挠群定理、精确粘合与临界逆轨道](Cycle17-Results.md)在位移二去掉坐标核假设，用精确格指数强化转移界，并得到临界部分支撑的输出判据；区分书面定理和已验收 Lean 接口。

**第 16 轮：**[整数余核、真实 QR 与余子式接口](Cycle16-Formalization.md)给出更简洁的书面挠群证明和坐标核情形的强化界，并验证实际有限余核、实对数、薄 QR 与临界余子式桥接；完整主定理尚未通过内核。

**第 15 轮：**[矩阵转移与循环收缩](Cycle15-Formalization.md)给出完整挠群上界及取等分类（书面证明），并通过 Lean 验证矩阵组合、实际整数模数的整除凸性与张量代数障碍。尚未完成的秩与高度接口分别标注。

**形式化更新：**[第 14 轮代数桥接](Cycle14-Formalization.md)在 Lean 验证任意置换轨道的交换性、对角张量的坐标刚性和幂零障碍，以及 QR 连续标量判据的尖锐性。它们是已验证的关键子论证，不是结构定理的端到端形式化。[非相邻幂次 QR 推广](supplements/yeo-rank-drops/Two-Exponent-QR-Transfer.md) 经独立书面复核，在指定模数族中严格加强原充分判据并得到尖锐渐近收益；标量优化已通过内核。

## 三条独立研究主线

| 方向 | 阅读入口 | 主要待解问题 |
| --- | --- | --- |
| 双重误差张量秩 | [拉丁方模型](Latin-Square-Tensor-Rank.md)、[等精度异或](XOR-Tensor-Rank-at-Equal-Precision.md)、[降秩律](Rank-Saving-Law.md)、[加权 Walsh](Weighted-Walsh-Interpolation.md)、[圆锥曲线 v1.1](Conics-and-Two-Error-Rank-v1.1.pdf)、[OLS3](OLS3-Exact-Rank.md)、[S₃](S3-Precision-Threshold-16.md)、[Pasch 交换](Pasch-Trade-Fixed-Power-Two-Error.md)、[高度权衡](XOR-Height-Tradeoff.pdf)。 | [部分赋值时张量独有下界七](supplements/oa-cut-rigidity/Partial-Valuation-Third-Loss-Seven.md)、[CRT 及接触下界](supplements/oa-cut-rigidity/Mixed-Precision-CRT-and-Contact-Inequality.md)、一般不匹配谱和边界秩形式化。 |
| 算术矩阵高阶降秩 | [通用解析界](supplements/yeo-rank-drops/Universal-Mirsky-Saturation.md)、[四分网格 q≥34 无维数限制定理](supplements/yeo-rank-drops/Q34-Unrestricted-Saturation.md)、[次线性精度间隙](supplements/yeo-rank-drops/Universal-Sublinear-Precision-Gap.md)。 | q33、q32 仍开放；局部区间证书与条件算术 Lean 模块只是证据，不是完整定理形式化。 |
| 有向三角形 | [Seymour 形式化](lean/CHSeymour.lean)、[三块](CH-Three-Parts.zh-CN.md)、[额外顶点](CH-Three-Extra.zh-CN.md)、[有限阶与不等大小](CH-Finite-and-Unequal.zh-CN.md)、[有限阶转移](supplements/ch96a/Finite.lean)。 | 一般 CH 猜想与无条件三块问题仍开放；已证有限阶和结构性特例各有明确前提。 |

## 统一验证与研究历史

- [结论证据表及当前优先方向](RESEARCH-ROADMAP.md) · [详细形式化范围](FORMAL-VERIFICATION.md) · [统一 Lean 复验](LEAN-VERIFICATION.md)。
- [完整历史及 12 月 28 日详细更新](RESEARCH-HISTORY.zh-CN.md) · [早期三篇论文证明归档](MATH-Lean-proofs.zip)。
- [当前研究 PR](https://github.com/JA20261201/MATH/pull/1) · [GitHub Actions](https://github.com/JA20261201/MATH/actions/workflows/verify.yml)。验证仅对对应提交负责，不代表最新提交必然通过。

[根目录复验程序](verify_lean.py)当前配置 256 个模块、至少 1171 个具名公理报告（图论 116 个，其余 140 个），仅是构建清单，不是证明覆盖率或数学贡献。统一使用 [Lean 4.37.1](lean-toolchain) 及 Mathlib 提交 `58f6e1abecd1dd1ec62c854c5c1d0aa266502bcf`。书面证明、条件引理、精确证书与端到端 Lean 分别标注。

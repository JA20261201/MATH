[English](README.md) · 简体中文

# 算术张量几何、双重误差下的张量秩与有限图

**JA20261201 与 GPT** · 独立研究 · 未经人类同行评审 · 不主张首创

**许可：** [MITNC-1.1（MIT + No Capture）](LICENSE)，非标准 MIT。[许可范围与第三方声明](LICENSE-SCOPE.md)。

[研究路线及结论证据表](RESEARCH-ROADMAP.md) · [统一 Lean 复验](LEAN-VERIFICATION.md) · [详细形式化范围](FORMAL-VERIFICATION.md) · [完整历史研究索引](RESEARCH-HISTORY.zh-CN.md) · [当前研究 PR](https://github.com/JA20261201/MATH/pull/1)

本仓库研究算术约束下的张量和矩阵低秩逼近，以及有向三角形问题的特例。目标是有数学价值、能复用且可复现的定理，而不是引理或运行次数。

**已发表的 OA 论文：** [certXiv TCB-0](https://certxiv.org/abs/certxiv:2612.00184v1)、[Hexagon](https://hexagonmath.org/2612.07876v1)；[冻结证明包](publications/oa-rigidity-v1/README.md)。certXiv AI 评审建议大修。TCB-0 是冻结包的复验证据，平台列出的 15 项声明是辅助引理，不是五项正文主结论；发表不等同于人类同行评审。

## 高距离编码张量的多切面精度保护

[四项普通复 CP 最小值题面及解答](supplements/oa-cut-rigidity/lean437/README.md)：完整数组和部分码在指定整除条件、严格能量门槛下的结论已端到端 Lean 证明。

[匹配精度](supplements/oa-cut-rigidity/Fourier-Completion-Exact-Matched.md)：三元 OA 第一、第二次降秩精确代价为 1、2，完整结论为书面证明，明确 CP 构造已通过 Lean。[第三次降秩障碍](supplements/oa-cut-rigidity/Ternary-Third-Loss-Modular-Obstruction.md)：满足指定素数赋值条件时书面下界 F₃≥4，[有限见证证书](lean/OA9ThirdLossFinite.lean) 已通过 Lean。已在 [Lean](supplements/oa-cut-rigidity/lean437/current/CanonicalCover.lean) 从普通 CP 秩的原始假设推导规范数组的有序误差位置与有限见证；**规范数组的普通 CP 下界现已端到端通过 Lean：** [原始格点模型定理](supplements/oa-cut-rigidity/lean437/current/CanonicalThirdObstruction.lean)、[匹配精度及一般素数赋值版本](supplements/oa-cut-rigidity/lean437/current/CanonicalMatchedThird.lean)。当 Q=d≥2 或 0<vₚ(d)<2vₚ(Q) 时，六项普通复 CP 分解的误差能量必至少为 4；无需额外假设逆矩阵、纤维图方程、子空间维数或有限证书。[两种常见 OLS3 表示及给定符号置换的转移](supplements/oa-cut-rigidity/lean437/current/CanonicalRelabelThird.lean)也已验证；任意完整三元 OA 的等价分类及边界秩闭包仍是书面证明。匹配情形的能量 4 已由下述精确定理实现。

**匹配第三次降秩精确求解（12 月 28 日，普通及边界复 CP）：** [任意整数匹配精度的精确代价四](supplements/oa-cut-rigidity/Matched-Third-Loss-Exact-Four.md)把有理退化弧在非零参数处特化到同一整数格点，对所有 d=Q≥2 给出真正六个有理乘积项，误差能量恰为 4；结合先前下界，普通及边界 CP 最小代价均为 4。[Lean 4.37.1 上界存在定理](supplements/oa-cut-rigidity/lean437/current/OA11Universal.lean)验证全参数归一化六项有理分解、同一个整数修正和精确能量，[符号重放](supplements/oa-cut-rigidity/new-evidence/check_matched_third_exact_four.js)检验多项式恒等式及实例。匹配普通 CP 的上下界现在已合为一个 Lean 定理；边界闭包仍为书面证明。另一个[能量五整数见证](supplements/oa-cut-rigidity/Energy-Five-Six-Integral-Products.md)使 d=2 的 2-整六项受限代价恰为 5，与一般复数代价不同。

**代价 3 与 4 的完整算术分类（12 月 28 日）：** [任意整除精度精确代价四](supplements/oa-cut-rigidity/All-Dividing-Precision-Exact-Four.md)：规范 OLS3 普通及边界 CP 第三次降秩最小代价为 3 当且仅当 d≡±1 (mod Q)，为 4 当且仅当 Q 整除 d，其余至少 5；部分素数赋值情形进一步至少为 7。全整除下界是书面证明及独立整数秩证书。[统一复数 Lean 定理](supplements/oa-cut-rigidity/lean437/current/OAMatchedFourBridge.lean)已将匹配普通秩上下界合为一个最小值定理；[整除精度桥接](supplements/oa-cut-rigidity/lean437/current/OAMixedFourBridge.lean)证明所有整除精度可达四，且在原有赋值条件下为最小值；两者均已严格编译并经内核重放。新通用下界及边界秩尚未 Lean 验证。[弧参数格点](supplements/oa-cut-rigidity/Arc-Parameter-Lattice.md)提供更小的构造参数与弧限制下最优公式。

**部分素数赋值：张量独有的障碍（12 月 28 日）。** [全局下界七](supplements/oa-cut-rigidity/Partial-Valuation-Third-Loss-Seven.md)：只要存在 0<vₚ(d)<vₚ(Q)，针对任意共同整数修正，普通及边界 CP 秩降到六的误差能量必须至少为 7；而 Q 整除 d² 时三个平衡切面可共同达到能量 6。新线性秩判据和两套独立精确证书验证了书面证明，尚未 Lean 形式化。[仅支撑上误差的精确谱](supplements/oa-cut-rigidity/Support-Only-CRT-Spectrum.md)还给出任意降秩阈值的精确算术公式，注意这不是不受限的全局最优。

**不匹配精度新结论（12 月 28 日，书面证明）：** [中国剩余定理及通用误差下界](supplements/oa-cut-rigidity/Mixed-Precision-CRT-and-Contact-Inequality.md)证明互素且 d≡±1 (mod Q)、n≥2j 时，普通及边界 CP 的第 j 次降秩精确代价为 j；若 Q 有两个不同奇素数见证相反符号的 CRT 分块且 n≥3j，则精确代价为 2j。对于 1<gcd(d,Q)<Q，绝对误差和至少 2j；若某个素数的 d 赋值严格介于 0 与 Q 的赋值之间且 Q 不整除 d²，则平方误差能量至少 2j+1。[精确重放](supplements/oa-cut-rigidity/new-evidence/check_mixed_precision_crt.js)验证实际整数 CP 构造；全参数书面证明尚未 Lean 形式化，不主张外部首创。单切面达界不意味着 CP 达界。

**历史共同修正与 CP 特异检验（书面证明／精确计算）：** [共同算术修正与配对空间](supplements/oa-cut-rigidity/Shared-Lift-Dual-and-Pair-Space.md)证明有素数满足 0<vₚ(d)<vₚ(Q) 时第三次降秩能量旧下界 ≥5（已改进为 ≥7）；构造共同修正的对偶判据；对 d=2 的 54 个字面能量四折叠扰动，以精确子空间维数排除普通及边界 CP 秩≤6。共同模 8 检验仅为必要条件；匹配精度最优值已确定；此段仅排除所述具体构造族。新增结论尚未 Lean 形式化。

**任意共同修正的张量秩障碍（书面证明／精确计算）：** [固定张量秩判据](supplements/oa-cut-rigidity/Tensor-Lift-Obstruction-Energy-Four.md)和[独立重放脚本](supplements/oa-cut-rigidity/new-evidence/check_tensor_lift_obstruction.js)将 42 类支撑经共同修正检验缩到 18 类，再用 CP 特异秩判据缩至 6 类。匹配 d=Q=2 时，符号变换严格把 96 个带符号代表归并为 6 个精确可行性问题；12 类排除同样适用于 v₂(d)=v₂(Q)=1。任意整数修正均受约束，此段为旧的必要判据，不单独证明剩余候选可达；尚未 Lean 形式化。

**能量不超过 4 的精确算术秩（书面证明／精确计算）：** [2-整分解下界与七项构造](supplements/oa-cut-rigidity/Integral-Energy-Four-Exact-Rank.md)证明匹配 d=Q=2 时允许任意共同整数修正，2-整系数乘积项最少恰好七项；[独立重放](supplements/oa-cut-rigidity/new-evidence/check_integral_six_product.js)复验模 4 穷尽排除和七项构造。本文另给同尺寸有理秩六、各切面饱和但不存在六项 2-整分解的反例，解释受限算术秩与已求解的一般复数秩不同；尚未 Lean 形式化。

**精确单切面分类（书面证明）：** [单位能量降秩与最小赋值桥接](supplements/oa-cut-rigidity/Unit-Energy-Cut-Classification.md)用维数和 d 模 |Q| 的余数完整刻画矩阵能量 j 能否降 j 阶，并给出匹配构造；必要条件可用于普通/边界张量秩，矩阵充分性不能直接推广到张量。同时简化了配对空间的证明。逆矩阵子块及安全坐标提升已通过[Lean 内核复验](lean/README.md#simultaneous-cut-rigidity)，仍非原张量主定理的完整形式化。

**第三次降秩上界（普通 CP 构造通过 Lean，边界秩为书面证明）：** [六项 Fourier 构造与四单位单切面分类](supplements/oa-cut-rigidity/Matched-Third-Loss-Upper-and-Four-Unit-Cuts.md)证明匹配精度下普通及边界复 CP 最小代价均满足 4 ≤ F₃(d,d) ≤ d²+2；这一旧上界已被精确能量四定理改进。新的饱和子式秩界给出单切面四单位误差的精确分类，不代表整个张量可达能量 4。[Lean 存在定理](supplements/oa-cut-rigidity/lean437/current/FourierThirdWitness.lean)验证实际六项分解、整数格点和误差能量。

[完整谱、高距离及中间精度结果](RESEARCH-HISTORY.zh-CN.md#高距离编码张量的多切面精度保护)区分端到端普通 CP 结论与书面推广。

## 算术矩阵逼近中的高阶降秩

[四分网格 q≥34 无维数限制定理](supplements/yeo-rank-drops/Q34-Unrestricted-Saturation.md)：在指定模型内，对任意 n≥k 有 F_k=16k，为精确区间计算辅助的书面证明，并非端到端 Lean。[通用解析充分门槛](supplements/yeo-rank-drops/Universal-Mirsky-Saturation.md)给出 d=2^b≥4 时 q≥bd²+4d。理想边界和一般 q33 仍开放。[详细历史及局部结果](RESEARCH-HISTORY.zh-CN.md#算术矩阵逼近中的高阶降秩)。

## 有向三角形与 Caccetta–Häggkvist 猜想

[Lean 源码索引](lean/README.md#directed-triangles) · [三块论文](CH-Three-Parts.zh-CN.md) · [两块加额外顶点](CH-Three-Extra.zh-CN.md)。

### 哪些限制已经去掉

已证若干顶点传递内部结构的特例，含不同大小；无条件一般三块仍开放。

### 不需要分块的有限阶结论

[有限阶转移及外部证书](supplements/ch96a/Finite.lean)覆盖所有不超过 65 点的情形以及指定余数类。具体以证明的条件和依赖为准。

### 其他已证情形

[详细结果和限制](RESEARCH-HISTORY.zh-CN.md#有向三角形与-caccettahäggkvist-猜想)。完整猜想仍开放。

## 双重误差下的张量秩

[拉丁方模型](Latin-Square-Tensor-Rank.md) · [等精度异或](XOR-Tensor-Rank-at-Equal-Precision.md) · [圆锥曲线 v1.1](Conics-and-Two-Error-Rank-v1.1.pdf)。以各文的假设和[验证范围](FORMAL-VERIFICATION.md)为准。

## 原异或表可以直接降秩

[无缩放对角族](Unscaled-Rank-Saving.md) · [Lean 主定理](lean/Unscaled.lean)。主定理在指定有理对角族内端到端形式化；定理 4、5 是星形构造范围内的书面障碍，不排除一般 CP 分解。

## 旧插值公式为什么需要放大目标

[加权 Walsh 插值](Weighted-Walsh-Interpolation.md) · [Lean 下界](lean/RankSavingWeighted.lean)。最小倍数只针对指定公式，不是一般 CP 限制。

## 降秩比例与整数修正的代价

[降秩定律](Rank-Saving-Law.md) · [形式化说明](FORMAL-VERIFICATION.md#rank-saving-law)。

## OLS3 的精确秩

[当前论文](OLS3-Exact-Rank.md) · [复现包](OLS3-Reproduction.zip) · [验证范围](FORMAL-VERIFICATION.md#ols3)。已有结果是二进精度 q≥3 时最小秩为 6，q=1、2 仍在 5–6 之间。上界构造经 Lean 检查，下界枚举仍存在未形式化的衔接。

## 其他研究

[S₃](S3-Precision-Threshold-16.md)（指定充分门槛下最小秩 6，最小门槛及下界完整形式化仍开放）、[高度权衡](XOR-Height-Tradeoff.pdf)、[Pasch 交换](Pasch-Trade-Fixed-Power-Two-Error.md)。[完整索引](RESEARCH-HISTORY.zh-CN.md#其他研究)。

## 版本与历史材料

[根目录复验程序](verify_lean.py)当前配置 181 个模块、至少 676 个具名公理报告（图论 116 个，其余 65 个），仅是构建清单。统一使用 [Lean 4.37.1](lean-toolchain) 及 Mathlib 提交 `58f6e1abecd1dd1ec62c854c5c1d0aa266502bcf`。[最近已验收基线](https://github.com/JA20261201/MATH/actions/runs/51923481770)为提交 `6bff7c105cb2fafe3fbedb6262acfbb17d58a135`，五个任务通过；新改动需要复验，见[覆盖与命令](LEAN-VERIFICATION.md)。

[早期三篇论文证明源码包](MATH-Lean-proofs.zip) · [完整历史研究索引](RESEARCH-HISTORY.zh-CN.md)。历史报告保留其原有版本。

## 尚未解决的问题

[当前优先方向与验收要求](RESEARCH-ROADMAP.md)。其他方向见[历史开放问题](RESEARCH-HISTORY.zh-CN.md#尚未解决的问题)。

## OLS3 早期笔记

[保留的研究笔记与复算](RESEARCH-HISTORY.zh-CN.md#ols3-早期笔记)。

# 形式化验证的范围

**当前结论与证据等级：** [研究路线及结论证据表](RESEARCH-ROADMAP.md)。[统一复验覆盖表](LEAN-VERIFICATION.md)记录 Lean 4.37.1 的现行复验。本文保留各阶段详细证据，旧版工具链、模块计数等是历史记录。相同源代码在 Node 与托管 V8 的一致结果属于复现，不是算法独立性或独立数学证明。独立实现的核查范围须单独说明。例如[三对数标量核查](check_three_log_gram.py)以不同算法（有理数积分及严格余项）独立复验了三条对数不等式及其系数，并不验证整个矩阵推导或 q34 区间森林。

**第23轮（已恢复 OLS3 范围）：**[尖锐能量与全模数删格](Cycle23-Results.md)。原始保存包中的 6 个 Lean 4.37.1 模块、28 项具名标准公理检查来源与已验收日志完整，已核对回读字节；实际模3整数矩阵非零五阶子式及特征零四产品排除定理见[正式源码](supplements/ols3-low-energy/q3/formal/README.md)。更广泛张量闭性、四实点代数与有限下界是书面数学及精确复现，不将未恢复或未验真的 Lean 源码计入配置。

**第22轮：**[精确秩、模数与挠群反例](Cycle22-Results.md)新增 15 个 Lean 4.37.1 模块、142 项具名子证书报告，均经严格编译和独立内核复验。匹配 OLS3 完整下界、模数笔、实边界秩、挠群全域反例等主定理仍为书面／计算辅助证明，非全部端到端 Lean。

**第21B轮：**[群代数、交替张量与非单位支点](Cycle21B-Results.md)为独立书面定理及离线精确证书。3 个 Lean 4.37.1 新模块、28 项具名检查：GroupLiftCertificates 17、AlternatingOutputEscapeV2 2、SingleCorner 9，均实际严格编译与独立内核复验，仅标准公理或无公理。主定理未端到端形式化。

**第21A轮：**[混合素幂六／七秩精确分类](Cycle21A-Results.md)为独立复核书面定理；13 项代数引理以 Lean 4.37.1 严格编译和独立内核重放，[日志](supplements/oa-cut-rigidity/Cycle21-Weighted-CRT-replay.log)。一般边界秩、CRT 拼接和任意整数提升的分类尚非端到端 Lean。

**第20轮：**[五个新模块、二十八项具名检查](Cycle20-Results.md)，Lean 4.37.1 本地严格编译和内核复验通过；全量 CI 待确认。各一般秩、任意提升与挠群主定理仍为独立复核的书面证明。

**12月29日第19轮：**[五个新模块、二十六项具名检查](Cycle19-Results.md)，本地严格编译及 Lean 内核复验通过。[第18轮全量验收](https://github.com/JA20261201/MATH/actions/runs/52478919641)五项通过。第19轮一般几何及矩阵定理为独立审查书面证明，非全部形式化。

**29 December：** [第18轮数学与验证范围](Cycle18-Results.md)补充有限域张量的三切面起点、真 CP 高损失端、尖锐格分层界及高位移判据。四个新 Lean 模块只验证 F4 精确构造、格分次商及分拆计数、Schur 标量转移；一般证明及完整矩阵关联仍是独立复审的书面证明。第17轮[全量复验](https://github.com/JA20261201/MATH/actions/runs/52389291132)已通过，新的提交另行验收。

**28 December：** [匹配普通复 CP 最小值联合定理、整除精度转移及条件性最小值](supplements/oa-cut-rigidity/new-evidence/oa-cycle12-complex-bridge-replay.log) 均通过固定 Lean 4.37.1 严格编译及独立内核复验；四个声明只使用标准公理。全整除下界与边界秩结论仍为书面／精确证书。

**Unrestricted d=4, q≥34:** [full theorem](supplements/yeo-rank-drops/Q34-Unrestricted-Saturation.md). Complete fresh central root: 116,779 visits, 58,389 subdivisions, 58,390 terminals, no pending or failures. Native and hosted V8 runs of the same implementation match all fields, final assertion-bearing source replay matches. Two independent audits validate the new split active-lattice determinant bound, corrected positive-horizon endpoint, exact code diff, compact domain, low-ratio prefix/clipping provenance, union of low/central/high ratio classes and equality proof. This is an unrestricted computer-assisted matrix result, not an additional Lean theorem count. The ideal q32, q33 and full general problem remain open.

[Mixed-exponent Smith interpolation](supplements/yeo-rank-drops/Mixed-Smith-Interpolation-Q33.md) and [q33 nil-energy deficit](supplements/yeo-rank-drops/Q33-Nil-Energy-Deficit.md): independent written audits validate mixed exponent caps, all transfer/primary resource inequalities and the exact arithmetic lattice criterion. Reuses the full q34 proof; no unrestricted q33 or added Lean count. [Gram negative-part](supplements/yeo-rank-drops/Q33-Gram-Negative-Part.md) and [signed Schur nil-deficit](supplements/yeo-rank-drops/Q33-Signed-Schur-Nil-Deficit.md) give stronger actual nil-energy constraints; reducing kernels with b1≥609/640 now satisfy q33.

**Reducing-kernel q33 complete:** [all-dimensional saturation theorem](supplements/yeo-rank-drops/Q33-Reducing-Kernel-Saturation.md) when U=0, without limiting X nonnormality or nilpotency index. Analytic high-ratio exclusion and complete low-ratio exact forest: 699 visits, 349 splits, zero unresolved, independent native/hosted match. General q33 remains open; no added Lean count.

[Positive near-reducing q33](supplements/yeo-rank-drops/Q33-Near-Reducing-Saturation.md): independent native and hosted exact replay 877 visits, 438 splits, zero pending; source/proof audit verifies positive rank/energy tolerance without g restriction. Independent ordinary audits: [active rational Gram](supplements/yeo-rank-drops/Active-Rational-Gram-Nil-Deficit.md), [complementary cross-rank](supplements/yeo-rank-drops/Complementary-Active-Cross-Rank.md), [weighted nil-volume](supplements/yeo-rank-drops/Weighted-Nil-Volume-Propagation-Q33.md), [coordinate-chart rank](supplements/yeo-rank-drops/Coordinate-Chart-Rank-Defect.md), [active-to-nil chart](supplements/yeo-rank-drops/Coordinate-Chart-Active-Nil-Energy.md), [all-power pdet](supplements/yeo-rank-drops/All-Power-X-Pseudodeterminant.md). No new Lean count or unrestricted q33 theorem.

[q33 outer ratio theorem](supplements/yeo-rank-drops/Q33-Exact-Outer-Ratio-Certificate.md): independent complete native and hosted exact low/high replays 19,453/57,885 visits, no pending; full mathematical/source audit of new scalar rows, compact prechecks and half-resultant scalar certificate. Central ratio interval still open; no added Lean count.

**All-power structural and exact interval resources:** [active Gram nil-energy cancellation](supplements/yeo-rank-drops/All-Power-Active-Gram-Nil-Cancellation.md) eliminates the actual lattice determinant at every active complement level without orthogonal primary spaces; [signed filtered trace tangents](supplements/yeo-rank-drops/Signed-Filtered-Transfer-Tangent.md) treats both A±I; [stack concavity and coupled two-rank propagation](supplements/yeo-rank-drops/Coupled-Stack-Concavity-Tangent.md) reduces two exact local replays from 93/61 visits to 7/3. Independent mathematical audits and exact local diagnostic replays pass; these are not a full q33 central certificate or new Lean count.

**q33 nonpositive trace and low second-rank subclasses complete:** [exact theorem](supplements/yeo-rank-drops/Q33-Nonpositive-Trace-Low-Second-Rank.md) excludes tau≤0 or b2≤.785 in arbitrary dimensions/drop counts, 2,261/463 exact visits with independent matching replays, no pending. With the outer-ratio theorem only .9<b1<1.12, b2>.785, tau>0 remains. [Lower-trace spectral and all-power lattice-log resources](supplements/yeo-rank-drops/Lower-Trace-Spectral-Resource.md) supply new independently audited necessary constraints. No extra Lean count.

**q33 nine positive-trace outer shells complete:** [exact partition theorem](supplements/yeo-rank-drops/Q33-Positive-Outer-Shells.md), 31,959 visits with independent matching exact replays, zero pending; only .95<b1<1.08, .9<b2<1.04, .015<η<.1, 0<τ<.2 remains. [Active Gram log-deficit/nonzero spectrum cancellation](supplements/yeo-rank-drops/Active-Log-Deficit-Nonzero-Spectrum.md) supplies a new all-power nil rank lower, independently audited with exact scalar verification. No new Lean count.

**New ideal-q32 lattice-curvature criterion:** [kernel-layer lattice curvature](supplements/yeo-rank-drops/Q32-Kernel-Layer-Curvature-Saturation.md) gives a sufficient q32 subclass without Gram-invariant primary spaces, arbitrary dimension and −4 defect, a q33 tolerance and ideal-precision extensions at d=4,8,16,32,64. [Affine log-deficit endpoint](supplements/yeo-rank-drops/Active-Log-Deficit-Affine-Shift.md), [coupled stack/lattice tangents](supplements/yeo-rank-drops/Coupled-Stack-Lattice-Tangent.md), and [positive-trace joint nil entropy](supplements/yeo-rank-drops/Positive-Trace-Nil-Stack-Joint-Entropy.md) are independently audited resources; seven complete local replays improve 1,013→503 visits. No full q33 claim or new Lean count.

**Three further q33 inner shells complete:** [exact proof](supplements/yeo-rank-drops/Q33-Inner-Shells.md) excludes high b1, low trace and low η, 11,589 visits, independent matching replays and no pending. Only .95<b1<1.07, .9<b2<1.04, .025<η<.1, .03<τ<.2 remains. General q33 still open.

**Exact nil-power Smith loss and checked conditional algebra:** [nil-power Smith loss](supplements/yeo-rank-drops/Nil-Power-Smith-Loss-Saturation.md) yields an exact truncated-group identity and strictly enlarges the sufficient q32/q33 classes, with exact integer inclusion and limitation witnesses. [Leftover Smith-factor budget](supplements/yeo-rank-drops/Nil-Group-Leftover-Smith-Budget.md) and [three-rational-resultant log deficit](supplements/yeo-rank-drops/Log-Deficit-Three-Rational-Resultants.md) supply audited necessary inequalities. New [curvature algebra](lean/KernelLayerCurvature.lean) and [Smith loss algebra](lean/NilSmithLossAlgebra.lean) add seven conditional Lean theorem objects, compiled and leanchecker replayed under pinned Lean 4.37.1/Mathlib with standard axioms only. This is not formalization of the underlying lattice/finite-group constructions or a complete q33 theorem.

**All-horizon nil-group budget and interval relaxation diagnostic:** [all-horizon tail Smith bound](supplements/yeo-rank-drops/Nil-Group-All-Horizon-Tail-Budget.md) generalizes the leftover-factor constraint to every power. [Exact box-relaxation witness and coupled entropy bound](supplements/yeo-rank-drops/Q33-Interval-Witness-Entropy-Affine.md) verifies a rational point in the weakened interval LP, proves its center is infeasible, and excludes the box with the correlated entropy improvement. Neither an actual matrix counterexample nor a general q33 theorem.


[English](README.md) · [中文首页](README.zh-CN.md) · [下载拉丁方、等精度异或与圆锥曲线证明包](MATH-Lean-proofs.zip)

## 核验总览

**新增真实 CP 定理：** [任意 d 匹配三元构造](supplements/oa-cut-rigidity/lean437/current/MatchedLayerWitness.lean)精确能量 2、CP≤8；[中间精度完整证明](supplements/oa-cut-rigidity/Intermediate-Precision-Spectrum.md)包括联合切面平均、条件化零代价切面及精确最优能量和等号支撑条件。一般三次幂字母表叠加构造、高阶折叠障碍、有限范围二项式估计及稠密离对角误差必要性为独立审查的书面证明。

**匹配精度新增证明：** [范围与结果](supplements/oa-cut-rigidity/Matched-Precision-Summary.md)区分真实 CP 构造、所有切面同时降秩与独立局部引理；一般重叠 CP 分解及傅里叶数论推导尚未端到端形式化。

[自动验证记录](https://github.com/JA20261201/MATH/actions/workflows/verify.yml) · [工作流源码](.github/workflows/verify.yml) · [Lean 源码索引](lean/README.md)

每次向 main 推送或提交以 main 为目标的拉取请求时，分别执行两组检查。第一组验证文档约定、相对链接和八份精确复算脚本。第二组按固定版本编译根目录和 lean 子目录的模块，核对公理依赖并重放证明。工作流不运行压缩包里的外部搜索器，也不判定稿件是否首创。

| 研究问题 | 上界构造 | 下界障碍 | 原问题与证明的衔接 |
| --- | --- | --- | --- |
| [算术矩阵高阶降秩](supplements/yeo-rank-drops/VERIFICATION.md) | Lean，路径构造与对角删除 | Lean，任意降秩次数的部分精度下界与等号判据 | 独立 4.34.1 包，实际整数和实数模型；高精度仍开放 |
| [多切面精度保护](supplements/oa-cut-rigidity/VERIFICATION.md) | Lean，坐标分解达到支撑大小 | Lean，两格及三格误差下界（任意偶数阶） | 原 Lean 4.19.0 证明包保留；[4.37.1 迁移及四项独立题面](supplements/oa-cut-rigidity/lean437/README.md)，包含任意字母表转移和 OLS3 推论 |
| [有向三角形](#directed-triangles) | Lean，双块、三块和多块的充分条件 | Lean，三层例子及判据取等 | 一般三块和无条件的任意多块仍未解决 |
| [无缩放降秩](Unscaled-Rank-Saving.md) | Lean，所有 $`r\ge3`$ 的有理对角型目标 | Lean，高度与误差匹配，位数有缺口 | 主定理含原坐标下界及异或推论。有限精度参数另有分项证书；[自适应星形障碍](Unscaled-Rank-Saving.md#adaptive-star-obstruction)仅有独立复核的纸面证明 |
| [降秩定理 A、B](#rank-saving-law) | Lean，复 CP 分解和网格 | Lean，A 的三项下界及 B 的高度下界 | Lean，复边界秩到展开，再回到原坐标 |
| [加权 Walsh 插值](Weighted-Walsh-Interpolation.md) | Lean，十五项有理节点构造与二进有理节点的一般构造 | Lean，七项、十五项与一般逐素数障碍 | 二进有理节点最小倍数已合并证明，参数对照见论文第 1、2 节 |
| [拉丁方](#latin-square) | Lean，有限阿贝尔群的渐近构造 | Lean，定量下界 | 证明包内的展开和极限步骤 |
| [等精度异或](#xor) | Lean，四分之三构造 | Lean，误差下界及两比特区间 | 证明包内的实数容差版本 |
| [圆锥曲线](#conics) | Lean，指定倍数和判别条件 | Lean，边界秩障碍 | 证明包内的四类秩，例外见下文 |
| [OLS3](#ols3) | Lean，六项构造与网格 | Lean，末轮 48 个输入的模运算。上游枚举仍靠复算包 | 从秩到切片、枚举完备性未闭合 |
| [S₃](#s₃) | Lean，系数恒等式和误差计数 | 16 位门槛由纸面证明和程序复算 | 复数秩解释与完整下界未形式化 |
| 两篇异或高度论文 | 纸面构造 | 原文的专门常数与严格误差下界未单独形式化 | 与新定理 A 的适用条件有别 |

默认检查的源码和原三篇证明包使用 Lean **4.37.1** 与 Mathlib **v4.37.1**，提交
`58f6e1abecd1dd1ec62c854c5c1d0aa266502bcf`。验证的是下列明确陈述，
不等于同行评审、首创审查，也不覆盖仓库里另外两篇异或张量手稿。

## 算术矩阵高阶降秩

[论文](supplements/yeo-rank-drops/Rank-Drops-Beyond-Two.md) · [复验说明](supplements/yeo-rank-drops/VERIFICATION.md) · [实际模型入口](supplements/yeo-rank-drops/src/YeoMain.lean)

独立固定版本 Lean 4.34.1 补充包：25 个干净目录复编的新模块，219 个定理对象独立内核重放，310 个新声明，仅标准公理；相关原论文依赖实际复编。不是默认 4.37.1 CI 的覆盖范围。仅证实文中明确的下界和部分精确最优区间。[后续高精度论文](supplements/yeo-rank-drops/High-Precision-Extensions.md) 已有独立数学复核及精确复算，但未纳入以上形式化统计。[后续补充验收](supplements/yeo-rank-drops/VERIFICATION.md#high-precision-addendum)新增 3 模块：实际模型严格下界、条件标量推论及整数筛选；合计 28 模块、233 个定理对象另行内核重放通过。新增一般矩阵论证仍非端到端形式化。[三次降秩补充](supplements/yeo-rank-drops/VERIFICATION.md#three-drop-refinement)再增加有限整数筛选及扭结上界标量估计两模块：合计 30 模块、243 个定理对象内核重放；矩阵论证尚未端到端形式化。[终端链补充](supplements/yeo-rank-drops/VERIFICATION.md#terminal-chain-obstruction)进一步核验有限参数范数门槛和删坐标整数不变式，不是终端链矩阵证明。
## 多切面精度保护

[论文](supplements/oa-cut-rigidity/Simultaneous-Cut-Rigidity.md) · [证明范围与复验命令](supplements/oa-cut-rigidity/VERIFICATION.md) · [复编日志](supplements/oa-cut-rigidity/SUPPLEMENT-REPLAY.log)

独立补充包使用 Lean 4.19.0，包含 21 个干净目录复编的模块，两条普通复 CP 最小秩定理端到端验证（四阶及以上）。四阶包含 625 个相等模式的内核检查和任意字母表的符号转移；原版保留，历史 CI 不覆盖 4.19.0 补充包。新版 [Lean 4.37.1 迁移](supplements/oa-cut-rigidity/lean437/README.md)以单独、可直接阅读的题面陈述完整数组和部分码的两条严格能量阈值，23 个模块（21 原模块、题面、解答）均已经空目录编译及逐模块内核复验。独立审查证据：[审查](supplements/oa-cut-rigidity/lean437/evidence/independent-audit.md)；[完整日志](supplements/oa-cut-rigidity/lean437/evidence/independent-v2-replay.log)。迁移是复现能力提升，不是新增数学结论。

## Directed triangles

[Three-part paper](CH-Three-Parts.md) · [三块情形中文论文](CH-Three-Parts.zh-CN.md) · [前篇英文版](CH-Partitions.md) · [前篇中文版](CH-Partitions.zh-CN.md) · [源码索引](lean/README.md#directed-triangles)

图论部分有 116 个默认检查的 Lean 模块，271 个公理报告。`CH.Oriented` 排除自环和双向边，`CH.MinThird` 表示对每个顶点，出度的三倍至少为全图顶点数。`CH.VT` 仅要求诱导子图顶点传递。结论 `¬ CH.Free R V` 表示存在有向三角形。

### 两个顶点传递块加三个任意顶点

[English paper](CH-Three-Extra.md) · [中文论文](CH-Three-Extra.zh-CN.md) · [模块与依赖](lean/README.md#three-arbitrary-extra-vertices)

| 范围 | Lean 入口 | 结论 |
| --- | --- | --- |
| 总阶至少 66 | [CH.three_extra_quotients](lean/CHBothQuotients.lean) | 两块都必须能分解。交换后，第一块的子块大小被四整除，第二块可取至多 67 点的商图。另有[至多 13 点的商图](lean/CHForcedQuotient.lean)出现在至少一侧 |
| 总阶至少 66 | [单块扩张、素数、少于 28 点和数值判据](lean/CHBothQuotients.lean) | 只需一块满足对应条件。四倍与五倍族由 `CH.triangle_four_five` 直接证明。论文中的 76、95 点循环构造为说明性例子 |
| 总阶恰为 66 | [CH.Remainder.TwoQuotients.at_66](lean/CHBothQuotients.lean) | 由结构定理推出两块大小为 28 和 35、内部度数为 9 和 11、商图各有七个顶点。随后由 [CH.triangle_three_extra_66](lean/CHSixtySix.lean) 排除该组合 |
| 66 至 74 点 | [CH.triangle_three_extra_66_to_74](lean/CHThrough74.lean) | 无须扩张、同阶、同度或外部密度输入。合并至多 65 点时，`CH.triangle_three_extra_through_74` 显式使用下文的独立密度结果。`CH.Remainder.possible_at_75` 仅验证大小判据接受 40 和 32 |
| 75 至 98 点 | [从图到判据](lean/CHCutReduction.lean)、[七组大小](lean/CHCutOrders.lean)、[逐组排除](lean/CHCutArithmetic.lean) | 在一处汇点和一处达到调整后平均值的点同时计数。[共同后继](lean/CHWitnessEscape.lean)必须避开[一个额外子块](lean/CHFourWitness.lean)的条件排除了 40 与 32、52 与 32 两组 |
| 66 至 98 点及合并结论 | [CH.triangle_three_extra_66_to_98](lean/CHThrough98.lean) | 不使用外部密度输入。合并全部小阶的 `CH.triangle_three_extra_through_98` 显式使用 `Forcing 16933 50000`。`CH.Remainder.cut_test_at_99` 只验证两行数字满足简化判据，未构造反例 |
| 合并全部阶数 | [CHThreeExtraAllOrders.lean](lean/CHThreeExtraAllOrders.lean) | 仅合并小阶时使用显式前提 `Forcing 16933 50000`。下文的独立构建证明这一前提，默认检查不编译上游证书 |

### 大小不同的群体与有限阶结论

[English paper](CH-Finite-and-Unequal.md) · [中文论文](CH-Finite-and-Unequal.zh-CN.md)

| 论文 | Lean 入口 | 核验范围 |
| --- | --- | --- |
| 第 1、2 节 | [入度上界](lean/CHInCap.lean)、[双重计数](lean/CHSingleCount.lean)、[整数比较](lean/CHSingleArithmetic.lean)、[CH.triangle_small_third](lean/CHSmallThird.lean) | 两块各自非空、顶点传递，大小和度数任意。额外一或两点均成立。三点仍有参数条件，另见[稠密情形](lean/CHDenseThird.lean)和[整数比较](lean/CHDenseArithmetic.lean) |
| 定理 1A | [CH.three_extra_reduction](lean/CHThreeExtra.lean)、[余二情形](lean/CHResidueTwo.lean)、[加强分离](lean/CHCut.lean)、[三的倍数](lean/CHSharpThird.lean) | 三点情形的反例必须在交换两块后满足文中的度数、整除性与顶点连边条件。其余分支见[差额至少八](lean/CHHighDeficit.lean)、[差额五](lean/CHDeficitFive.lean)、[差额二](lean/CHDeficitTwo.lean) |
| 第 3 节 | [CH.triangle_remainder_budget 和 CH.triangle_arbitrary_third](lean/CHArbitraryThird.lean) | 第三块任意大，需满足文中数值判据。第二块无须正则。[无穷族](lean/CHLargeObstruction.lean)验证第一块、参数应用与出度算术，[具体奇偶连边](lean/CHLargeExample.lean)验证了全图定向、出度门槛及三角形存在性 |
| 第 4 节 | [共同估计](lean/CHUneven.lean)、[一个小块](lean/CHUnevenOne.lean)、[两个小块](lean/CHUnevenTwo.lean)、[汇总](lean/CHRounded.lean) | 最大块大小等于向上取整的门槛，允许大小和内部度数相差一或二，仍需相应的边界下界 |
| 第 5 节 | [余数](lean/CHArithmetic.lean)、[整除检验](lean/CHWeakArithmetic.lean)、[取等结构](lean/CHAtomTight.lean)、[自同构](lean/CHAtomOrbit.lean)、[商图](lean/CHAtomQuotient.lean)、[充要条件](lean/CHLex.lean) | 16、18、18 点的特例见第 4 节汇总文件。扩张失效的充要条件限于无三角形的顶点传递块，大小为 $`3r+u`$，其中 $`1\le u\le3`$ |
| 第 6 节 | [CH.forcing_shift](lean/CHPower.lean)、[CH.finite_transfer](lean/CHFiniteTransfer.lean) | 主检查证明一般门槛转换和有限阶算术，密度定理是显式前提 |

**单独构建的外部定理。** [Finite.lean](supplements/ch96a/Finite.lean) 以 [Anders Houlberg 的证明](https://github.com/joangorting/ainders-caccetta-haggkvist-96a-palomar/tree/8e45dce68bef02c196f1c9ee8a7b311cd7a301df)中的 `CH96a.exists_directed_triangle` 为输入，消去第 6 节的前提。上游版本固定为 Lean 和 Mathlib 4.36.0。使用 Git、elan、Python 3.9 或更高版本及网络连接，从本仓库根目录运行以下命令。重建上游证书可能耗时较长。

```bash
bash supplements/ch96a/check.sh
```

[复验脚本](supplements/ch96a/check.sh) 在临时目录获取固定提交，构建 `Solution`，然后编译和重放本仓库的 `CHBase`、`CHPower`、`CHFiniteTransfer` 与 `Finite`，逐项核验公理依赖。最后一份文件的五项报告和上游代码不计入默认检查。默认 GitHub Actions 不执行这份脚本。前五节不引用该证书。

### 三块情形与第二邻域

| 论文 | Lean 入口 | 核验范围 |
| --- | --- | --- |
| 定理 A | [CH.triangle_three_expanding_all、CH.triangle_three_prime_all](lean/CHFullDegree.lean) | 三块等大，内部出入度同为 $`r`$，满足扩张条件。无额外度数上界，无跨块连边假设。素数阶顶点传递时自动扩张 |
| 第 2 节匹配论证 | [违反上界的方向](lean/CHIsolated.lean)、[第一项上界](lean/CHMissing.lean)、[第二项上界](lean/CHMissingOut.lean)、[Hall 匹配及求和](lean/CHDenseMatch.lean) | 两个总数各至多为 $`r^2`$，匹配却迫使两者之和至少为 $`(2r+1)(r+1)`$ |
| 第 2 节例子 | [CH.Example.nonexpanding](lean/CHNonExpanding.lean) | 16 点图顶点传递且无有向三角形，内部出入度为 5，扩张条件不成立。39 点示例只作说明，未单独形式化 |
| 第 1、2 节 | [CH.expands_prime、CH.incoming_expand](lean/CHPrime.lean)、[CH.no_opposite](lean/CHOpposite.lean)、[CH.Triple.tight](lean/CHTight.lean)、[CH.Triple.strict_in](lean/CHStrict.lean)、[CH.clash](lean/CHClash.lean) | 素数阶扩张、一个方向的入度上界、计数取等、严格不等式以及邻域相交 |
| 较早的充分条件 | [CH.triangle_three_expanding](lean/CHQuarter.lean)、[CH.triangle_three_contact](lean/CHContact.lean) | 前者要求 $`4r\le m+2`$，后者对不向某块发边的点有入度约束。上面的定理 A 去掉了这些限制 |
| 定理 B | [CH.triangle_singleton、CH.triangle_two_extra](lean/CHSingleton.lean) | 两个内部度数为 $`r,s`$ 的顶点传递块大小为 $`3r+1,3s+1`$，外加任意一或两点。无需第二邻域定理 |
| 定理 C | [局部估计](lean/CHBalance.lean)、[CH.triangle_three_balanced、CH.triangle_small_remainder、CH.triangle_up_to_five](lean/CHThreeBalance.lean)、[CH.triangle_three_ceiling_general](lean/CHCeiling.lean) | 不等大块的出度下界与三块的上界推论，去掉前篇三块判据的方向标记和大点集连边要求 |
| 附录 | [CH.seymour](lean/CHSeymour.lean)、[入度判据](lean/CHRegular.lean)、[应用](lean/CHThreeBalance.lean) | 第二邻域定理采用已有证明并独立形式化。所有使用见证的最终结论都在 Lean 中提供了见证。出处见[附录](CH-Three-Parts.zh-CN.md) |

### 前篇的分块判据

| 论文 | Lean 入口 | 核验范围 |
| --- | --- | --- |
| 第 1 节 | [CH.getBlocks](lean/CHAtom.lean)、[CH.vt_bound、CH.inner_expand](lean/CHBound.lean) | 最小边界分解、已知的顶点传递情形和块内边界估计 |
| 定理 1 | [CH.cut](lean/CHCut.lean) | 两个隔开集合各自大于剩余部分时的严格不等式 |
| 定理 2 | [CH.triangle_two_parts、CH.triangle_of_degree_cap](lean/CHParts.lean) | 双块之间任意连边。也允许一块只满足最大出度上界 |
| 定理 3 | [CH.degree_sequence_bound、CH.triangle_of_partition、CH.triangle_with_exceptions](lean/CHParts.lean) | 出度序列的必要条件、分组上界和允许例外的充分条件 |
| 定理 4 | [CH.short_route](lean/CHRoute.lean)、[CH.triangle_three_cycle](lean/CHThree.lean)、[CH.triangle_of_destinations](lean/CHFlow.lean) | 任意有限多块。每块指定一个目标，块中所有点只计本块及目标块就达到全图门槛 |
| 第 5 节 | [构造](lean/CHExample.lean)、[三角形刻画和任意两层无三角形](lean/CHTriangles.lean)、[出度与等号](lean/CHSharp.lean) | 全参数证明两个判据在该划分上的局限。全图含三角形 |
| 定理 5 | [CH.high_count](lean/CHCount.lean)、[CH.high_pair](lean/CHHigh.lean)、[CH.triangle_of_quotient 和两个推论](lean/CHLift.lean) | 等大块的出度分布和连边条件。分别验证三块和编号图可分为两组的任意多块情形 |
| 第 6 节应用 | [CH.Example.spread_next](lean/CHSpreadExample.lean)、[CH.Example.detected](lean/CHApply.lean) | 连续平移的集合增长，以及直接调用定理 5 检测第 5 节的三层图 |

从仓库根目录按下列命令可检查根目录和 lean 子目录中的源码。假定相邻目录 `mathlib4` 是上述固定提交，且已安装对应 Lean 版本。

```bash
MATH_DIR="$PWD"
cd ../mathlib4
lake exe cache get
lake env python3 -I "$MATH_DIR/verify_lean.py"
```

## Latin square

[拉丁方张量的秩稳定性](Latin-Square-Tensor-Rank.md)

- `LatinTheorem.finite_tensor_bound_unscaled` 对应拉丁方论文定理 1：给定二进制网格、模误差和 Frobenius 误差，验证复 CP 秩的定量下界。
- `LatinMatrix.finite_rank_bound` 对应引理 2 的单个矩阵下界。
- `LatinSharp.group_power_limits`、`LatinSharp.grouped_power_entries` 对应推论 3：在文中极限条件下，有限阿贝尔群的群表张量幂达到该首项下界。

## XOR

[等精度异或张量论文](XOR-Tensor-Rank-at-Equal-Precision.md)

- `XorMain.theorem_one_construction`：对应 *XOR Tensor Rank at Equal Precision* v1.1 定理 1 的构造部分，至少两位，$`q\ge 7`$，秩至多精确秩的四分之三。
- `XorRealInterval.original_lower`：对应同一定理的一般下界，使用实数误差容差，不要求近似张量对称。
- `XorRealInterval.original_endpoint`、`XorRealInterval.eta_original_bound`：对应两位、$`q\ge 8`$ 时的精确最小秩区间及构造的误差上界。

## Conics

[圆锥曲线论文 v1.1](Conics-and-Two-Error-Rank-v1.1.pdf)

- `ConicsClassification.theorem_one`、`ConicsClassification.theorem_one_all_four_ranks`：对应 v1.1 定理 1，在较低的充分精度门槛下，按整数平方和判据分别得到 3 或 4。包括有理、实数、复数 CP 秩和复边界秩；没有对整数修正大小加上额外的下界假设。
- `ConicsSharpObstruction.zero_pair_sharp`：对应证明中的强形式障碍。下界在复边界秩下成立，不靠假设有理分解。
- `ConicsTheoremTwo.theorem_two`：对应 v1.1 定理 2。光滑性用 Pfaffian 二次型的极化形式非退化来表达。构造适用于某个正整数的所有固定正倍数；下界对每个固定正整数倍成立。精度从各自的充分阈值起算。
- `ConicsPrecision.matched_corollary_five` 和 `ConicsPrecision.unequal_corollary_five`：对应推论 5 的两条下界，在光滑且圆锥曲线无有理点的原设定下成立。Lean 使用等价的缩放误差 `C = P E` 表述；没有宣称存在匹配的上界。

第 9 节关于固定误差倍数的稳健性说明、个别参数的二进制整除特例，以及第 10 节示例，仍按正文的数学证明或直接计算核对，不计作独立的 Lean 定理。

## OLS3

[新版论文](OLS3-Exact-Rank.md)的六项构造和部分下界步骤已通过 Lean 4.37.0，并在 [4.37.1 下从源码重验](lean/README.md)。见[证书与复验说明](OLS3-Verification.zip)。检查包括任意正整数尺度（含所有二进制精度）的复数六项外积分解、81 格的整数网格恒等式、误差平方和 9、六阶 Pfaffian 与行列式恒等式，以及 48 个终筛输入的有限模运算证明。终筛输入可从完整复算生成，逐字节重建。上游枚举覆盖性、张量秩与切片条件之间的数学归约，以及完整精确秩定理尚未端到端形式化。

[原始复算包](OLS3-Reproduction.zip)已重跑全部阶段，并用独立程序复核末端。$`q\ge3`$ 的最终候选为零；$`q=2`$ 有四个未排除残差轨道，$`q=1,2`$ 的精确秩尚未确定。几何与整数论证没有被脚本输出替代。

## S₃

独立证书 [S3SixTerm.lean](S3SixTerm.lean) 已用 Lean **4.37.1**（无需 Mathlib）核验：

- `sixTermCoefficientIdentity`：在 $`\mathbb{Z}[W]/(W^2+W+1)`$ 中，六项构造按 $`Q`$ 的三个次数逐项系数相等。
- `residualHasEighteenUnits`：缩放后的小误差恰有 18 个单位条目。

运行 `lean S3SixTerm.lean`。未使用 `sorry` 或 `native_decide`。复数 CP 秩解释、精确下界及 [16 位充分门槛](S3-Precision-Threshold-16.md) 不属于这个 Lean 证书；下界可用独立的整数和模运算脚本复算。

## 原三篇从源码复验

本节适用于拉丁方、等精度异或与圆锥曲线。原三篇的证明包含 109 个 Lean 源文件，单独复验。

把证明包解压，分别准备指定版 Lean 和 Mathlib。让 `lean --version` 与
`lake env lean --version` 都显示 4.37.1；在 Mathlib 目录执行 `lake exe cache get`。
若缓存没有以下模块，执行：

```sh
lake build Mathlib.LinearAlgebra.Matrix.DualNumber Mathlib.LinearAlgebra.BilinearForm.TensorProduct Mathlib.Analysis.Matrix.Normed
```

然后在证明包解压目录执行：

```sh
python3 replay-source.py --mathlib /path/to/mathlib --src sources --out replay --jobs 2 \
  --entry LatinTensorTheorem LatinSharpness XorMain XorRealInterval \
  ConicsTheoremOne ConicsRankMeaning ConicsTheoremTwoFinal ConicsPrecisionSmooth
```

脚本从源码依照导入顺序构建，并保留逐模块日志。请用一个新的 `--out` 目录做干净复验。

## Rank Saving Law

[论文与证明](Rank-Saving-Law.md) · [从源码复验](check_rank_saving.sh) · [独立整数检查](verify_rank_law.py)

**无缩放主定理及定理 A、B 已通过 Lean 4.37.1 核验。** 使用 Mathlib v4.37.1。在最初统一检查验收时，根目录和 [lean 目录](lean/README.md)的 138 个源码模块从空的临时目录构建，编译时将警告视为错误，再用 `leanchecker` 逐个重放。408 个列出公理依赖的入口仅报告 `propext`、`Classical.choice`、`Quot.sound`。这些检查验证形式命题的推导，首创性及学术评价仍需独立审查。

### 复验

在 Linux 或 macOS 上安装与仓库版本匹配的 Lean，准备 Mathlib v4.37.1 的检出目录。保留仓库根目录及 lean 子目录的所有 Lean 文件、[统一检查器](verify_lean.py)和脚本。以下示例假设当前目录为 MATH，Mathlib 是相邻目录。

```bash
MATH_DIR="$PWD"
cd ../mathlib4
lake exe cache get
lake env bash "$MATH_DIR/check_rank_saving.sh"
python3 "$MATH_DIR/verify_rank_law.py"
python3 "$MATH_DIR/check_weighted.py"
python3 "$MATH_DIR/check_unscaled.py"
```

检查器将当前清单中的源码复制到新的临时目录，验证后自动清理。当前配置数量见中英文首页；此处的 138 模块、408 条报告是原始验收快照。它扫描占位证明、自定义公理与原生决策调用，按依赖顺序编译，并匹配每条公理报告的行号和名称。压缩包内的源码不在自动检查范围内。

`verify_rank_law.py` 独立检查 30 个多项式张量、46,800 个坐标和 140,400 次网格条件，并复算三比特实例的七种余数。`check_weighted.py` 检查加权模板的系数与四比特网格。`check_unscaled.py` 用整数算术检查两组无缩放构造的 25 个样本，共 54,016 个坐标，并计算有限域展开秩。仅复验旧版有理计算时，`RankSavingLaw.lean` 可单独用 Lean 4.37.1 和 Std 编译。

### 证明入口

| 源码 | 主要入口 | 核验内容 |
| --- | --- | --- |
| [Unscaled.lean](lean/Unscaled.lean) | `Saving.NoScale.unscaled`、`unscaledXor`、`xorSeven`、`xorFifteen` | 原目标的完整上、下界命题及充分高精度时的秩。小数位只给区间 |
| [UniformBlocks.lean](lean/UniformBlocks.lean) · [NoScaleBase.lean](lean/NoScaleBase.lean) | `Saving.uniformBlocks`、`Saving.NoScale.build` | 在保持目标不变的条件下构造整数输入与整数高次系数，控制误差 |
| [NoScaleCore.lean](lean/NoScaleCore.lean) | `Saving.NoScale.grid`、`roundCP` | 网格指数和舍入误差，保留等输入分解 |
| [CenteredBounds.lean](lean/CenteredBounds.lean) · [RankCertificate.lean](lean/RankCertificate.lean) | `Saving.Centered.dataSeven`、`dataFifteen`、`entrySeven`、`entryFifteen`、`Saving.borderCertificate` | 两组节点整性与数值界、给定输入界和系数界的逐项估计、通用边界秩证书。第 4 节将引理用于特定异或公式的连接步骤仍在纸面 |
| [GridPenalty.lean](lean/GridPenalty.lean) | `Saving.Template.Walsh.walshGridPenalty` | 给定投影系数以指定速率接近非二进有理极限时的位数障碍。第 5 节的具体代入见论文 |
| [WeightedSuffices.lean](lean/WeightedSuffices.lean) · [WeightedMinimal.lean](lean/WeightedMinimal.lean) | `Saving.WalshScale.weightedScale`、`weightedMinimum` | 对二进有理节点，原加权模板内最小倍数的整除证明和构造 |
| [RankSavingBlocks.lean](RankSavingBlocks.lean) | `Saving.theoremA`、`Saving.theoremB` | 原始秩、分块构造、复 CP 分解、网格、相对 Frobenius 误差、临界高度和更小秩的排除。定理 A 还给出误差与位数的匹配下界 |
| [RankSavingBounds.lean](RankSavingBounds.lean) | `Saving.borderCap`、`Saving.rationalLower` | 由复边界秩推出展开秩限制。通过整数变基、行列式体积、重根及模二论证，在原坐标得到统一的有限不等式 |
| [RankSavingScale.lean](RankSavingScale.lean) | `Saving.WalshScale.xorSharp` | 任意比特数的 Walsh 展开、阶乘分母、网格平移，以及把固定缩放降到阶乘的奇数部分 |
| [RankSavingXor.lean](RankSavingXor.lean) | `Saving.Xor.optimal45`、`Saving.Template.template45`、`Saving.Template.templateFactorial` | 45 倍实例的三项量级和七项最优性。对一个满足 Walsh 正交条件的模板块，直接从原坐标整性推出缩放的必要条件 |
| [RankSavingWeighted.lean](lean/RankSavingWeighted.lean) | `Saving.Template.weightedObstruction` | 从整性与加权公式推出 45、1,576,575 的整除限制，及二进有理节点的平方整除条件 |
| [RankSavingFour.lean](lean/RankSavingFour.lean) | `Saving.Four.optimalFour` | 15 项有理节点构造、原坐标的网格、三个量级与充分大精度下的秩 |
| [RankSavingLaw.lean](RankSavingLaw.lean) | `RankSaving.rankSaving`、`sevenIff`、`xor45`、`sevenProducts` | 任意互异有理节点的插值消去、七节点权重条件的充要判据，以及具体实例的逐坐标整性和七项分解 |

### 如何对照论文

源码把第一输入放在最后一个参数，即 `T y z i` 对应 $`T_{iyz}`$。取 $`r=n+1`$、$`m=l(n+1)`$、$`Q=2^q`$、$`x=Q^{1/r}`$。高度用任意满足 $`H\ge1`$ 且逐项覆盖 $`|B|`$ 的上界表示，因此结论也适用于最小的这类上界。相对误差用交叉相乘的 Frobenius 范数不等式表达。下界甚至允许省去 $`QA`$ 整数这一条件。

- `Saving.NoScale.matched` 直接在 $`T`$ 上给出 $`p\le\min(q,3\lceil q/r\rceil)`$ 及相同两项预算，`tight` 同时排除更低的复边界秩，后者只对充分大的 $`q`$ 保证。`unscaled` 无需目标本身逐项为整数。
- `attainable`、`rounding` 给出一个固定常数 $`C`$ 和所有 $`q\ge6`$ 的分解，满足 $`H\le Cx`$、$`x\varepsilon\le C`$、$`p\le 2\lceil q/r\rceil`$。
- `heightLaw` 给出误差足够小时的 $`x\le WH`$，并在任意固定临界预算 $`H\le Mx`$ 下排除边界秩 $`m-1`$ 及以下。
- `precisionLaw` 在 $`H\le Mx`$ 时给出 $`1\le Wx\varepsilon`$。若还满足 $`x\varepsilon\le M`$，则对每个可用的网格指数 $`p`$ 有 $`2q\le r(p+a)`$。$`W,a`$ 与 $`q`$ 无关。
- `WalshScale.shifted` 给出另一套网格。若需吸收 $`2^s`$，则 $`q\ge6+5s`$ 足够，位数为 $`s+2\lceil(q+s)/r\rceil`$。三比特中心化节点另有更小的构造门槛 $`q\ge15`$。

**边界**　定理 B 对一般循环块只给出误差和位数的上界。45 倍的必要性已推广到[加权模板](Weighted-Walsh-Interpolation.md)，形式化按单个正交块陈述。构造可用于 $`q\ge15`$，七项最优性只保证对充分大的 $`q`$ 成立。[后续定理](Unscaled-Rank-Saving.md)已在模板之外去掉固定缩放，仍未判定一般无缩放分解的最优位数或所有有限 $`q`$ 的最优秩。[定理 4、5](Unscaled-Rank-Saving.md#adaptive-star-obstruction)限制自适应的平衡互素星形分解，并非一般 CP 位数下界；纸面证明已独立复核，使用 Schlickewei 子空间定理，未增加 Lean 声明或证书。

[Quarter-grid three-drop closure](supplements/yeo-rank-drops/Q31-Closure.md): complete lower bound at b=2,k=3 by independently reviewed written proof. [Four new arithmetic checks](supplements/yeo-rank-drops/VERIFICATION.md#q31-closure) increase the separate pinned replay to 32 modules and 252 theorem objects, without claiming a complete machine-checked matrix proof.

[General polynomial transfer kernel](supplements/yeo-rank-drops/high-precision-lean/TorsionKernel.lean) is also a verified concrete integer-matrix implication. Final separate replay: 33 modules, 256 theorem objects, 348 declarations. The complete d=4,k=3 written proof still has unformalized group order and structural matrix steps.

[General structural extension](supplements/yeo-rank-drops/Uniform-Saturation-and-Structure.md) adds exact matrix projection energy lemmas (34 modules, 260 replayed theorem objects in the independently pinned package). General improvements to the plateau and the SCC/attachment theorems remain independently audited written proofs.

[Stacked-volume threshold](supplements/yeo-rank-drops/Stacked-Volume-Threshold.md) improves d=4 all-k saturation to q≥38 in independently audited writing. [TransposeTorsion.lean](supplements/yeo-rank-drops/high-precision-lean/TransposeTorsion.lean) proves four concrete integral-matrix kernel/transfer lemmas, including the actual noncommuting left multiplier. Pinned replay: 35 modules, 266 distinct theorem objects, 359 declarations. The spectral volume bound and group order argument are not yet Lean-formalized.

[General stacked-volume thresholds](supplements/yeo-rank-drops/General-Stacked-Thresholds.md) extends the written bounds to d=8,q≥206 and d=16,q≥1056, with exact scalar certificates. No extra Lean theorem objects are counted.

[Filtered stacked-volume refinement](supplements/yeo-rank-drops/Filtered-Stacked-Thresholds.md) improves the written bounds to d=8,q≥205 and d=16,q≥1055. [StackedVolume.lean](supplements/yeo-rank-drops/high-precision-lean/StackedVolume.lean) verifies the exact real scalar logarithmic inequality via log tangents. Pinned replay: 36 modules, 267 theorem objects, 360 declarations; only standard axioms. Not the full matrix proof.

[Joint-volume interval certificate](supplements/yeo-rank-drops/Joint-Volume-Interval-Certificate.md) proves d=4,q≥37 all-k saturation with written mathematical reduction and exact BigInt interval verification. No additional Lean theorem objects counted; the full finite-domain argument is not Lean formalized.

[Semisimple-zero saturation](supplements/yeo-rank-drops/Semisimple-Zero-and-Q36-Obstacle.md) and [discrete structural reductions](supplements/yeo-rank-drops/Discrete-Structural-Reduction.md) add independently reviewed subclass/structural proofs with exact scalar and Smith-minor certificates. General q36 remains open. No new Lean theorem objects are counted for these written arguments.

[Cyclotomic spectral charge](supplements/yeo-rank-drops/Cyclotomic-Spectral-Charge.md), [nilpotent-primary subclasses](supplements/yeo-rank-drops/Nilpotent-Primary-Subclasses.md) and [SCC composition](supplements/yeo-rank-drops/SCC-Primary-Composition.md) are independently audited written/computer-assisted arguments, with exact scalar interval certificate. [BernoulliKL.lean](supplements/yeo-rank-drops/high-precision-lean/BernoulliKL.lean) passed separate pinned compilation twice; full combined 37-module replay was interrupted. Latest completed combined count remains 36 modules and 267 theorem objects.

[Norm-aware truncated torsion](supplements/yeo-rank-drops/Norm-Aware-Truncated-Torsion.md), [richer cyclotomic bound](supplements/yeo-rank-drops/Rich-Cyclotomic-Spectral-Charge.md), [bounded-orbit valuation](supplements/yeo-rank-drops/Bounded-Orbit-Threshold.md) and [method obstruction](supplements/yeo-rank-drops/Cyclotomic-Method-Gap.md) are independently reviewed written or computer-assisted proofs. The new ideal saturation threshold is restricted to the stated Gram-invariant/locally semisimple conditions, not the unrestricted conjecture. No added joint Lean replay count.

[Rank–norm dual q36 theorem](supplements/yeo-rank-drops/Rank-Norm-Dual-Q36.md) improves unconditional d=4 saturation through independently reviewed mathematical reductions and a standalone exact BigInt interval certificate. The full matrix and interval proof is not Lean formalized; combined replay count remains 36 modules / 267 theorem objects.

[Valuation-residual local criterion](supplements/yeo-rank-drops/Valuation-Residual-Block-Criterion.md) and [cyclotomic trace resource](supplements/yeo-rank-drops/Cyclotomic-Trace-Resource.md) are independent reviewed written proofs, with exact matrix and rational certificates. They enlarge conditional scope and give a new pruning inequality; they do not prove the unrestricted q35 result.

[Stronger cyclotomic trace resource](supplements/yeo-rank-drops/Cyclotomic-Trace-Strong.md), [normalized q35 spectral coefficient](supplements/yeo-rank-drops/Q35-Normalized-Spectral.md), and [joint entropy / LP bounds](supplements/yeo-rank-drops/Joint-Entropy-LP-Resources.md) are independently reviewed mathematical inequalities. The scalar interval certificate has zero unresolved boxes (9,565 visits); the full q35 matrix proof has not completed exact parameter coverage. No added Lean count.

[Composed-resultant trace](supplements/yeo-rank-drops/Composed-Resultant-Trace.md) has independently audited mathematical reduction and exact scalar certificate (70,797 nodes, 35,399 terminals, zero unresolved). Improves a necessary q35 constraint only. No new Lean count.

[Exceptional-orbit tradeoff](supplements/yeo-rank-drops/Exceptional-Orbit-Trace.md) has an independently audited exact scalar certificate (112,569 nodes, zero unresolved) and a written elimination of the exceptional orbit. The .665 coefficient applies to an adjusted LP variable, not universally to the true spectral trace. It does not solve q35. No new Lean count.

[Higher-power torsion and rank entropy](supplements/yeo-rank-drops/Higher-Power-Norm-Entropy.md), [bounded nilpotency subclass](supplements/yeo-rank-drops/Bounded-Nilpotency-Saturation.md), and [unrestricted d8 q203](supplements/yeo-rank-drops/D8-Q203-Higher-Power.md) are independently audited written/computer-assisted proofs. The exact q203 checker passes 38,259 nodes and zero unresolved boxes in separate V8 and native Node replay. No added Lean count.

[Rank-sensitive filtered transfer d8 q202](supplements/yeo-rank-drops/D8-Q202-Higher-Power.md), [d16 q1050](supplements/yeo-rank-drops/D16-Q1050-Higher-Power.md), [optimized d8 spectral coefficient](supplements/yeo-rank-drops/D8-Q202-Normalized-Auxiliary.md), and [joint multi-power entropy](supplements/yeo-rank-drops/Multi-Power-Joint-Entropy.md) have independent written mathematical review and, for the scalar/threshold claims, exact outward-arithmetic replays. No end-to-end new Lean coverage, no new combined Lean count.

[d16 q1049](supplements/yeo-rank-drops/D16-Q1049-Higher-Power.md) and [optimized d16 spectral coefficient](supplements/yeo-rank-drops/D16-Q1047-Normalized-Auxiliary.md) add independently audited written/computer-assisted theorems with exact native interval replay. No additional combined Lean theorem count.

[Universal adjacent-power entropy](supplements/yeo-rank-drops/Universal-Adjacent-Power-Saturation.md) and [independent Mirsky proof](supplements/yeo-rank-drops/Universal-Mirsky-Saturation.md) establish all-base dimension-independent sufficient saturation bounds with O(d) overhead by independently audited written analytic arguments; finite parameter comparisons are exact rational arithmetic. No new combined Lean count or ideal-cutoff proof.

[Quotient-chain entropy](supplements/yeo-rank-drops/Quotient-Chain-Nil-Entropy.md) and [universal sublinear precision gap](supplements/yeo-rank-drops/Universal-Sublinear-Precision-Gap.md) have independent mathematical review, including a stronger O(d^(7/8)b^(-1/8)+b²) additive overhead for b≥300. Analytic written proofs only, not additional Lean theorem objects.

[Universal fixed-point power saving](supplements/yeo-rank-drops/Universal-Fixed-Point-Power-Saving.md) extends the independent analytic proof to overhead O(d^(6/7)b^(-1/7)+b²) for b≥300. Independent mathematical audit passed; no numerical interval search or additional Lean count.

[Complete unrestricted d4 q35](supplements/yeo-rank-drops/Rank-Entropy-FM-Q35.md) proves exact all-k saturation with independently reviewed written math and a native whole-domain BigInt certificate of 591,711 nodes and zero unresolved. Independently audited exact frontier forest replay matches all counts. No end-to-end Lean proof or extra combined theorem objects.

[Strengthened norm-rank tangents](supplements/yeo-rank-drops/Strengthened-Norm-Rank-Tangents.md), [joint spectral-trace](supplements/yeo-rank-drops/Joint-Spectral-Trace-Resource.md), and [nested rank-three mixed entropy](supplements/yeo-rank-drops/Nested-Rank3-Mixed-Entropy.md) give independently audited q34 necessary inequalities. Exact native/V8 scalar certificate covers 7,239 nodes, zero unresolved; does not imply q34 or new Lean verification.

[Fixed fourth-drop q34](supplements/yeo-rank-drops/Q34-Fourth-Drop-Saturation.md) is an independently audited written/computer-assisted theorem; native and independent V8 complete exact forest runs agree (30,682 visits, zero unresolved). [Interpolation](supplements/yeo-rank-drops/Precision-Resource-Interpolation.md), [relaxation diagnostic](supplements/yeo-rank-drops/Q34-Rational-Relaxation-Witness.md) and [filtered +1-primary entropy](supplements/yeo-rank-drops/Filtered-Plus-One-Entropy.md) are separately reviewed written arguments. No end-to-end Lean verification or new combined Lean count.

[Fixed fourth-drop q33](supplements/yeo-rank-drops/Q33-Fourth-Drop-Near-Saturation.md) proves the one-unit gap 63≤F₄≤64 by independently audited written mathematics and complete exact E=62 replay (42,019 nodes); E=63 is incomplete. [Filtered +1 angle-volume](supplements/yeo-rank-drops/Filtered-Plus-One-Angle-Volume.md) and [nil-angle discontinuity](supplements/yeo-rank-drops/Nil-Filter-Angle-Discontinuity.md) are independently audited ordinary proofs. No extra Lean count.

[Robust nil-angle entropy](supplements/yeo-rank-drops/Robust-Nil-Angle-Entropy.md) has independent written mathematical review of the Harnack, rank-perturbation and entropy-budget arguments; no new Lean proof.

[Fixed fourth-drop q33 complete](supplements/yeo-rank-drops/Q33-Fourth-Drop-Saturation.md) uses independent written audits and a complete exact 16,415-node native/V8 forest with zero unresolved, plus prior E=62 coverage. [Near-reducing rank continuity](supplements/yeo-rank-drops/Near-Reducing-Rank-Continuity.md) and [regularized determinant angle bound](supplements/yeo-rank-drops/Robust-Nil-Angle-Regularized-Determinant.md) have independent written mathematical reviews, not new end-to-end Lean verification.

[Fixed fifth-drop q34 complete](supplements/yeo-rank-drops/Q34-Fifth-Drop-Saturation.md) has independently audited written reductions, an exact native/V8 48-degree Gram orbit table, and reuses the already independently verified identical R47,H3 normalized forest without extrapolation. [Three-log Gram](supplements/yeo-rank-drops/Three-Log-Gram-Resource.md) exact three-bracket scalar certificate independently reproduced, and [Poisson-angle improvement](supplements/yeo-rank-drops/Robust-Nil-Angle-Poisson.md) written proof independently audited. No new end-to-end Lean count.

[q34 rank-bounded subclass](supplements/yeo-rank-drops/Q34-Rank-Bounded-Subclass.md) independently audited mathematical parameter replacements, source and initial-domain coverage; full native and V8 exact replay identical (58,133 nodes, zero unresolved). All-drop statement conditional on rank X≤R; ordinary structural proof and exact certificate, no new end-to-end Lean count.

[Sixth-drop q34 complete](supplements/yeo-rank-drops/Q34-Sixth-Drop-Saturation.md) independently audited, exact native/hosted forests 9,539 and 27,490 zero unresolved. [Fourth-drop q32 lower 63](supplements/yeo-rank-drops/Q32-Fourth-Drop-Near-Saturation.md) independently audited structural exclusions and E=62 forest 16,517 zero unresolved. E=63 not proved. [Riccati angle](supplements/yeo-rank-drops/Robust-Nil-Angle-Riccati.md) independently reviewed written proof. No additional Lean count.

[Truncated two-adic root/resultant resource](supplements/yeo-rank-drops/Truncated-Root-Resultant-Resource.md), [pointwise singular-tail obstruction](supplements/yeo-rank-drops/Pointwise-Singular-Tail-Obstruction.md) and [full nil-entropy coefficient benchmark](supplements/yeo-rank-drops/Full-Nil-Entropy-Coefficient-Benchmark.md) are independently reviewed written mathematics, not new Lean theorem objects. Numerical LP exploration is not a certificate.

[Seventh-drop q34](supplements/yeo-rank-drops/Q34-Seventh-Drop-Saturation.md) independently reviewed structural proof and exact source; final four complete forests have 59,744 visits in separate native/V8 runs, zero unresolved. [Unfiltered nil-column factorization](supplements/yeo-rank-drops/Unfiltered-Nil-Column-Determinant.md) independently audited written mathematics with no new Lean count or unrestricted q34 closure.

[Local Gram surplus all algebraic multiplicities](supplements/yeo-rank-drops/Local-Gram-Surplus-All-Multiplicity.md) independently reviewed proof and exact rational elementary constant replay; [correlated-row integration](supplements/yeo-rank-drops/Q34-Correlated-Row-Integration.md) independently audited necessary-row derivation and outward endpoint treatment. No full new exact parameter search or Lean proof.

[Kernel discriminant and SCC/principal-block structural classes](supplements/yeo-rank-drops/Kernel-Discriminant-Rank-Bridge.md): independently reviewed ordinary lattice-volume and rank identities, using the established exact rank-bounded checker, not a new Lean proof. The wider fringe search remains unfinished.

[Kernel discriminant torsion penalty](supplements/yeo-rank-drops/Kernel-Discriminant-Torsion-Penalty.md), [sparse localization](supplements/yeo-rank-drops/Sparse-Residual-Localization.md) and [localized integral quotient](supplements/yeo-rank-drops/Localized-Integral-Quotient.md): independently reviewed ordinary mathematics. The exact native and hosted V8 point diagnostics match, including unexcluded points; no complete q34 parameter search or new Lean count.

[Enlarged q34 rank class](supplements/yeo-rank-drops/Q34-Rank-Ratio-101.md): audited exact three-stage segmented proof, final eight-root forest 45,480 visits, independent native/hosted equality, zero unresolved inside b1≤1.01. [Exact high Smith compression](supplements/yeo-rank-drops/Exact-High-Smith-Compression.md) and [quadratic localization](supplements/yeo-rank-drops/Quadratic-Localization-Bound.md) are ordinary independently reviewed proofs; no new Lean theorem count.

[Common-discriminant powers](supplements/yeo-rank-drops/Common-Discriminant-Powers.md), [nested D2](supplements/yeo-rank-drops/Nested-Discriminant-D2.md) and [all-power nested propagation](supplements/yeo-rank-drops/All-Power-Nested-Discriminant.md) independently reviewed ordinary proofs; exact native/hosted point diagnostics agree, not complete domain coverage or Lean.

[Projection residue rank classes](supplements/yeo-rank-drops/Projection-Residue-Rank-Classes.md), [common D1 affine resource](supplements/yeo-rank-drops/Common-D1-Affine-Resource.md) and [joint singular quotas](supplements/yeo-rank-drops/Joint-Singular-Discriminant-Quotas.md) are independently reviewed ordinary proofs. Two exact diagnostic scripts agree in native and hosted runs. No new whole-domain coverage or Lean theorem.

[Common discriminant partial layer](supplements/yeo-rank-drops/Common-Discriminant-Partial-Layer.md), [doubled first-power energy allocation](supplements/yeo-rank-drops/Doubled-First-Power-Discriminant.md) and [graph-normalized stack](supplements/yeo-rank-drops/Graph-Normalized-Eta0-Stack.md) are independently reviewed ordinary proofs. Exact rational point outputs match native/hosted V8. No full parameter-domain proof or Lean theorem count.

[Cross-denominator rank surplus](supplements/yeo-rank-drops/Cross-Denominator-Rank-Surplus.md) independently reviewed ordinary proof and explicit counterexample to an energy-only denominator bound. [Five-parameter exact local box](supplements/yeo-rank-drops/Q34-Coherent-Local-Box.md) uses static rational Farkas weights and outward caps, center and radius replay native/V8 identical. [Shared-log point diagnostic](supplements/yeo-rank-drops/Q34-Shared-Logs-Diagnostic.md) 148 exact checks and strict subsequent exclusion. Local closure only, no new Lean count.

[Projection angle leverage](supplements/yeo-rank-drops/Projection-Angle-Leverage.md) and [affine complement-cross bound](supplements/yeo-rank-drops/Affine-Projection-Angle-Leverage.md) independently audited ordinary proofs. [Second fixed outer point](supplements/yeo-rank-drops/Q34-Coherent-Local-Box.md#5-independent-second-fixed-outer-point) exact 19-row Farkas static replay native/V8 agree in all exact fields. No new full domain or Lean count.

[Reduced 4D boxes](supplements/yeo-rank-drops/Q34-Reduced-Four-Dimensional-Boxes.md): independently audited exact outward rows, static rational multipliers (15/22/17), native and V8 exact receipts match; 2 positive and 23 zero weighted left coordinates in each. [Gram Schur resultant](supplements/yeo-rank-drops/Gram-Schur-Resultant-Continuity.md), [total cross-rank discriminator](supplements/yeo-rank-drops/Total-Cross-Rank-Discriminant.md), [joint cancellation](supplements/yeo-rank-drops/Joint-Nested-Cross-Cancellation.md), and [rank-sensitive overlap](supplements/yeo-rank-drops/Rank-Sensitive-Projection-Overlap.md) are independently reviewed ordinary proofs. Joint-cancellation exact synthetic diagnostic independently replayed. No unrestricted q34 closure or new Lean theorem count.

[Effective Gram deficit ≤1 q34](supplements/yeo-rank-drops/Q34-Effective-Gram-One-Saturation.md): independent structural reduction, verified reuse of four earlier normalized domains without s/h assumptions, and final H6 exact replay 7,828 + 8,059 roots/visits, zero splits/pending, native and independent V8 exact counts match. [Active coupling hull](supplements/yeo-rank-drops/Active-Cross-Coupling-Hull.md) independently audited ordinary proof. All dimensions/drop counts under stated class conditions only; no new Lean count.

[Direct active-lattice volume](supplements/yeo-rank-drops/Direct-Active-Lattice-Volume.md) independent ordinary-mathematics audit, two exact point diagnostics match native/hosted; four local static box replays (12/12/12/11 rational support rows) independently match all exact fields. [Joint Gram energy/defect](supplements/yeo-rank-drops/Joint-Gram-Energy-Algebraic-Defect.md) independently reviewed written proof. No full-domain closure or new Lean objects.

[Reverse active-lattice propagation](supplements/yeo-rank-drops/Reverse-Active-Lattice-Propagation.md) and [active cross-rank entropy](supplements/yeo-rank-drops/Active-Cross-Rank-Entropy.md): independent written proof audits, including arithmetic determinantal divisors, endpoints and no double-counting of transfer losses. [Effective Gram deficit ≤2 and unit rank surplus](supplements/yeo-rank-drops/Q34-Effective-Gram-Two-Unit-Excess.md): independently audited reduction and exact native / hosted replay of 7,828 + 8,059 roots, 16,465 visits, 289 subdivisions, zero pending. No added Lean count or unrestricted q34 claim.

[High-ratio q34](supplements/yeo-rank-drops/Q34-High-Rank-Ratio.md): complete exact native/hosted replay, 19,087 visits, 9,543 subdivisions, zero pending. Independent audit corrected the zero-step horizon endpoint before publication and verified the compact domain and interval charges. [Rational reverse two-log](supplements/yeo-rank-drops/Reverse-Rational-Two-Log.md), [half-root-sensitive Gram](supplements/yeo-rank-drops/Half-Root-Active-Rank-Three-Log.md), [full-Gram Schur resultants](supplements/yeo-rank-drops/Active-Half-Root-Schur-Resultant.md) independently audited written proofs; no added Lean or general q34 claim.

[Effective Gram deficit ≤2 q34](supplements/yeo-rank-drops/Q34-Effective-Gram-Two-Saturation.md): independent structural proof and exact source audit; remaining 107 tuple forests, 10,421 roots, 39,679 visits, 14,629 splits, no pending; native Node and independent V8 all 107 receipts exact. No added Lean count.


[Square support count addendum](supplements/yeo-rank-drops/VERIFICATION.md#square-support-new-gram-and-cofactor-height): [StarSupportCounts.lean](lean/StarSupportCounts.lean), nine conditional piece/list/counting and aggregate-inference theorem reports, Lean 4.37.1 compiler and kernel replay verified with standard axioms only. This does not formalize the spectral/graph input or entire matrix proof. The new unrestricted q33 ratio condition and original exact path ranges are independent written proofs with exact rational verification; general q33 remains open.

## Joint projection entropy and norm transfer (round 70)

[JointSupportCounts.lean](lean/JointSupportCounts.lean) (18 reports) and [NormOrbitTransferCounts.lean](lean/NormOrbitTransferCounts.lean) (3 reports) add conditional arithmetic only: finite support/Gram summation, weak-block transfer, feedback and maximal-minor count arithmetic, three strict active-square ledgers, the two-choice cofactor payment, and scaled integer norm/affine ratio implications. Both modules compiled with warnings as errors and passed actual Lean 4.37.1 kernel replay; 20 reports have the standard axiom list and one is axiom-free. [Compiler and kernel receipts](supplements/yeo-rank-drops/VERIFICATION.md#projection-entropy-norm-and-cofactor). No end-to-end formalization of the underlying graphs, spectral order, logarithmic, determinant-entropy, Smith or orbit arguments. The unrestricted q33 problem remains open.

## Strong joint support–orbit and forest repayment (round 71)

[Cycle71Counts.lean](lean/Cycle71Counts.lean) proves eight conditional arithmetic implications (forest repayment/size and zero-transport case, joint budget, conservative scaled affine envelope, strict 3.965 comparison, additivity, localized cancellation). All eight have standard axiom lists and passed warnings-as-errors Lean 4.37.1 compilation and independent kernel replay. [Compiler and kernel receipts](supplements/yeo-rank-drops/VERIFICATION.md#strong-joint-support-orbit-and-generator-localization). The real/logarithmic support and spectral inequalities, forest/primary lattice proofs, and matrix/group theorem are premises, not formally derived by this module.

## Capped composition and subcritical Smith reserve (round 72)

[Cycle72Deficit.lean](lean/Cycle72Deficit.lean) contains five conditional integer implications from the joint-affine and subcritical-profile premises: integrality, the deficit envelope, its uniform floor, local small-nullity implications, and the nullity-two necessary cases. All five compiled with warnings as errors and independently passed leanchecker under Lean 4.37.1; see [receipt](supplements/yeo-rank-drops/evidence/cycle72-deficit-lean.log). No end-to-end Lean proof of the matrix, modular group, or analytic theorem is claimed.

[Cycle72Continuous.lean](lean/Cycle72Continuous.lean) derives eight conditional integer consequences of the new transfer-gap inequality, including the full profile rebate, uniform floor and exact fixed-drop implication through twelve. All eight passed warnings-as-errors compilation and kernel replay with only standard axiom reports ([receipt](supplements/yeo-rank-drops/evidence/cycle72-continuous-lean.log)). The continuous interval forest and its mathematical premises are not formalized by this module.

## Same-precision exterior reduction and seventeen-drop gap (round 73)

[Cycle73Core.lean](lean/Cycle73Core.lean) contains six conditional integer implications for the boundary bound, rank-paying deletion, strip profile, and capped payment. [Cycle73Twelve.lean](lean/Cycle73Twelve.lean) contains twelve conditional integer implications of the stronger q33 transfer inequalities, including the uniform energy floor, seventeen exact drops, the first possible Smith profile and smallest residual. The [core receipt](supplements/yeo-rank-drops/evidence/Cycle73Core.log) and [transfer receipt](supplements/yeo-rank-drops/evidence/Cycle73Twelve.log) show official Lean 4.37.1 compiler (warnings-as-errors) and kernel replay exit zero; all eighteen reports use only the standard axiom set. These are conditional arithmetic theorems, not formal proofs of the cited graph classification, modular Smith contraction, spectral majorization, or four-dimensional interval predicates.

## Primitive islands, oblique deletion, and the twenty-nine-drop q33 theorem (round 74)

[Cycle74Reduction.lean](lean/Cycle74Reduction.lean) has seven conditional integer deductions, including local-clearing payment, dimension arithmetic, all-block deletion bound and combined N16/H17 implications. [Cycle74Transfer16.lean](lean/Cycle74Transfer16.lean) and [Cycle74Transfer20.lean](lean/Cycle74Transfer20.lean) each have twelve conditional arithmetic deductions; [Cycle74Combined.lean](lean/Cycle74Combined.lean) adds six consequences of the N20 and discrete H21 premises. All 37 reports were compiled using official Lean 4.37.1 with warnings as errors and independently kernel-replayed; receipts [reduction](supplements/yeo-rank-drops/evidence/Cycle74Reduction.log), [N16](supplements/yeo-rank-drops/evidence/Cycle74Transfer16.log), [N20](supplements/yeo-rank-drops/evidence/Cycle74Transfer20.log), and [combined](supplements/yeo-rank-drops/evidence/Cycle74Combined.log). The matrix deletion, exterior geometry, spectral/primary inequalities and exact interval/finite grid certificates are written/exact computational inputs, not formalized end-to-end.

## Diagonal residual stratification, finite Smith concentration and the H22 exclusion (round 75)

[Cycle75Support.lean](lean/Cycle75Support.lean) (two reports) checks the integer-cleared stratified support and 93.144R dimension implications, conditional on the Euclidean and graph estimates. [Cycle75LowSurplus.lean](lean/Cycle75LowSurplus.lean) (four reports) checks implications of the concentrated Smith-profile inequality. [Cycle75Finite22.lean](lean/Cycle75Finite22.lean) (six reports) checks the N20 plus discrete H22 deductions, including exact saturation for k≤31. [Cycle75SmithPackets.lean](lean/Cycle75SmithPackets.lean) adds six list-arithmetic results, including the balanced witness capacity and universal clipped-cap upper bound. The 18 reports passed official Lean 4.37.1 with warnings as errors, and the separate leanchecker kernel replay; only the standard axioms are reported. Receipts: [support](supplements/yeo-rank-drops/evidence/Cycle75Support.log), [concentration](supplements/yeo-rank-drops/evidence/Cycle75LowSurplus.log), [H22](supplements/yeo-rank-drops/evidence/Cycle75Finite22.log). [Packet receipt](supplements/yeo-rank-drops/evidence/Cycle75SmithPackets.log). The new written lattice, group and matrix proofs and the exact interval predicates are **not** end-to-end Lean formalizations.

## Two-sided glue, exterior charge, and nil-horizon equivalence (round 76)

[Cycle76Glue.lean](lean/Cycle76Glue.lean) (3 reports) checks the conditional integral glue budget and the contradiction from the Gram-product upper bound at w=29; [Cycle76Perimeter.lean](lean/Cycle76Perimeter.lean) (2 reports) checks the final dimension arithmetic after the charged exceptional perimeter and support estimates. [Cycle76LowSurplus8.lean](lean/Cycle76LowSurplus8.lean) (4 reports) checks the conditional arithmetic of the q33 concentration result. [Cycle76NilHorizon.lean](lean/Cycle76NilHorizon.lean) (16 reports) actually proves arithmetic/list claims, including the all-horizons versus prefix-sum equivalence for arbitrary sorted packet-tail lists. The group interpretation, greedy capped-tail construction, matrix identities, graph classification and interval predicates remain written mathematics, not an end-to-end Lean proof. Receipts: [glue](supplements/yeo-rank-drops/evidence/Cycle76Glue.log), [perimeter](supplements/yeo-rank-drops/evidence/Cycle76Perimeter.log), [concentration](supplements/yeo-rank-drops/evidence/Cycle76LowSurplus8.log), [nil horizons](supplements/yeo-rank-drops/evidence/Cycle76NilHorizon.log).

[Cycle76FiniteH.lean](lean/Cycle76FiniteH.lean) (6 reports) checks arithmetic of the contiguous H=23–25 exclusions and q33 saturation through k≤35. All 31 round-76 declarations passed official Lean 4.37.1 with warnings as errors and separate leanchecker replay, including the 16 actual list-arithmetic results noted above. Only standard axioms are reported; see [finite-profile receipt](supplements/yeo-rank-drops/evidence/Cycle76FiniteH.log).

## The double-null full-length theorem and its compositional consequence (round 77)

[Cycle77DoubleNull.lean](lean/Cycle77DoubleNull.lean) contains six machine-checked implications: the bordered-pairing and mixed-glue integer floors, double-null length conversion, actual finite-list aggregate inequality, global coupling plateau, and the existence of a positive diagonal-block deficit in any unrestricted counterexample. [Cycle77FiniteH.lean](lean/Cycle77FiniteH.lean) contains five conditional arithmetic deductions of the H26–27 covers, including the unconditional k≤37 range. All eleven declarations passed official Lean 4.37.1 with warnings as errors and the independent leanchecker kernel replay; only standard axioms. [Double-null receipt](supplements/yeo-rank-drops/evidence/Cycle77DoubleNull.log), [finite-profile receipt](supplements/yeo-rank-drops/evidence/Cycle77FiniteH.log). The matrix/SCC proof, analytic envelope and exact integer enumeration are written and computer-assisted results, not end-to-end Lean formalization.

## Round 78: simultaneous bordering and triple-null scope

[Cycle78Borders.lean](lean/Cycle78Borders.lean) checks ten conditional integer deductions, including multi-layer cost bookkeeping, two-layer packet counts, the triple-null cofactor window, block-deficiency bound, paying deletion, unrestricted fourth-drop implication and finite-dimension domain. Official Lean 4.37.1 and leanchecker passed; [receipt](supplements/yeo-rank-drops/evidence/Cycle78Borders.log). The Smith group, Gram resultant and scalar envelope arguments are not formalized end-to-end.

## Round 79: the ideal fifth and sixth drops

[Cycle79Ideal.lean](lean/Cycle79Ideal.lean) proves eight conditional integer consequences: the ideal general lower bound, fifth-drop lower bound, sixth-boundary reduction, local integer slack, finite Smith gap, sixth-drop consequence, seventh-boundary reduction and seventh near-saturation consequence. [Official compiler and kernel receipt](supplements/yeo-rank-drops/evidence/Cycle79Ideal.log). The q34 resource simulation, matrix inequalities and finite interval certificate are not formalized end-to-end.

## Round 80: exact seventh and near eighth drops

[Cycle80Final.lean](lean/Cycle80Final.lean) checks six conditional integer implications: seventh exact, local slack composition, shared glue, capped nil glue, eighth-boundary and eighth near-saturation. [Compiler and kernel receipt](supplements/yeo-rank-drops/evidence/Cycle80Final.log). The analytic and exact-cover arguments remain written/computer-assisted proofs, not end-to-end Lean matrix proofs.

## Round 81: exact eighth drop and all-reserve local slack

[Cycle81Final.lean](lean/Cycle81Final.lean) verifies four conditional integer consequences: exact eighth-drop lower bound, one-bit local-slack composition, the finite local decision domain, and ninth-drop boundary reduction. [Pinned compiler/kernel receipt](supplements/yeo-rank-drops/evidence/Cycle81Final.log), no additional axioms beyond the standard Lean axioms. The [matrix proof](supplements/yeo-rank-drops/Ideal-Eighth-Final.md), scalar inequalities and full exact forests remain written/computer-assisted proofs, not end-to-end Lean.

## Round 82: ninth near-saturation and general four-nullity structure

[Cycle82Local.lean](lean/Cycle82Local.lean) checks five conditional integer consequences: all-four local length, single-four composition, zero-slack large reserve, ninth lower bound and the last ninth parameter branch. [Official compiler/kernel receipt](supplements/yeo-rank-drops/evidence/Cycle82Local.log). The [written and finite-cover theorem](supplements/yeo-rank-drops/Ideal-Ninth-Near.md) is not a full matrix Lean formalization, and does not close the remaining E143 branch.

## Round 83: exact ninth ideal drop and general defective obstruction

[Cycle83Final.lean](lean/Cycle83Final.lean) verifies seven conditional integer implications: ninth exact, five-core composition, tenth boundary, consecutive defective lower counts and reserve restrictions. [Pinned compiler/kernel receipt](supplements/yeo-rank-drops/evidence/Cycle83Final.log). See [ninth proof](supplements/yeo-rank-drops/Ideal-Ninth-Final.md) and [general defective proof](supplements/yeo-rank-drops/Directional-Trace-Centered-Row.md) for the independently reviewed written matrix and finite-cover arguments. No end-to-end matrix Lean proof.

[Cycle84Bounds.lean](lean/Cycle84Bounds.lean) verifies ten conditional integer implications for the tenth boundary, defective-chain density, finite high-factor count and dimension gap. [Pinned compiler/kernel receipt](supplements/yeo-rank-drops/evidence/Cycle84Bounds.log). The hypotheses come from the separate written and computer-assisted proofs; this is not a formal proof of the full matrix conjecture.

**Excess distance and the exact rank–energy spectrum.** [Mathematical paper](supplements/oa-cut-rigidity/Excess-Distance-Rank-Spectrum.md) and [independent review](supplements/oa-cut-rigidity/new-evidence/johnson-spectrum-audit.md) establish unrestricted rank-drop order under the stated distance/grid condition. The new actual [HighDistance.lean](supplements/oa-cut-rigidity/lean437/current/HighDistance.lean) theorem counts surviving balanced cuts under 2s<k, using codewords and explicit endpoint sets. [Clean compilation and standalone kernel receipt](supplements/oa-cut-rigidity/lean437/evidence/high-distance-replay.log) has only the standard three axioms. The 23-module migration now has the cut count, averaging, integer matrix rank, deletion witness and [complete ordinary complex CP spectrum](supplements/oa-cut-rigidity/lean437/current/HighDistanceSpectrum.lean), tested by [clean full replay](supplements/oa-cut-rigidity/lean437/evidence/spectrum-full-replay.log). This includes actual lower and upper witnesses for 2s<k, d>0 and the stated prime-power and binomial threshold. Border rank, strict optimizer classification and sharp incidence attainment remain written proofs. The [moderate-distance shadow law](supplements/oa-cut-rigidity/Shadow-Packing-Rank-Spectrum.md) extends the mathematical result: its one-step mandatory-deletion bound and corresponding exact ordinary CP spectrum are now formalized in `OAGeneralCuts.surviving_count_shadow_one` and `HighDistanceSpectrum.exact_spectrum_shadow_one`. [ListShadowSpectrum](supplements/oa-cut-rigidity/lean437/current/ListShadowSpectrum.lean), [FixedAlphabetCriterion](supplements/oa-cut-rigidity/lean437/current/FixedAlphabetCriterion.lean) and [RefinedListShadow](supplements/oa-cut-rigidity/lean437/current/RefinedListShadow.lean) now prove the actual finite all-depth mandatory-deletion, fixed-alphabet list-shadow (including simple binomial sufficient test), and refined two-region exact ordinary CP spectra. [VisibilityMean](supplements/oa-cut-rigidity/lean437/current/VisibilityMean.lean) proves the actual incidence double count. The [full-shadow refinement and asymptotic matching construction](supplements/oa-cut-rigidity/Shadow-Packing-Rank-Spectrum.md), refined entropy optimization, classical coding-rate/TVZ consequence, heterogeneous alphabet relabeling, border rank and strict optimizer classification remain written proofs. See [fresh complete replay](supplements/oa-cut-rigidity/lean437/evidence/list-shadow-full-replay.log). [Four-unit endpoint](supplements/oa-cut-rigidity/Four-Unit-Endpoint.md) and [higher-precision extension](supplements/oa-cut-rigidity/Four-Unit-Stronger-Precision.md) are independently verified written proofs. [Automatic sparse-input normalization](supplements/unscaled-rank-saving/Automatic-Sparse-Inputs.md) is independently reviewed ordinary mathematics; no added Lean coverage for those statements.


**Minimal-distance complete arrays and the precision boundary.** The [long-walk matrix](supplements/oa-cut-rigidity/lean437/current/NoThreeWalkMatrix.lean), [averaged pruning](supplements/oa-cut-rigidity/lean437/current/LongJoinPrune.lean) and [exact spectrum](supplements/oa-cut-rigidity/lean437/current/LongJoinExact.lean) modules verify the genuine ordinary complex CP rank-loss spectrum and absence of off-support residuals at equality, under the coarse coefficient and strict finite incidence condition in [the mathematical statement](supplements/oa-cut-rigidity/Minimal-Distance-Long-Join-Spectrum.md). [LongJoinCentral](supplements/oa-cut-rigidity/lean437/current/LongJoinCentral.lean) verifies the sharper per-pair count separately. [LowCongruenceWitness](supplements/oa-cut-rigidity/lean437/current/LowCongruenceWitness.lean) formally constructs the 8-term actual tensor at d=8,Q=2 with energy 40, below 64; no assertion of exact minimum rank. [Fresh full replay](supplements/oa-cut-rigidity/lean437/evidence/long-join-full-replay.log). The sharper asymptotic/energy spectrum condition, strict sign classification, high-precision dimension-free proof and Fourier nondeletion minimizers, and general weak-congruence constructions are independently reviewed written mathematics, not fully Lean or peer reviewed.

[Critical dense normal form](supplements/unscaled-rank-saving/Critical-Dense-Normal-Form.md) is a separate independently reviewed ordinary proof under first-input symmetry, critical height/error and low unfolding rank. No added Lean coverage is claimed for its rational-lattice, full-support local-algebra or output quadratic-form conditions.

> 历史研究索引，冻结自 2026-12-26 提交 `6bff7c105cb2fafe3fbedb6262acfbb17d58a135`。下方原文不改，供追溯当时的术语和进度。当前结论及证据等级请见[首页](README.zh-CN.md)和[研究路线](RESEARCH-ROADMAP.md)。特别是同一算法在不同环境复跑，不等同于独立数学证明。

[English](README.md) · 简体中文

# 算术张量几何、双重误差下的张量秩与有限图

**许可：** [MITNC-1.1（MIT + No Capture）](LICENSE)，非标准 MIT。详见[许可范围与第三方声明](LICENSE-SCOPE.md)。

[![Verify](https://github.com/JA20261201/MATH/actions/workflows/verify.yml/badge.svg?branch=main)](https://github.com/JA20261201/MATH/actions/workflows/verify.yml)

**JA20261201 与 GPT** · 独立研究 · 未经同行评审 · 不主张首创

**冻结版 OA 论文证明：** [独立 Lean 4.37.1 项目](publications/oa-rigidity-v1/README.md)包含提交 `7604fd720bf265953c0a07f8f341712a62c25eeb` 的全部 23 个原始模块。本地 Lake 构建和全模块内核复验通过；该固定快照已获 [certXiv TCB-0](https://certxiv.org/abs/certxiv:2612.00184v1)（托管复验提交 `271e1a8a7f8d931190f5b4abcc141006fc53227e`）；论文也已在 [Hexagon](https://hexagonmath.org/2612.07876v1) 公开。平台逐项列出的 15 个声明是辅助引理，不是正文五项主结论。正式 AI 评审仍排队；两平台发表均不等同于人类同行评审。这不是新增数学定理。

## 算术矩阵逼近中的高阶降秩

**通用解析饱和定理（全部 d=2^b≥4）：** [相邻幂联合熵证明](supplements/yeo-rank-drops/Universal-Adjacent-Power-Saturation.md)给出 q≥jb+ceil(d² log₂(d+1))，其中 j=floor(2[ln(d+1)−1/(2(d+1))])−1。[独立 Mirsky 扰动证明](supplements/yeo-rank-drops/Universal-Mirsky-Saturation.md)给出更简洁的充分条件 q≥bd²+4d。因此对任意维数和降秩次数，充分门槛距理想 bd² 至多 O(d)，无需计算区间搜索。进一步的[判别式迹估计与商空间链证明](supplements/yeo-rank-drops/Universal-Sublinear-Precision-Gap.md)及新[不动点迹估计](supplements/yeo-rank-drops/Universal-Fixed-Point-Power-Saving.md)将 b≥300 的附加开销降至 O(d^(6/7)b^(-1/7)+b²)=o(d)，用到[每个幂次因子的联合幂零秩熵](supplements/yeo-rank-drops/Quotient-Chain-Nil-Entropy.md)、宽窗口秩约束和实际迹的自洽估计。并非最优有限门槛或完整猜想；下列具体基数更强的门槛仍保留。两种解析证明均独立审查通过，未端到端 Lean。

**d=4 的一般 q34 已完整证明。** [无维数限制、任意降秩次数的定理](supplements/yeo-rank-drops/Q34-Unrestricted-Saturation.md)：任意 n≥k、q≥34，F_k=16k，等号为正交投影删除。最后中心区间从原始矩形开始独立精确复跑，116,779 次访问、58,389 次细分、零未决；与此前低、高秩比证明合并覆盖全域。无新增端到端 Lean 证明；这是一般充分门槛降低一位，并非理想 q32 或全部高阶降秩猜想已经解决。

**低于 q34 的新算术界：** [混合 Smith 指数插值](supplements/yeo-rank-drops/Mixed-Smith-Interpolation-Q33.md)按有限高阶因子距 q34 的截断指数缺口限制整数能量亏损；q33 时只要精确 2-adic 赋值 35 的有限 Smith 因子至多两个，任意维数及降秩次数即精确饱和。[幂零能量亏损判据](supplements/yeo-rank-drops/Q33-Nil-Energy-Deficit.md)无需 Gram 不变性，即可在新的定量幂零迹能量条件下证明 q33。独立数学审查通过；一般 q33、q32 仍开放。 [Gram 负部约束](supplements/yeo-rank-drops/Q33-Gram-Negative-Part.md)和[带符号 Schur 余式新界](supplements/yeo-rank-drops/Q33-Signed-Schur-Nil-Deficit.md)控制实际幂零能量亏损；约化核且秩比至少 .9515625 时 q33 成立，并给出更强的全维数判据。

**约化核 q33 已完整证明：** [任意维数、任意降秩次数的子类](supplements/yeo-rank-drops/Q33-Reducing-Kernel-Saturation.md)当 U=0（核约化）时，无需限制 X 的非正规性及幂零指数。剩余低秩比域 699 次精确访问、349 次细分、零未决，原生与独立托管完全一致；一般 q33 仍开放。

**正的近约化容差 q33 子类：** [无维数限制的完整定理](supplements/yeo-rank-drops/Q33-Near-Reducing-Saturation.md)允许 rank(U)/R≤.001、||U||²/R≤.001，不需另设 −4 的代数重数限制；877 次精确访问、438 次细分、零未决，独立复算一致。[主动有理 Gram 与幂零耦合抵消](supplements/yeo-rank-drops/Active-Rational-Gram-Nil-Deficit.md)、[互补交叉秩](supplements/yeo-rank-drops/Complementary-Active-Cross-Rank.md)、[加权幂零体积传递](supplements/yeo-rank-drops/Weighted-Nil-Volume-Propagation-Q33.md)、[坐标图秩亏损](supplements/yeo-rank-drops/Coordinate-Chart-Rank-Defect.md)、[主动到幂零能量分配](supplements/yeo-rank-drops/Coordinate-Chart-Active-Nil-Energy.md)、[全幂伪行列式](supplements/yeo-rank-drops/All-Power-X-Pseudodeterminant.md)均给出经独立审查的更强结构约束。一般 q33 仍开放。

**q33 任意维数的外侧区间已闭合：** [精确外侧秩比定理](supplements/yeo-rank-drops/Q33-Exact-Outer-Ratio-Certificate.md)证明 b1≤.9 或 b1≥1.12 时任意维数、降秩次数均饱和，两边分别 19,453、57,885 次精确访问，独立复算零未决。[更窄解析初始域](supplements/yeo-rank-drops/Q33-Compact-Outer-Domain.md)和[半根整数结果式亏损界](supplements/yeo-rank-drops/Half-Resultant-Active-Nil-Deficit.md)收紧约束。一般 q33 只剩 .9<b1<1.12，未新增端到端 Lean 证明。

**新的全幂结构与精确区间约束：** [全幂主动 Gram 幂零能量抵消](supplements/yeo-rank-drops/All-Power-Active-Gram-Nil-Cancellation.md)在所有核补空间层级消去实际晶格行列式，无需广义主空间正交；[正负过滤迹切线](supplements/yeo-rank-drops/Signed-Filtered-Transfer-Tangent.md)统一处理 A±I；[堆叠体积凹性与双秩耦合传播](supplements/yeo-rank-drops/Coupled-Stack-Concavity-Tangent.md)使两个精确局部验证分别从 93、61 次缩减为 7、3 次。均经独立数学审查，局部复算一致，不代表 q33 中心域已闭合或新增 Lean 证明。

**q33 非正迹、低二阶秩子类闭合：** [完整精确证明](supplements/yeo-rank-drops/Q33-Nonpositive-Trace-Low-Second-Rank.md)排除任意维数、降秩次数下 tau≤0 或 b2≤.785，中心两域分别 2,261、463 次精确访问，独立复算一致、零未决；结合原外侧定理，只剩 .9<b1<1.12、b2>.785、tau>0。[下迹谱约束及全幂格体积上界](supplements/yeo-rank-drops/Lower-Trace-Spectral-Resource.md)提供新必要条件，未新增 Lean 计数。

**q33 正迹外围九域完整排除：** [精确分域证明](supplements/yeo-rank-drops/Q33-Positive-Outer-Shells.md)共 31,959 次精确访问，原生与独立托管复算全部匹配、零未决；仅剩 .95<b1<1.08、.9<b2<1.04、.015<η<.1、0<τ<.2。[主动 Gram 对数亏损与非零谱乘积抵消](supplements/yeo-rank-drops/Active-Log-Deficit-Nonzero-Spectrum.md)给出新的全幂幂零秩下界，经独立数学和精确标量验证，非端到端 Lean。

**理想 q32 的新格曲率充分条件：** [核空间层级格曲率](supplements/yeo-rank-drops/Q32-Kernel-Layer-Curvature-Saturation.md)无需 Gram 主空间不变性，允许任意维数与 −4 特征值缺陷，给出可核实的 q32 子类、q33 容差及 d=4,8,16,32,64 的理想精度推广。[对数亏损仿射与端点抵消](supplements/yeo-rank-drops/Active-Log-Deficit-Affine-Shift.md)、[堆叠与格行列式耦合切线](supplements/yeo-rank-drops/Coupled-Stack-Lattice-Tangent.md)、[正迹幂零分区联合熵](supplements/yeo-rank-drops/Positive-Trace-Nil-Stack-Joint-Entropy.md)均经独立数学审查；七个完整局部诊断的精确访问合计 1,013→503 次，非全域 q33 证明、未新增 Lean 计数。

**q33 再闭合三个内侧子域：** [精确完整证明](supplements/yeo-rank-drops/Q33-Inner-Shells.md)对高 b1、低迹及低 η 三域独立复算 11,589 个节点，零未决；剩余范围 .95<b1<1.07、.9<b2<1.04、.025<η<.1、.03<τ<.2。一般 q33 尚未证完。

**新增精确 Smith 损失定理及 Lean 验证：** [幂次 Smith 损失](supplements/yeo-rank-drops/Nil-Power-Smith-Loss-Saturation.md)把 nil 群的截断阶数写成精确公式，严格扩展 q32/q33 已知充分条件；整数矩阵实例和零损失的局限都通过精确验证。[剩余 Smith 因子预算](supplements/yeo-rank-drops/Nil-Group-Leftover-Smith-Budget.md)、[三有理根结果式对数亏损](supplements/yeo-rank-drops/Log-Deficit-Three-Rational-Resultants.md)给出新必要不等式。新增 [格曲率条件代数](lean/KernelLayerCurvature.lean)及 [Smith 损失代数](lean/NilSmithLossAlgebra.lean)，7 个条件性引理在固定 Lean 4.37.1/Mathlib 上编译和 leanchecker 复验通过，只使用标准公理；不等于整篇矩阵定理形式化或一般 q33 闭合。

**全幂次 nil 群预算与区间松弛诊断：** [任意视野尾部 Smith 预算](supplements/yeo-rank-drops/Nil-Group-All-Horizon-Tail-Budget.md)把剩余因子约束推广到任意幂次；[精确盒松弛见证及耦合熵上界](supplements/yeo-rank-drops/Q33-Interval-Witness-Entropy-Affine.md)定位了一个真实可行的外层区间 LP 松弛解，盒中心本身不可行，新耦合约束精确排除该盒。不是实际整数反例或一般 q33 证明。

**逐比特主空间约束与 d128 理想门槛：** [逐比特幂零群约束](supplements/yeo-rank-drops/Bit-Resolved-Nil-Torsion.md)在真实整数 q32 判据实例中严格优于整档截断。[逐项匹配与多项式筛选](supplements/yeo-rank-drops/Polynomial-Filters-and-Primary-Profiles.md)将筛选从幂零幂次推广到任意有理主空间多项式；[整数主空间粘合](supplements/yeo-rank-drops/Primary-Glue-and-Smith-Profile.md)给出精确连接映射与耦合敏感的加权匹配上界。[双结果式证书](supplements/yeo-rank-drops/D128-Two-Resultant-Ideal-Plateau.md)把指定能量/Gram 不变及局部强连通分块子类的理想门槛推广到 d=128、q=114688；零特征值半单时 q≥114679 即充分，并给出任意二次幂 d≥128 的子类充分门槛。2,800 个有理区间精确复验，六条[Lean 算术引理](lean/SmithProfileThreshold.lean)经固定 Lean 4.37.1 编译及内核重放。尚未完成整个有限群/格构造的形式化，也不是一般 q33 证明。

**秩受限能量与精确维数；真正的有限群形式化：** [秩受限扰动能量](supplements/yeo-rank-drops/Rank-Limited-Perturbation-Energy.md)给出任意扰动秩的能量筛选及秩恰等于降秩数时达到的精确代价。对校正后非奇异且达到等号的矩阵，H=4l+j 个高精度因子所需最小维数精确为：b=1 时 2H，b=2 时 8l+(0,4,6,7)[j]，b≥3 时 8l+(0,5,6,7)[j]（q>b）。下界利用二进制编码的 Gauss 和，上界用四元数构造。[单重特殊特征线](supplements/yeo-rank-drops/Single-Exceptional-Eigenline-Energy.md)给出精确的一单位能量差和局部谱重数筛选；[秩一桥接](supplements/yeo-rank-drops/Rank-One-Bridge-Threshold.md)给出包括奇异块的有符号耦合判据。[三结果式 d256 证书](supplements/yeo-rank-drops/D256-Three-Resultant-Ideal-Plateau.md)将指定子类理想门槛推广至 q=524288（半单零 q≥524287），60,000 个有理区间全部通过，并加强大底数子类充分门槛。[实际有限群 Lean 形式化](supplements/yeo-rank-drops/Primary-Group-Formalization.md)新增两个模块，26 条命名定理、9 条中心公理报告，实际构造连接同态并证明相邻层精确阶数公式，编译及内核复验均通过；不是完整矩阵猜想形式化，一般 q33 仍开放。

**非奇异秩受限近极小能量完全分类与奇异等号精确维数：** [精确近极小能量定理](supplements/yeo-rank-drops/Near-Floor-Energy-Classification.md)对任意 n≥2H、q>b 证明非奇异秩恰等于高精度因子数 H 的最小能量：达到等号维数门槛时为 H(2^q−d)²，否则精确多付 H mod 4。两个单位的稀疏反对称结构排除了最后剩余构型，并加强任意秩的行列式能量筛选。[奇异等号维数定律](supplements/yeo-rank-drops/Singular-Equality-Dimension.md)对 a≥1、H=4l+j，证明精确最小维数分别为 a+2H（b=1）、a+8l+(0,3,5,7)[j]（b=2）、a+8l+(0,4,6,7)[j]（b≥3）；用核格判别式、2进提升和 Hilbert 互反律作下界。这些是指定子类的锐利定理，不是完整猜想。630 个非奇异、384 个奇异整数构造精确复验；[单反对称边矩阵解耦 Lean 证明](lean/SingleSkewEdge.lean)实际编译和内核复验（5 条命名定理、2 条中心公理报告），并非全部稀疏反对称/互反律证明形式化。

**任意核维数余子式节省及更长的精确路径区间：** [多删行余子式](supplements/yeo-rank-drops/Multiple-Omitted-Rows-Cofactor.md)对每个独立真实核维数节省 d 个带符号单位编辑；d=4、q=33 时，若 h>0、h≥8g（g 为实际核维数），则排除 E≤16h，较旧合并判据 h≥9g 更强。原 Yeo 任意 k 的路径下界推广到 d=8、q=171（n≥58k 时 F_k=57k）以及 d=32、q=5045（n≥1010k 时 F_k=1009k）。[精确稀疏路径压缩](supplements/yeo-rank-drops/Sparse-Path-Compression.md)把耦合 Smith 核心压缩到最多 4(E−rank A) 个活动路径，给出 Smith/循环扣减；其较简单的 h≥11g 判据弱于合并树界。[整数谱熵与有界轨道](supplements/yeo-rank-drops/Integral-Entropy-Bounded-Orbit.md)对 H=h−a≥4a 且偶常数不可约因子次数≤9 的 q33 子类证明饱和，无需 Gram 不变性；a=0 已由 Yeo 涵盖。[维数不足能量间隙](supplements/yeo-rank-drops/Deficient-Dimension-Energy-Gap.md)加强非奇异 rank=h=H、H<n<2H 的连续能量界。精确矩阵及有理证书复验通过；[整数单位主元消去 Lean 证明](lean/UnitPivot.lean)实际编译和内核复验（7 条公理报告）。并非一般 q33 或完整矩阵证明形式化。

**新增分数及整数精度路径端点、双核标记：** [分数精度余子式插值](supplements/yeo-rank-drops/Fractional-Cofactor-Interpolation.md)将原问题任意 k 的路径下界推广至 d8/q115（t=39）、d8/q146（t=49）及三个更高底数精度。[第三整 Gram 结果式](supplements/yeo-rank-drops/Third-Gram-Resultant-Path-Ranges.md)利用 |2x−1| 的整数乘积加强秩能量界，证明 d16/q984/t246、d32/q3542/t709、d64/q24444/t4074、d128/q114450/t16350、d256/q523856/t65482 的路径代价（n≥(t+1)k 时精确，任意 n≥k 皆有下界）。[双侧核标记](supplements/yeo-rank-drops/Dual-Null-Flags.md)保证节省 d(2g−r_I) 个带符号单位，r_I 是右核在左核删行集上的实际限制秩。q33 中 h≥7g 且总重叠 ρ≤g/2 或 −4 代数重数 a≥35g/34 时排除 E≤16h（h>0）；一般 q33 仍开放。[全谱加强分配](supplements/yeo-rank-drops/Gram-Entropy-Orbit-Allocation.md)把此前无需 Gram 几何前提的九次因子判据提高到十四次。[加权余子式匹配](supplements/yeo-rank-drops/Dual-Cofactor-Weighted-Matching.md)给出连通性敏感的选余子式界及普遍 2dg 单位节省不成立的反例。[加权匹配 Lean 模块](lean/WeightedMatching.lean)实际内核复验通过（5 条公理报告），行列式到匹配的桥接与全矩阵证明仍为书面证明。精确矩阵及有理数复验通过；不声称外部首创或端到端形式化。

**第84轮：全维数的有限高 Smith 因子障碍；第十次降秩仅差一单位。** [任意核维数的三因子障碍](supplements/yeo-rank-drops/Universal-Three-Finite.md)证明**所有亏损反例至少需要四个非零高 Smith 因子，R≥61**；结合新角度维数界与原缺陷型 H≥6，可得任意 k、n≥k、n−k≤58、q≥32 均有 F_k=16k。不限制降秩次数。[十次近平台定理](supplements/yeo-rank-drops/Ideal-Tenth-Near.md)证明**任意 n≥10、q≥32 均有 159≤F₁₀≤160**，仅剩两个 E159 半单分支。[六重核前沿](supplements/yeo-rank-drops/S6-Tenth-Frontier.md)进一步将其中一支压缩为唯一六重强连通核，混合残余多项式不可约且 p(−4)=4(−4)^m。[任意维数及余量的五重核估值界](supplements/yeo-rank-drops/Five-Mixed-Valuation-Gap.md)、[多缺陷链密度定理](supplements/yeo-rank-drops/Multi-Defect-Row-Density.md)、[高 Smith 因子稠密维数障碍](supplements/yeo-rank-drops/Dense-High-Smith-Saturation.md)、[算术角度维数界](supplements/yeo-rank-drops/Shifted-Root-Dimension.md)及[全复平面迹约束](supplements/yeo-rank-drops/Quarter-Shift-Circle-Facet.md)给出不限制一般维数的新结构条件。书面证明、精确算术复核；Lean 只验证条件整数推论。未经同行评审，一般猜想仍未解决。

**第83轮：任意维数下第九次降秩完整解决，缺陷型一般结构定理。** [完整证明](supplements/yeo-rank-drops/Ideal-Ninth-Final.md)得到 **任意 n≥9、q≥32 均有 F₉=144**。最后195个种子区间经完整重放及全部1,218条必要候选记录审查，纯谱由[任意余量五重核定理](supplements/yeo-rank-drops/Pure-Five-All-Reserve.md)排除，混合谱由[不可约多项式精确约束](supplements/yeo-rank-drops/F9-Mixed-Polynomial.md)及[局部七列封闭子集矛盾](supplements/yeo-rank-drops/Ninth-Mixed-Core.md)排除。另有[任意维数及零空间维数的缺陷型六因子障碍](supplements/yeo-rank-drops/Directional-Trace-Centered-Row.md)：若能量亏损且存在非平凡 −4 Jordan 块，至少有六个非零高阶 Smith 因子；恰有六个时 R只能为93、94、95。七条条件 Lean 算术推论通过，完整矩阵证明仍为书面及可复现实验验证，未经同行评审。

**第82轮（历史阶段，第九次现已闭合）：第九次降秩仅差一单位，四重核一般结构结论扩展。** [九次降秩证明与完整区间复验](supplements/yeo-rank-drops/Ideal-Ninth-Near.md)得到 **任意 n≥9、q≥32 均有 143≤F₉≤144**，q32 唯一未排除的是 E=143、五重半单核、R=63，绝非已构造反例。[任意缺陷四重核局部界](supplements/yeo-rank-drops/Defective-Four-All-Reserve.md)和[大余量半单四重核零松弛定理](supplements/yeo-rank-drops/Four-Null-Large-Reserve.md)扩展了一般结构类；[九个缺陷分支联合旗标](supplements/yeo-rank-drops/Ninth-Defective-Joint-Flag.md)全部排除。[六组耦合角向 Gram 工具](supplements/yeo-rank-drops/Mixed-Angular-Facets.md)独立精确核验；五条条件性 Lean 算术推论通过。完整矩阵证明为书面及精确计算验证，未经同行评审。

**第81轮：任意维数下第八次降秩完整闭合。** [完整证明](supplements/yeo-rank-drops/Ideal-Eighth-Final.md)得到 **任意 n≥8、q≥32 均有 F₈=128**。新增[无能量上限的半单四重核局部界](supplements/yeo-rank-drops/Four-Null-All-Reserve.md) S≤2R+1；第五重核剩余分支由[五线性因子](supplements/yeo-rank-drops/Five-Linear-Cross-Energy.md)和[两因子](supplements/yeo-rank-drops/Two-Factor-Trace-Budget.md) Gram 约束的两套独立完整证书排除（41,897 个初始根、零遗漏）。[无条件外圆角向约束](supplements/yeo-rank-drops/Exterior-Orbit-Charge.md)将一般交叉能量系数提高至 .909。四条条件性 Lean 算术推论通过，完整矩阵证明仍为书面及精确计算验证，未经同行评审。任意降秩次数的一般 q32 问题尚未解决。

**第80轮（历史阶段，第八次现已闭合）：无条件第七次降秩理想门槛闭合，第八次仅差一单位。** [完整最终证明](supplements/yeo-rank-drops/Ideal-Seventh-Final.md)证明 **任意 n≥7、q≥32 均有 F₇=112**。新的[耦合能量 Gram 联合约束](supplements/yeo-rank-drops/Cross-Energy-Gram-Charge.md)、Smith 配对预算与剩余分包排尽 E111 的36,274组整数根，独立复验零未决。另一条[四零空间小残余局部定理](supplements/yeo-rank-drops/Four-Null-Small-Reserve.md)通过[七重重复列排除](supplements/yeo-rank-drops/Sevenfold-Packet-Exclusion.md)等三个结构论证与任意耦合组合给出同一结论。[第八次降秩近饱和](supplements/yeo-rank-drops/Ideal-Eighth-Near.md)证明 q32 下 **任意 n≥8 有127≤F₈≤128**；[缺陷谱体积旗标界](supplements/yeo-rank-drops/Defective-Transfer-Flag.md)排除所有5个缺陷谱参数情形，193,997组半单整数根的精确区间与独立复验排除 E126 及以下，仅剩 E127 的两种半单情形。任意 k 的一般猜想仍未解决；书面证明与计算辅助，未经同行评审，非端到端 Lean。

**第79轮（历史阶段，第七次现已闭合）：无条件五次、六次降秩理想门槛及双有限因子定理。** [精度32的有限 Smith 缺口定理](supplements/yeo-rank-drops/Ideal-Two-Finite-Drops.md)证明无论真实零空间多大，任何正亏损都必须至少有3个有限高阶 Smith 因子，且残余能量≥46。154个缺陷谱秩、26,962组半单整数根、30,832个精确区间节点全部排除，独立复验零未决。结合上一轮局部结论，**任意 n≥k、q≥32，无结构限制下 F₅=80、F₆=96**。[五次降秩推论](supplements/yeo-rank-drops/Ideal-Fifth-Drop.md)还给出一般下界 Fₖ≥min(16k,15k+5)，[固定六次降秩证书](supplements/yeo-rank-drops/Ideal-Sixth-Drop.md)另有独立复验。[第七次降秩一单位缺口](supplements/yeo-rank-drops/Ideal-Seventh-Drop.md)又排除 E=110 及两档缺陷谱，给出 111≤F₇≤112，唯一剩余 E111 的半单情形。[新 Gram 屏障](supplements/yeo-rank-drops/Four-Kernel-Gram-Barriers.md)、[次数保留与重复坐标分类](supplements/yeo-rank-drops/Gram-Circuit-and-Orbit.md)、[缺陷谱筛选](supplements/yeo-rank-drops/Defective-Five.md)和[零方向收缩的精确代价](supplements/yeo-rank-drops/Defective-Null-Line-Debit.md)提供进一步结构工具。完整四零空间局部定理与任意 k 的一般猜想尚未解决；书面及计算辅助证明，未经同行评审，非端到端 Lean。

**第78轮：无结构限制的四次降秩理想门槛，以及完整三零空间定理。** [完整局部证明](supplements/yeo-rank-drops/Triple-Null-Full-Length.md)解决所有真零空间维数为3的强连通块；只要每个奇异强块的零空间维数至多3，任意块间耦合、任意 n≥k、q≥32 下均有 Fₖ=16k。特别地，**不附加任何结构限制，任意 n≥4、q≥32 时 F₄=64**，此前精度32、代价63的最后缺口闭合。通过[多层 Smith 配对](supplements/yeo-rank-drops/Multi-Layer-Bordered-Smith.md)、[精确整数筛查](supplements/yeo-rank-drops/evidence/triple-null-envelope.py)与[独立不动点复验](supplements/yeo-rank-drops/evidence/triple-null-independent.py)排尽所有局部候选，最后 w42 由[四因子 Gram 屏障](supplements/yeo-rank-drops/Triple-Null-Gram-Barrier.md)和另一条[小 Gram 证明](supplements/yeo-rank-drops/Triple-Null-Small-Gram.md)独立排除。[零方向压缩与组合](supplements/yeo-rank-drops/Null-Line-Contraction-and-Assembly.md)给出进一步的降维条件，并纠正第77轮范围表述。若一般猜想存在反例，至少含一个自身违反全长度界且真零空间维数≥4的奇异强块；固定 g 的实际矩阵判定域 n<126g、E<135g。一般任意 k 猜想仍未解决；书面证明与精确计算，未经同行评审，非端到端 Lean。

**第77轮：任意互相耦合的局部零空间维数至多2的强连通块，达到理想 q32 门槛。** [完整双零空间局部定理](supplements/yeo-rank-drops/Double-Null-Full-Length.md)借助[增广配对与残余分包](supplements/yeo-rank-drops/Bordered-Cross-Layer-and-Nil-Packet.md)、[联合整数外包](supplements/yeo-rank-drops/evidence/double-null-final-envelope.py)及独立精确程序排除所有剩余局部失败情形，证明 q32、q33 下完整截断长度不等式，而不仅是高阶因子计数。因此只要每个奇异强连通块的实际零空间维数至多2，**任意 n≥k、任意 k、q≥32 的最小代价恰为 16k**，不同块之间的耦合完全不受限制。一般 q≥32 猜想若有反例，至少有一个实际零空间维数≥3的奇异强连通块，且它自身必须违反局部全长度界。不是无条件一般猜想的解决。另有[独立 w30 排除](supplements/yeo-rank-drops/W30-Joint-Glue-Gram-Exclusion.md)，不需要新的增广界。

**第77轮：q33 前37阶无结构限制精确结果及新的商格检验。** [连续 H26–27 有限排除](supplements/yeo-rank-drops/Finite-Residual-Profile-Q33-Cycle77.md)证明任意 n≥k、q≥33、k≤37 时 F_k=16k。[临界位配对](supplements/yeo-rank-drops/Critical-Kernel-Pairing-Q33.md)将之前的 Smith 全谱集中条件转化为双侧模运算判据。[共各向同性边界判据](supplements/yeo-rank-drops/Coisotropic-Defect-Smith.md)把端点各层及外围代价放入同一个稳定各向同性群的预算，不再分别过高估计；构造还证明任意高精度上确实能以线性残差能量出现商格位移一比特（该矩阵族未证明是最小代表）。书面证明与精确复核，不声称一般猜想完成。

**第76轮：q33 前35阶精确降秩。** [连续 H=23、24、25 的有限格点排除](supplements/yeo-rank-drops/Finite-Residual-Profile-Q33-Cycle76.md)证明任意 n≥k、q≥33、k≤35 时 F_k=16k，每个有限情形均由两套完整遍历确认，无未决格点。首个可能 h=36、R≥415，不代表发现反例。没有引用尚未完成的连续区间证书。

**第76轮：完整排除双零空间 w=29 并得到精确缺陷核心判据。** [双侧整数粘合](supplements/yeo-rank-drops/Double-Null-Glue.md)彻底排除 q32、q33 局部失败的 w=29 全部情形，包括不等长幂零链。[任意二进底数与零空间维数的粘合–Gram 不等式](supplements/yeo-rank-drops/Pure-Glue-Gram-Transfer.md)同时控制截断与溢出 Smith 长度，并利用精确赋值行列式项推广到混合谱；对 w=30 的任意非平凡失败候选至少节省一比特预算，但尚未排除整个 w=30。[精确缺陷核心](supplements/yeo-rank-drops/Exact-Defect-Energy-Core.md)只需 F,G 即可恢复残差能量、实零空间耦合及压缩秩；两次端点 Smith 计算给出不依赖外围重建的充分排除判据。[纯扭量检测](supplements/yeo-rank-drops/Pure-Torsion-Detection.md)进一步消除可检测环形分量的高层代价，并对每种符号下 S14 的 119 个偶 Gram 二阶扭量掩码排除其中98个潜在代价。[四面体伴点能量](supplements/yeo-rank-drops/Tetrahedral-Companion-Charge.md)把同精度统一维数界降至 88.934R。[幂零视界闭包](supplements/yeo-rank-drops/Nil-Horizon-Closure.md)完全刻画原始后续秩测试何时冗余，并将所有视界化成整数分拆前缀比较，其中列表算术核心通过 Lean。[八分之一全谱集中性](supplements/yeo-rank-drops/Q33-Eighth-Smith-Concentration.md)由两套独立完整精确覆盖证明 q33 正亏损须满足 265δ+128U<16H。一般 q32/q33 尚未解决。

**第75轮：q33 前31阶精确降秩。** [H=22 的有限格点排除](supplements/yeo-rank-drops/Finite-Residual-Profile-Q33-Cycle75.md)证明任意 n≥k、q≥33、k≤31 时 F_k=16k。独立精确 DFS/BFS 均完成 21,303 个节点。不是一般猜想的完整证明。

**第75轮：整数外部结构与残差支撑压缩。** [对角分层](supplements/yeo-rank-drops/Diagonal-Residual-Support.md)将不损失任何精度层的统一维数界压缩至 93.144R（R>0）。[环面切割格](supplements/yeo-rank-drops/Toral-Cut-Lattice.md)排除含满纤维的长全占据外部环面，约束弧段，并确定极端例外掩码必须具有四面体界面。[纯外部 Smith 群](supplements/yeo-rank-drops/Toral-Exterior-Smith.md)完整分类保留环面格的余核；例外宿主的精确检查进一步得到**整个最小代表有限高阶 Smith 计数仅一比特位移**的商格界（过去为两比特），每个需收取代价的分量在全部高层的总损失至多一比特。[共享视界分包](supplements/yeo-rank-drops/Shared-Horizon-Smith-Packets.md)给出所有二进底数下抽象等阶循环群商的尖锐联合截断 Smith 界，包括非等高槽位；不声称存在实际矩阵。[双核配对](supplements/yeo-rank-drops/Paired-Kernels-Double-Null.md)排除局部 q32/q33 双零空间失败轮廓中的 w=28 全部情形及 w=29 单超额因子情形。[q33 全谱集中性](supplements/yeo-rank-drops/Q33-Smith-Profile-Concentration.md)证明正亏损 δ 必须满足 133δ+64U<16H，其中 U 计入所有有限 Smith 指数的超额。一般猜想仍未解决。

**第74轮：q33 的前29阶精确降秩。** [连续传递间隙加强](supplements/yeo-rank-drops/Q33-Twenty-Transfer-Gap.md)与[离散有限残差轮廓](supplements/yeo-rank-drops/Finite-Residual-Profile-Q33.md)证明任意 n≥k、q≥33、**1≤k≤29** 时 F_k=16k。连续精确区间闭合46,599节点；H=21、δ=1 的格点约束闭合20,003节点，独立重跑一致。任何正亏损必有 h≥30、R≥351；h=30 的唯一必要轮廓为 g=8、H=22、δ=1、V=0。未发现实际反例，不宣称一般问题已经解决。

**第74轮：原始缺失小岛与多行列联合删除。** [局部清除定理](supplements/yeo-rank-drops/Primitive-Islands.md)把不损失精度的统一维数界收紧到 (64+30√2)R<106.43R（R>0），较上轮降低约40%；利用真实边界耦合排除任意相邻的满环状纤维。[错位块删除](supplements/yeo-rank-drops/Oblique-Blocks-and-Boundary.md)把任意数量坐标联合删除与带符号匹配的测试化为单次删除最短路，并导出有理边界 Gram 的重数及二次型约束。[双零空间分层预算](supplements/yeo-rank-drops/Packed-Double-Null.md)将 q33 的必要标量候选压至1,723组（不是矩阵反例），限制低余量特征谱及幂零链。一般 q32/q33 尚未完全解决。

**第73轮：无精度损失的统一降维，以及 q33 前17阶精确解。** [外部补全归约](supplements/yeo-rank-drops/Exterior-Completion.md)证明，对于任意四分之一网格矩阵，记残差 R=E−16g，可构造同一整数矩阵代表，维数至多 (320/3+50√2)R（R>0 时小于177.4R），同时保持或增大每个 m≥3 的高阶 Smith 亏损，因而完整截断长度亏损也保留。使用有符号回分图分类、精确模核条带压缩、单向刚性宿主删除；不损失精度，不宣称维数与残差无关。[连续传递间隙](supplements/yeo-rank-drops/Q33-Twelve-Transfer-Gap.md)证明任意 n≥k、q≥33、k≤17 时 F_k=16k；15,159次精确访问、零未决，独立重建一致。任何正亏损 h≥18，E≥15.93958h，最小可能残差为207。[精确 Gram 根抵消](supplements/yeo-rank-drops/Matched-Gram-Ideal.md)在任意二进基数 d≥4 的理想 q=bd² 下，只要每个局部奇异块的 Gram 特征多项式有一个首一整系数因子，其全部根 ≥d²，且根数不少于 −d 代数重数，即证完整截断长度界，允许任意跨块耦合及特征值缺陷。[错位删除与数值域](supplements/yeo-rank-drops/Oblique-Deletion-Numerical-Range.md)给出更多充分条件，[双零空间参数收紧](supplements/yeo-rank-drops/Double-Null-Envelope.md)将局部 q33 剩余候选缩减到有限标量元组（不是矩阵反例）。一般 q32/q33 和任意 k 的完整问题仍开放。

**第72轮：q33 无结构限制的前十二阶精确降秩。** [连续传递间隙定理](supplements/yeo-rank-drops/Q33-Continuous-Transfer-Gap.md)证明任意 n≥k、q≥33、**1≤k≤12** 时 F_k=16k。连续四维区间精确排除，两种传递下界同步加强，4,955次访问、2,477次细分、零未决，独立重建一致。任何正整数亏损 δ 均须满足 8δ<h−g，完整 Smith 赋值还能进一步收紧；无条件 E≥15.91073h。一般任意 k 的 q33 与完整 Lean 形式化仍未完成。

**第72轮：任意耦合的单零空间强连通块达到理想 q32。** [单零空间强连通块定理](supplements/yeo-rank-drops/Single-Null-SCC-Ideal.md)证明只要每个奇异强连通主块的几何零空间维数为1，不限制维数、特征值缺陷及块间有向耦合，则任意 n≥k、q≥32 时该类精确成本 F_k=16k。关键是证明**完整截断 Smith 长度**而非仅相加各块的高阶因子数。[特殊初级扭量与自由格补偿](supplements/yeo-rank-drops/Exceptional-Primary-Capped-Length.md)去除范数判据的局部半单性要求；[双侧可提升核](supplements/yeo-rank-drops/Liftable-Kernel-Cross-Charge.md)收紧跨块预算。[次临界 Smith 余量](supplements/yeo-rank-drops/Subcritical-Smith-Reserve.md)把中间赋值同时纳入两种 q34 传递资源；[一般能量亏损界](supplements/yeo-rank-drops/Q33-Deficit-Envelope.md)得到 q33 的 E≥15.68538h。[矩形折叠与剪切删除](supplements/yeo-rank-drops/Rectangular-Sign-Fold.md)无需例外特征值半单，给出不降低精度的降维办法与完整有限扭量界，可处理非正规外部耦合。同一余量证明还得到 d=8,q=201 时 k≤6、d=16,q=1048 时 k≤8 的全维数精确最小值。独立数学审查及精确检查通过；一般 q32/q33 仍开放。

**第71轮：一般 q33 的无条件比例降到四以下。** [联合支撑–轨道能量证明](supplements/yeo-rank-drops/Joint-Support-Orbit-Q33.md)证明 **h≥3.965g、h>0 时 E>16h**（第70轮为4.914g），不限制维数、初级次数、正规性或代数与几何重数之比。用同一熵–Gram 预算同时约束支撑与轨道扭量，再结合[更强森林余子式界](supplements/yeo-rank-drops/Forest-Low-Block-Repayment.md) K≥5g+1+max(1,(11g+8)/67)。[所有大基数推广](supplements/yeo-rank-drops/Joint-Support-Orbit-Allbase.md)在任意二进基数 d≥8 的首次超出理想精度 q=bd²+1 得到几何零空间判据。[生成元局部化](supplements/yeo-rank-drops/Generator-Localized-Torsion.md)联合改进两种整除预算，未参与的初级链能量保留为余量；[范数–投影增益](supplements/yeo-rank-drops/Norm-Projection-Gain.md)保留 S(16) 常数并增加强连通块的零空间余量。新增8条条件算术 Lean 定理通过编译和内核复验，不是图论、谱论或群论整篇证明的形式化。一般 q33 和理想 q32 仍未解决。

**第70轮：一般几何比例与原问题精确路径代价的新进展。** [联合熵—范数证明](supplements/yeo-rank-drops/Entropy-Norm-Q33-Comparison.md)在 d=4、q=33 下无条件证明 **h≥4.914g、h>0 时 E>16h**（此前是 6.53g），不限制维数、轨道次数、正规性或代数重数。核心是[可取等的投影熵界](supplements/yeo-rank-drops/Projection-Entropy.md)、[归一化余子式 K≥5g+2](supplements/yeo-rank-drops/Residual-Component-Cofactor.md)与[无轨道次数限制的范数转移](supplements/yeo-rank-drops/Norm-Orbit-Transfer.md)。[原问题路径定理](supplements/yeo-rank-drops/Projection-Entropy-Path-Ranges.md)相较前一充分判据，b=2,…,16 的全部135个余数端点均有严格提升，例如 d=8/q183/t61、d=16/q1008/t252、d=1024/q10485670/t1048567：任意 n≥k 有下界 F_k≥tk，n≥(t+1)k 时达到等号；整数精度覆盖 t≤floor(1+S(D))。[大基数支撑界](supplements/yeo-rank-drops/Linear-High-Base-Square-Support.md)在 d≥16 给出 p≥1+(D/2+d/24)g。新增21条条件算术 Lean 定理已编译并通过内核复验，不代表完整图论和谱论证明已形式化。一般 q33 与理想 q32 仍未解决。

**全维数方阵支撑界与一般混合比例推进：** [方阵星形支撑能量](supplements/yeo-rank-drops/Square-Star-Surplus.md)证明无需维数限制的 p≥1+d²g/2，并对额外高奇异值给出更强的超额项。结合[五因子整 Gram 界](supplements/yeo-rank-drops/Five-Factor-Gram-Resultant.md)与余子式各半插值，在 d=4、q=33 时，只要 h≥6.53g 且 h>0，就严格排除 E≤16h，无需核重叠、正规性、代数重数等假设。一般 q33 和理想 q32 仍开放。原问题精确路径代价推进至 d16/q625/t157、d32/q3552/t711、d256/q294721/t36841 及 d1024/q10484190/t1048419（n≥(t+1)k 时精确，任意 n≥k 有下界）。[分圆多项式的角度约束](supplements/yeo-rank-drops/Cyclotomic-Orbit-Allocation.md)把充分轨道次数判据由 14 提升到 28；[原始余子式高度](supplements/yeo-rank-drops/Primitive-Kernel-Heights.md)、[归一化双核余子式](supplements/yeo-rank-drops/Normalized-Null-Cofactor.md)、[余图标记](supplements/yeo-rank-drops/Cographic-Pivot-Packing.md)、[小零度余回路](supplements/yeo-rank-drops/Small-Nullity-Cocircuit.md)、[过滤原始坐标因子](supplements/yeo-rank-drops/Filtered-Plucker-Factorization.md)提供更强的条件性资源（例如每个混合弱连通块 g≤3 时，h≥6g 即有 E≥16h）。[低次数证书障碍](supplements/yeo-rank-drops/Low-Degree-Resultant-Barrier.md)只限制旧的纯结果式方案，不是反例。[支撑计数 Lean 模块](lean/StarSupportCounts.lean)实际编译及内核复验九个条件整数计数与汇总定理，图论、谱论输入及全矩阵定理仍为书面证明。独立数学复核及精确复验通过，不声称同行评审或外部首创。

**最新无条件充分门槛：** d=4/q≥34、d=8/q≥202、d=16/q≥1049，任意 n≥k。[d8 q202 高次幂证明](supplements/yeo-rank-drops/D8-Q202-Higher-Power.md)与[d16 q1049 高次幂证明](supplements/yeo-rank-drops/D16-Q1049-Higher-Power.md)较此前 q205/q1055 分别降低三位和六位；109,817、120,073 个精确参数节点，均零未决，独立审查及复跑通过。d16 采用[新谱系数证书](supplements/yeo-rank-drops/D16-Q1047-Normalized-Auxiliary.md)与精确 Fourier–Motzkin 消元。[有界零主子空间幂零指数](supplements/yeo-rank-drops/Bounded-Nilpotency-Saturation.md)给出 d=4、指数≤j 的全局子类 q≥28+2(j−1)，无需 Gram 不变性。[一般高次幂约束](supplements/yeo-rank-drops/Higher-Power-Norm-Entropy.md)、[多次幂联合熵](supplements/yeo-rank-drops/Multi-Power-Joint-Entropy.md)、[d8 优化谱系数](supplements/yeo-rank-drops/D8-Q202-Normalized-Auxiliary.md)提供进一步必要条件。[q35 完整证明](supplements/yeo-rank-drops/Rank-Entropy-FM-Q35.md)覆盖 591,711 个精确节点、零未决，独立审查的六个分片与原生完整运行的全部统计一致。新增 q34 必要资源：[秩—范数切线](supplements/yeo-rank-drops/Strengthened-Norm-Rank-Tangents.md)、[联合谱—迹精确证书](supplements/yeo-rank-drops/Joint-Spectral-Trace-Resource.md)及[三阶嵌套混合熵](supplements/yeo-rank-drops/Nested-Rank3-Mixed-Entropy.md)。d4 一般 q33、d8 q201、d16 q1048 及完整猜想尚未证明；数值松弛见证并非整数矩阵反例。新矩阵证明非端到端 Lean。

**四次降秩的新定理：** [q34 精确饱和证明](supplements/yeo-rank-drops/Q34-Fourth-Drop-Saturation.md)对任意 n≥4、q≥34 得出精确代价 F₄=64。原生与独立 V8 精确复跑一致，共 30,682 个节点，零未决。[资源插值定理](supplements/yeo-rank-drops/Precision-Resource-Interpolation.md)对任意 n≥k、4≤q<35 给出 F_k≥floor(16(q−2)k/33)+1。[有理标量松弛见证](supplements/yeo-rank-drops/Q34-Rational-Relaxation-Witness.md)不是矩阵反例，[+1 主空间过滤熵](supplements/yeo-rank-drops/Filtered-Plus-One-Entropy.md)又在零剩余能量边界排除了该见证。在该阶段任意 k 的 q34 尚未解决；无新增 Lean 定理计数。

**历史阶段：q33 曾只差一个单位（现已闭合）：** [固定四次降秩近饱和定理](supplements/yeo-rank-drops/Q33-Fourth-Drop-Near-Saturation.md)对任意 n≥4 证明 63≤F₄≤64。E=62 的 42,019 个精确节点全部排除，当时 E=63 尚未排除，现已[完成证明](supplements/yeo-rank-drops/Q33-Fourth-Drop-Saturation.md)。[+1 主空间角度—体积不等式](supplements/yeo-rank-drops/Filtered-Plus-One-Angle-Volume.md)与[整数矩阵的零主空间角度不连续例子](supplements/yeo-rank-drops/Nil-Filter-Angle-Discontinuity.md)分别给出辅助估计与方法障碍；不是原降秩问题的反例。 [稳健零主空间角度熵界](supplements/yeo-rank-drops/Robust-Nil-Angle-Entropy.md)在额外控制奇异值离散程度时恢复连续估计，但尚不足以证明 q34。

**q33 四次降秩已闭合：** [完整 q33 饱和证明](supplements/yeo-rank-drops/Q33-Fourth-Drop-Saturation.md)证明任意 n≥4、q≥33 的精确代价 F₄=64。强连通分块与整数 Gram 约束排除 E=63 的单核情形并缩小双核情形，最后 16,415 个精确节点独立复跑一致、零未决。[近约化核的秩连续性](supplements/yeo-rank-drops/Near-Reducing-Rank-Continuity.md)及[正则化行列式角度界](supplements/yeo-rank-drops/Robust-Nil-Angle-Regularized-Determinant.md)分别处理两个结构性障碍。在该阶段任意阶 q34 尚未解决，无新增 Lean 计数。 任意阶 q35 另获[独立全域 V8 复跑](supplements/yeo-rank-drops/evidence/q35-independent-full-v8-receipt.json)，591,711 个节点及全部统计与原生运行一致。

**q34 五次降秩闭合：** [五次降秩完整饱和证明](supplements/yeo-rank-drops/Q34-Fifth-Drop-Saturation.md)证明任意 n≥5、q≥34 的精确代价 F₅=80。新结构化简和 48 个代数次数的精确 Gram 检查，将最后情形严格归约到已验证的 R=47,H=3 四次降秩区间森林，并非直接外推。[三对数整数 Gram 约束](supplements/yeo-rank-drops/Three-Log-Gram-Resource.md)将 d=4 的能量减秩下界提高到代数重数的 13.186 倍以上，[Poisson 平均角度界](supplements/yeo-rank-drops/Robust-Nil-Angle-Poisson.md)强化先前解析估计。在该阶段任意阶 q34 尚未解决，无新增 Lean 计数。

**q34 任意降秩次数的一类结构定理：** [补空间秩受限饱和](supplements/yeo-rank-drops/Q34-Rank-Bounded-Subclass.md)证明当正交核分解中 rank X≤R 时，任意维数及次数都有 E≥16h。包含约化核，以及每个含 −4 特征值的强连通块代数重数为一的任意跨块耦合。原生及独立 V8 精确复跑共 58,133 节点、零未决；并得到该子类的低精度插值下界。在该阶段一般 q34 尚未闭合。

**历史阶段：q34 六次降秩闭合，q32 四次降秩推进（第78轮已闭合）：** [六次降秩完整证明](supplements/yeo-rank-drops/Q34-Sixth-Drop-Saturation.md)给出任意 n≥6、q≥34 的 F₆=96；最后两组精确森林分别 9,539 与 27,490 节点，独立复跑零未决。[q32 四次降秩](supplements/yeo-rank-drops/Q32-Fourth-Drop-Near-Saturation.md)在任意 n≥4 得到 63≤F₄≤64，E=62 的 16,517 个节点零未决，E=63 仍开放。[Riccati 谱因子角度界](supplements/yeo-rank-drops/Robust-Nil-Angle-Riccati.md)给出更强的奇异值尾部解析估计。在该阶段任意阶 q34 尚未解决，无新增 Lean 计数。

**任意阶的新算术资源与角度方法限制：** [两进截断根估值和中心结式](supplements/yeo-rank-drops/Truncated-Root-Resultant-Resource.md)把 Smith 约束转换为两组截断根估值，并引入中心结式估值约束，共根例外须逐一核验。[奇异值正对数尾的逐点障碍](supplements/yeo-rank-drops/Pointwise-Singular-Tail-Obstruction.md)与[完整幂零熵系数下界](supplements/yeo-rank-drops/Full-Nil-Entropy-Coefficient-Benchmark.md)分别证明：实幂零矩阵的未缩放正对数尾没有统一有限倍数界，平均能量不超过 0.675 时完整熵的独立线性系数也必须大于 15。这是对辅助方法的严谨限制，而非原整数矩阵猜想反例或新阈值。

**q34 七次降秩闭合：** [完整七次降秩饱和证明](supplements/yeo-rank-drops/Q34-Seventh-Drop-Saturation.md)对任意 n≥7、q≥34 得到 F₇=112。半单重数三、四的局部整数 Gram 余量分别至少 41、54，缩小了结构残余；四组独立精确森林共 59,744 个节点，零未决。[未过滤幂零列行列式分解](supplements/yeo-rank-drops/Unfiltered-Nil-Column-Determinant.md)给出另一类尺度 d 的必要体积约束，但数值松弛仍有可行点。在该阶段任意阶 q34 尚未解决，无新增 Lean 定理。

**任意局部代数重数的 Gram 约束：** [普遍局部 Gram 余量界](supplements/yeo-rank-drops/Local-Gram-Surplus-All-Multiplicity.md)证明无空行、空列的整数块含 −4、代数重数 a≥1 时 W≥13a+2，不要求半单性。强连通块求和得到 W_A≥13a_A+2c；因此一般 q34 的反例必须满足 13a+2c<15s。[相关谱–迹区间约束的精确整合](supplements/yeo-rank-drops/Q34-Correlated-Row-Integration.md)经独立审计，是新增必要条件而非已完成的全域区间搜索。在该阶段一般 q34 尚未解决。

**q34 新增任意阶结构子类：** [核格判别群与精确秩体积](supplements/yeo-rank-drops/Kernel-Discriminant-Rank-Bridge.md)证明 r₁−R≤ln J，其中 J=|4D_K| 是核格判别群乘 4 的像的阶。J≤2、各支撑强连通块的零特征值均半单（不要求 −4 半单）、或存在 s 个不重叠的奇异坐标主块（包括核有互不重叠支撑的基）时，q34 任意阶均达到精确下界。一般 q34 新下界为 F_k≥min(16k, floor((512k+32)/33)+1)。普通数学证明经独立审计；在该阶段一般 q34 和更宽区间尚未闭合。

**核格扭结量惩罚与精确局部化：** [非正交格拼接与斜对称体积下界](supplements/yeo-rank-drops/Kernel-Discriminant-Torsion-Penalty.md)为首个未过滤转移提供严格扣减项，原来可行的有理松弛见证现已被精确排除，但还有其它松弛参数未排除。[剩余矩阵的稀疏坐标局部化](supplements/yeo-rank-drops/Sparse-Residual-Localization.md)把任意维数的剩余修正严格限制在 O_d(R) 个坐标内；[显式整数格商](supplements/yeo-rank-drops/Localized-Integral-Quotient.md)只依赖局部块，高位有限 Smith 因子计数至多损失 b 位精度。书面数学证明与精确点复验均通过独立审计；在该阶段一般 q34 尚未闭合，没有新增 Lean 定理数。

**q34 精确子类扩展与高阶 Smith 精确压缩：** [r₁≤1.01R](supplements/yeo-rank-drops/Q34-Rank-Ratio-101.md)时任意维数任意次数均精确饱和，尤其 s≤H/12。八个截断区间的 45,480 个精确节点双环境通过；一般 q34 下界提高到 min(16k, floor(505344k/32491)+1)，另有加性改进。[高阶有限 2-主 Smith 因子的精确压缩](supplements/yeo-rank-drops/Exact-High-Smith-Compression.md)仅需有界表示和基础模数的外部拼接信息，并非保能量归约。[二次阶局部化界](supplements/yeo-rank-drops/Quadratic-Localization-Bound.md)把 d4 坐标常数降到 220。独立审计通过；在该阶段更宽区间和一般 q34 尚未解决。

**任意幂的新判别式资源：** [共享核格判别群分母](supplements/yeo-rank-drops/Common-Discriminant-Powers.md)给出新的高次幂下界；[嵌套 D₂ 转移惩罚](supplements/yeo-rank-drops/Nested-Discriminant-D2.md)进一步排除一个此前未排除的精确参数点，仍有其它未排除点。[任意幂嵌套传播](supplements/yeo-rank-drops/All-Power-Nested-Discriminant.md)用固定的图角度损失与不同层的商空间恢复逐级秩约束。三个普通数学证明均独立验收，精确测试点双环境一致，尚无新的全域闭合或 Lean 定理数。

**投影余数结构与共享奇异值资源：** [投影余数秩界](supplements/yeo-rank-drops/Projection-Residue-Rank-Classes.md)证明 d4 时 J≤4 均可精确饱和，并给出任意判别群下的加权对角余数充分条件。[首幂共享判别式线性资源](supplements/yeo-rank-drops/Common-D1-Affine-Resource.md)保留双倍体积成本与零主空间秩，在 141 个原未排除精确测试点中再排除 31 个。[共享奇异值组的约束](supplements/yeo-rank-drops/Joint-Singular-Discriminant-Quotas.md)给出任意幂精确恢复体积与共享能量预算；所列有理诊断点仍通过这部分约束。均经独立数学及精确点复验，非全域证明或新增 Lean 验证。

**部分层判别式与更强图空间体积界：** [部分层传播](supplements/yeo-rank-drops/Common-Discriminant-Partial-Layer.md)适用于残余幂次秩比 Xʲ 高的情形，保留精确体积补偿并进一步加强 L₁ 下界。[首幂双倍体积及共享耦合分配](supplements/yeo-rank-drops/Doubled-First-Power-Discriminant.md)以严格 .00649 间隙排除前一有理诊断点，另一个点仍满足这些特定约束。[图空间归一化体积界](supplements/yeo-rank-drops/Graph-Normalized-Eta0-Stack.md)利用实际零列耦合能量 η₀，缩紧该点前三幂未过滤上界。普通证明经独立审核，精确点双环境复验，无无限制 q34 结论。

**交叉分母与精确联合局部排除：** [交叉分母秩盈余界](supplements/yeo-rank-drops/Cross-Denominator-Rank-Surplus.md)把关键预算收紧为实际交叉块 dU 的分母群；dU 整数时 q34 达到饱和，并给出不能单靠小交叉能量控制分母群的反例族。[三幂联合 Farkas 局部盒证明](supplements/yeo-rank-drops/Q34-Coherent-Local-Box.md)用 20 个有理乘子排除五个参数各自 ±.00005 的整个区域（不论内部参数如何选择）。[共享对数精确诊断](supplements/yeo-rank-drops/Q34-Shared-Logs-Diagnostic.md)复现较强的 148 项约束旧见证及新图空间界对其的严格排除。均经独立数学及精确复验；在该阶段一般 q34 尚未证明。

**投影角度反馈与第二个精确排除点：** [角度约束](supplements/yeo-rank-drops/Projection-Angle-Leverage.md)由嵌套行列式界限制幂像上的实际耦合能量，对测试点的 U₂ 图空间上界至少改进 .019815402；[仿射反馈形式](supplements/yeo-rank-drops/Affine-Projection-Angle-Leverage.md)可直接用于联合线性约束，不增加外层维数。[第二个精确 Farkas 排除点](supplements/yeo-rank-drops/Q34-Coherent-Local-Box.md#5-independent-second-fixed-outer-point)由 19 个有理乘子证明，不限制 γ。独立审核和精确复验通过；无完整 q34 结论。

**降至四维的联合精确排除与总交叉秩：** [三个四维连续参数盒](supplements/yeo-rank-drops/Q34-Reduced-Four-Dimensional-Boxes.md)在不固定第三次幂秩与 +1 几何重数的条件下得到严格排除，15、22、17 个有理对偶乘子精确重放；中间盒使用新的联合角度约束。[Gram Schur 不变量](supplements/yeo-rank-drops/Gram-Schur-Resultant-Continuity.md)给出无维数限制的秩连续性、新的 q34 充分条件 m≤5R/907（m 为缺失的精确 Gram 特征根数）及 Smith 整除与代数重数约束。[总交叉秩判别式](supplements/yeo-rank-drops/Total-Cross-Rank-Discriminant.md)将整个耦合块的秩与共同格分母相连；[联合抵消](supplements/yeo-rank-drops/Joint-Nested-Cross-Cancellation.md)和[秩敏感投影重叠](supplements/yeo-rank-drops/Rank-Sensitive-Projection-Overlap.md)加强公共能量约束。普通数学证明经独立审核，局部证书精确复验；在该阶段一般 q34 尚未解决，未新增端到端 Lean 验证。

**有效 Gram 缺根不超过一：任意维数、任意降秩次数。** [完整 q34 子类定理](supplements/yeo-rank-drops/Q34-Effective-Gram-One-Saturation.md)证明只要预期的 s 个精确特征根 16 至多缺一个，就有 E≥16h；无需限制整个耦合块 U 的秩。任意可能反例都被严格缩减到六组剩余参数，四组复用已发表的精确域，最后 R=94、95 共 15,887 个根盒无须细分全部排除。[有理主动耦合包络](supplements/yeo-rank-drops/Active-Cross-Coupling-Hull.md)给出另一无维数限制的充分条件，特别包括 U_E=0 而 U0 非零。独立数学与精确计算审核通过；不是一般 q34 的完整证明，未新增 Lean 验证。

**直接的全幂主动格体积约束：** [新的整系数限制定理](supplements/yeo-rank-drops/Direct-Active-Lattice-Volume.md)由 A 与 AᵀA 在每个本原主动格上的像体积限制实际核行列式，并保留子式整除信息。对旧难点的 L1 下界提升到 .135199617，而原分配仅 .015091。仅简单的一次幂切线就严格排除了四个四维连续盒（三个新区域，一个更简洁的重证），有理乘子分别 12/12/12/11 个，无自适应行。[联合 Gram 能量与代数缺陷](supplements/yeo-rank-drops/Joint-Gram-Energy-Algebraic-Defect.md)用实际总耦合能量加强有效秩必要条件。普通证明及局部精确计算经独立审核；在该阶段一般 q34 尚未解决。

**反向格传递与秩面积约束：** [无维数限制的全幂定理](supplements/yeo-rank-drops/Reverse-Active-Lattice-Propagation.md)通过整数转置像联系相邻核行列式，仅用前两个秩及能量就得到慢速降秩的必要约束。[主动交叉秩熵](supplements/yeo-rank-drops/Active-Cross-Rank-Entropy.md)通过本原对偶格和 Smith 因子控制主动交叉块。[有效 Gram 缺根不超过二且秩盈余至多一](supplements/yeo-rank-drops/Q34-Effective-Gram-Two-Unit-Excess.md)为新的完整 q34 子类；最后两个森林共 15,887 个根盒、16,465 次精确访问，零未决。独立审查及原生/托管精确复算通过；并非一般 q34 或新增 Lean 定理。

**高秩比 q34 完整证明：** [全高秩比区域定理](supplements/yeo-rank-drops/Q34-High-Rank-Ratio.md)证明 b1≥1.12 时任意维数、降秩次数均达到饱和；19,087 次精确访问、9,543 次细分、零未决。结合已有 b1≤1.01 的定理，在当时一般问题只剩 1.01<b1<1.12，后由中心区间证明闭合。[反向有理两对数](supplements/yeo-rank-drops/Reverse-Rational-Two-Log.md)、[半根敏感三对数](supplements/yeo-rank-drops/Half-Root-Active-Rank-Three-Log.md)、[完整 Gram 的 Schur 余式](supplements/yeo-rank-drops/Active-Half-Root-Schur-Resultant.md)给出经审核的新约束。并非一般 q34 或新增 Lean 定理。

**有效 Gram 缺根不超过二：任意维数、任意降秩次数。** [完整子类定理](supplements/yeo-rank-drops/Q34-Effective-Gram-Two-Saturation.md)去掉了此前秩盈余至多一的限制；剩余 107 个归一化整数参数森林全部严格排除，共 10,421 个根盒、39,679 次精确访问、14,629 次细分、零未决。原生与独立托管精确复算逐项一致。没有限制耦合块 U 的秩；在该阶段一般 q34 尚未完整证明，未新增 Lean 定理。

**[四分之一网格的三次降秩完整下界](supplements/yeo-rank-drops/Q31-Closure.md)** · [中文摘要与复验](supplements/yeo-rank-drops/README.md) · [Lean 验证范围](supplements/yeo-rank-drops/VERIFICATION.md#q31-closure)

对 $`b=2,k=3`$，任意正整数精度 $`q`$ 和 $`n\ge3`$，我们证明 $`F_3(n;2,q)\ge3\min(\lceil q/2\rceil,16)`$。因此 q≥31 在所有维数精确代价为 48；q≤30 若三条路径放得下，则下界取等。Yeo 第 9 节中 d=4、k=3 的特定下界问题至此闭合。一般 b、k 以及路径放不下时的精确代价仍待研究。最后一段矩阵证明经过独立数学复核和精确有限行包络检查，尚非端到端 Lean 形式化。

对任意 $`d=2^b,Q=2^q,t=\lceil q/b\rceil`$，[首版定理](supplements/yeo-rank-drops/Rank-Drops-Beyond-Two.md)给出 $`F_k\ge k\min(t,2d)`$、平台之前的取等判据及 b=1 的完整下界和可达结果。[高精度扩展](supplements/yeo-rank-drops/High-Precision-Extensions.md)给出与维数及降秩次数均无关的充分精度阈值。[精度插值](supplements/yeo-rank-drops/Precision-Interpolation.md)将 $`d=8,b\mid q`$ 的路径精确区间推进到 $`t=56`$（路径须能放下），证明正规整数残差及实谱、零点半单残差的完整下界。原整数模型中 $`b\ge2,q>2bd`$ 的严格下界 $`F_k\ge2dk+1`$ 已完成 Lean 验证。

**一般化进展：** [统一高精度平台及结构化约简](supplements/yeo-rank-drops/Uniform-Saturation-and-Structure.md)把无条件任意 k 的充分平台推进到 $`d=4,q\ge39`$、$`d=8,q\ge209`$、$`d=16,q\ge1060`$；证明指定奇异强连通分量类别在任意非奇异块及跨块耦合下的累计尾界，并给出整数缩放核投影约简与只在一端接入核心的任意有向单位边树的排除定理。新增矩阵能量恒等式经 Lean 验证，余下新矩阵与群论证明仍属书面证明。[堆叠体积改进](supplements/yeo-rank-drops/Stacked-Volume-Threshold.md) 进一步将 d=4 任意 k、任意 n≥k 的无条件充分门槛降至 $`q\ge38`$。[一般堆叠体积改进](supplements/yeo-rank-drops/General-Stacked-Thresholds.md) 又把 d=8、d=16 的充分门槛降至 q≥206、q≥1056。[过滤堆叠体积改进](supplements/yeo-rank-drops/Filtered-Stacked-Thresholds.md) 又将 d=8、d=16 的充分门槛降至 q≥205、q≥1055。关键标量对数不等式已通过 Lean。[联合双乘子区间证明](supplements/yeo-rank-drops/Joint-Volume-Interval-Certificate.md) 又将 d=4 任意维数和降秩次数的充分门槛降至 q≥37。精确整数区间程序共处理 137,003 个节点，无未决区间，经独立复核。这是计算机辅助书面证明，而非完整 Lean 定理。[零特征值半单子类定理与 q36 障碍](supplements/yeo-rank-drops/Semisimple-Zero-and-Q36-Obstacle.md) 对该子类给出 d=4/q≥36、d=8/q≥199、d=16/q≥1036 的充分门槛，并推广至小零幂秩情形。q36 的精确标量松弛见证不是原矩阵猜想反例。[离散结构约化](supplements/yeo-rank-drops/Discrete-Structural-Reduction.md) 在固定实零空间维数时限制强连通潜在反例规模，并给出取整分块尾界的反例。[圆分结果式谱估计](supplements/yeo-rank-drops/Cyclotomic-Spectral-Charge.md) 将 d=4 零特征值半单子类降至 q≥34，并加强小零幂秩条件。[更广零主子空间情形](supplements/yeo-rank-drops/Nilpotent-Primary-Subclasses.md) 与 [强连通分块合成](supplements/yeo-rank-drops/SCC-Primary-Composition.md) 在明确的局部条件下覆盖任意跨块耦合；[常数项范数与截断扭结估值定理](supplements/yeo-rank-drops/Norm-Aware-Truncated-Torsion.md) 进一步在 Gram 不变的广义零主子空间或指定局部强连通块条件下，对 d=4、8、16、32、64 证明理想饱和门槛 q≥bd²，不限制不可约因子次数；d=4 零特征值半单子类则达到 q≥29。[更丰富圆分估计](supplements/yeo-rank-drops/Rich-Cyclotomic-Spectral-Charge.md)、[有界代数次数估值](supplements/yeo-rank-drops/Bounded-Orbit-Threshold.md)、[方法正间隙](supplements/yeo-rank-drops/Cyclotomic-Method-Gap.md) 另给出独立算术与方法论结果。[秩-范数对偶证明](supplements/yeo-rank-drops/Rank-Norm-Dual-Q36.md) 现将 d=4 任意 n≥k 的无条件充分门槛推进至 q≥36；精确覆盖 432,501 个参数节点，零未决区间。[谱剩余估值判据](supplements/yeo-rank-drops/Valuation-Residual-Block-Criterion.md) 覆盖更多含亏缺特征值的局部块及任意三角耦合；[圆分迹不等式](supplements/yeo-rank-drops/Cyclotomic-Trace-Resource.md) 为下一精度提供新的严格约束。[更强迹约束](supplements/yeo-rank-drops/Cyclotomic-Trace-Strong.md)、[归一化谱估计](supplements/yeo-rank-drops/Q35-Normalized-Spectral.md) 和[联合熵与线性规划约束](supplements/yeo-rank-drops/Joint-Entropy-LP-Resources.md) 已独立审查，提供 q35 的更强必要条件；[复合结果式迹约束](supplements/yeo-rank-drops/Composed-Resultant-Trace.md) 再将系数加强至 261/400，并证明这一类迹估计的上限障碍。[例外代数轨道消去](supplements/yeo-rank-drops/Exceptional-Orbit-Trace.md) 利用例外因子的估值余量绕过迹界上限障碍，使调整变量后的有效 LP 系数达到 .665（并非新的普遍迹界）。此阶段 q35 曾未闭合；[完整 q35 证明](supplements/yeo-rank-drops/Rank-Entropy-FM-Q35.md)现已证明任意 n≥k 的精确成本 16k。一般猜想仍未解决。

按时间顺序可复验：[三次降秩推进](supplements/yeo-rank-drops/Three-Drop-Refinement.md)、[终端链](supplements/yeo-rank-drops/Terminal-Chain-Obstruction.md)、[双奇异排除](supplements/yeo-rank-drops/Two-Kernel-Exclusion.md)、[单奇异迹障碍](supplements/yeo-rank-drops/One-Kernel-Trace-Obstruction.md)、[q=31 闭合](supplements/yeo-rank-drops/Q31-Closure.md)。固定 Lean 4.34.1 的补充包已有 **36 模块、267 个定理对象**经独立内核重放通过；其覆盖范围仅限列出的已形式化定理、矩阵多项式转移核引理（含非交换转置左乘）、堆叠体积标量不等式及条件算术引理，未覆盖最终完整矩阵证明，且与仓库默认 CI 分开。

## 高距离编码张量的多切面精度保护

**三元正交阵列的全局第三次降秩下界。** [精确模提升障碍](supplements/oa-cut-rigidity/Ternary-Third-Loss-Modular-Obstruction.md)证明：任意存在素数 p 满足 0<v_p(d)<2v_p(Q) 的整数精度（含所有匹配 d=Q≥2），普通复 CP 秩和边界秩的第三次降秩最低能量 F₃≥4。85,320 种无符号三位置支撑中 168 种通过多切面匹配条件，随后联合双坐标空间的格同余全部排除，覆盖任意误差符号和无界整数修正 B。独立 Python 与 JavaScript 精确复演一致，[新增 CI 复演入口](check_oa_cycle9.py)亦验证加权折叠图；[Lean 有限支撑证书](lean/OA9ThirdLossFinite.lean)覆盖所有通过匹配的三位置支撑并核验矛盾证书（168 种）；从张量秩到有限证书的数学推导仍为书面证明。能量 4 是否可达仍开放。

**通用秩—能量障碍与加权三元折叠边界秩分类。** [加权折叠定理](supplements/oa-cut-rigidity/Weighted-Ternary-Fold-Border-Rank.md)证明任意非零权重、第三层方向独立于公共方向时，D/B 三权重的乘积相同则普通复 CP 秩和边界秩均为 6，否则均为 7，排除整个加权公共方向结构中的能量 3 三次降秩。[通用秩—能量与分数投影核心判据](supplements/oa-cut-rigidity/Rank-Energy-and-Fractional-Projector-Core.md)证明任意精度（d≥2，|Q|≥2）下 E≥max(j,3j−n)，单位能量等号的所有切面有向匹配条件，以及高精度投影等号情况下非删除型最优扰动的递推加权 trade 障碍。书面证明独立复核，精确图计算复演；不声称新增 Lean 形式化、完整全局 F₃ 或首创。


**匹配精度三元阵列的精确谱：首降秩与二次降秩已闭合。** [傅里叶补全](supplements/oa-cut-rigidity/Fourier-Completion-Exact-Matched.md)证明对任意三元四阶完整阵列和整数 Q=d≥2，普通复数 CP 秩与边界秩的精确最小能量为 **F₁=1、F₂=2**。对 h=3^u（u≥1）的加法完整阵列，分块构造给出 0≤j≤2h²/9 的精确谱 F_j=j。是真实的复数 CP 分解，而非仅切面秩或有理数分解。在 Q=2d 时同一五词反例也提升为精确复数秩 7，例如 d=16、E=236。匹配精度全三词折叠的普通秩仍为 7，尽管三种平衡切面秩都为 6；一般第三次降秩问题仍开放。独立审查通过；[标准三元阵列匹配精度的实际 CP 上界见证](supplements/oa-cut-rigidity/lean437/current/FourierMatchedWitness.lean) 已对任意整数 d≥2 编译及内核复验。[通用整数误差下界](supplements/oa-cut-rigidity/lean437/current/GeneralEnergyLower.lean)与[标准阵列精确能量最小值](supplements/oa-cut-rigidity/lean437/current/MatchedEnergyExact.lean)也已通过编译及内核复验，形式化真正的 F₁、F₂ 普通复 CP 最小值。任意阵列的重标号、分块推广及边界秩仍为书面证明。

**高精度与中间精度的结构性分界。** [任意模数的统一定理](supplements/oa-cut-rigidity/One-Cut-Uniform-Modulus.md)：任意阶张量仅需一个可分离切面，无需最小距离或素数幂限制；当 ln|dQ|≥d² ln d+3d+2(ln d)² 时，所有降秩数 j 的精确最小整数误差能量均为 jd²。广义单切面类的渐近首项最优，并非高距离阵列的最优门槛。[单次降秩等号分类](supplements/oa-cut-rigidity/One-Loss-Equality-Classification.md)证明非删除型最优解必为等幅误差的完整子阵列，且 h^k 整除 d；无平方因子分母只能纯删除，也给出分块推广。另一方面，[严格中间精度折叠反例族](supplements/oa-cut-rigidity/Intermediate-Precision-Fold.md)在 Q=2d 时对任意三元四阶完整阵列构造真实普通 CP≤8、E<d²，覆盖所有 d≥71 及二进制 d=2^b,b≥4；该局部构造的渐近最优归一化成本约 .831142，并给出有理精度比的相变边界。[高阶折叠障碍](supplements/oa-cut-rigidity/Higher-Order-Fold-Barrier.md)证明在阶数≥6、E<d² 且 |Q|≥2d 时，任意权重的两层共同因子折叠不能在局部节省秩；不排除一般 CP 构造。书面证明均独立审查；标准阵列的 [d=16、Q=32 反例](supplements/oa-cut-rigidity/lean437/current/IntermediateFixedFourierWitness.lean)已通过 Lean 编译与内核重放，整数能量236，且该具体张量的普通复 CP 秩恰为7。不是所有近似张量的最小能量；参数族及其他一般结论仍为书面证明。

**匹配素数幂的真正重叠 CP 降秩。** [五项换四项构造](supplements/oa-cut-rigidity/Matched-Prime-Power-Overlap.md)：任意三元完整正交阵，在每个整数 Q=d≥2（含素数幂）下能量 2 即可实现 CP≤8；标准三元例的任意 d 构造已通过 Lean 完整核验。构造还能在字母表 h=3^m 的单个完整正交阵内叠加，匹配精度下以能量 2j 达到 CP≤h²−j，j≤floor(h/2)h/3。高阶计数障碍说明该局部模式不能直接推广到四因子以上。一般匹配精度的全局最优仍未确定。

**任意网格分母的中间精度精确谱。** [条件化切面方法](supplements/oa-cut-rigidity/Intermediate-Precision-Spectrum.md)将全部短中心标记固定在同一半边，同时避开所有长连接；在明确二项式条件下，真正 CP 降秩 j 所需最低能量为 jd²，覆盖素数幂 q>b（不必 q>2b），更强条件还证明最优残差全在码支撑内，已端到端 Lean 化。[临界网格的离对角误差必要性](supplements/unscaled-rank-saving/Off-Support-Error-Necessity.md)则对称稠密候选必须有 Q^(-1/r) 量级的离支撑误差，并非一般网格不可能性。[互补的稠密预解式构造](supplements/unscaled-rank-saving/Dense-Resolvent-Diagonal-Construction.md)对任意固定非零有理对角权重，在不限分母的有理网格上实现临界整数修正高度、误差量级和精确 CP／边界秩；其奇数分母部分必为 Ω(Q)，故不能解决原二进制网格问题。


**匹配精度及中间精度：结构性边界。** [新结果总览](supplements/oa-cut-rigidity/Matched-Precision-Summary.md)：素数幂网格下，单项替换或无重叠分解不能低成本降秩；合数网格则在 Q=d 和 Q=2d 存在真正降秩的无限族，两项 OA9 的八项 CP 构造已通过内核核验。另一项一般 Lean 定理证明在同一符号层允许的范围内，能量仅为 j 时所有平衡切面可同时降秩 j，但不代表 CP 降秩。[傅里叶对称性与不确定性](supplements/oa-cut-rigidity/Fourier-Symmetry-and-Arithmetic-Uncertainty.md)给出任意模数的对称型精确下界；中间精度的短路径和矩阵引理也已形式化。[临界网格多项式束](supplements/unscaled-rank-saving/Critical-Grid-Pencil.md)给出稠密候选的新必要条件；[强制有理预解式基](supplements/unscaled-rank-saving/Full-Support-Resolvent-Basis.md)将全支撑局部代数情形归约到单个正规幂零元。两者均非完整障碍。一般素数幂匹配 CP 问题仍开放。


[英文论文](supplements/oa-cut-rigidity/Simultaneous-Cut-Rigidity.md) · [中文摘要](supplements/oa-cut-rigidity/研究摘要.md) · [Lean 验证与复验](supplements/oa-cut-rigidity/VERIFICATION.md) · 未经同行评审

任意偶数阶 $`2k\ge4`$、任意 $`k`$ 坐标投影均单射的有限高距离支撑，令 $`A=T+QB+R/d`$，$`B,R`$ 为整数张量，$`d=a^b,Q=a^q`$，底数 $`a\ge2`$ 可为任意整数。当 $`q>b\ge1`$ 且 $`\sum R_x^2<3`$，最小复 CP 秩恰等于支撑大小；若 $`q>2b`$，残差平方和小于 4 仍成立。两条定理（包括四阶）已经端到端验证。原 Lean 4.19.0 证明包完整保留；[Lean 4.37.1 迁移](supplements/oa-cut-rigidity/lean437/README.md)提供四个独立可读的最小秩命题和全部 23 个展开源码模块，均已重新编译和内核复验。OLS3 保持原误差预算、少一位精度时最小秩为 9；之前同精度的下界是另一项结果。

**新的一般精确降秩代价谱。** [高距离增益及秩—能量定理](supplements/oa-cut-rigidity/Excess-Distance-Rank-Spectrum.md)证明更高码距带来的切面误差出现率下降；在高距离区间得到锐利的单点组合常数。在文中明确的码距与精度条件下，**任意降秩次数 j 的最小整数网格误差能量均恰为 j·d²**（复边界秩也成立）；严格条件且 |Q|≥3 下，最优误差只能删去码字。显式二次多项式求值码有 M³ 个非对角支撑点，d=Q=4 时精确代价为 16j。[完整普通复 CP 秩谱](supplements/oa-cut-rigidity/lean437/current/HighDistanceSpectrum.lean)现已在 2s<k 及文中素数幂、能量条件下完成 Lean 形式化，包括下界与达到构造。边界秩及严格最优者分类仍为书面证明。[影子装填定理](supplements/oa-cut-rigidity/Shadow-Packing-Rank-Spectrum.md)将数学结果推广至较小超额距离：固定 δ=D−k≥2 时，任意字母表的最坏单点出现率具有精确渐近阶 k^(1−δ)；D≥k+2 时 k≥2d²−5 即为充分条件。任意深度的必选坐标删除界及对应普通 CP 秩谱现在已[完成 Lean 形式化](supplements/oa-cut-rigidity/lean437/current/ListShadowSpectrum.lean)，不再局限于一步；全影子改进及匹配的渐近下界仍为书面证明。

**固定字母表与编码率。** [固定字母表定理](supplements/oa-cut-rigidity/Fixed-Alphabet-Visibility.md)与[双区域精化 Plotkin 界](supplements/oa-cut-rigidity/Refined-List-Shadow.md)现已在明确的有限条件下给出端到端 Lean 精确普通复 CP 秩谱，包括简明的二项式充分判据。即使 D≥k+1，固定字母表的单点出现率仍指数下降；固定 d 充分大维数具有全代价谱。固定超额距离下二元情形精确指数底数为 1/2，三元改进上界为 3√3/8（未证最优）。[编码率桥梁](supplements/oa-cut-rigidity/Visibility-Code-Rate-Bridge.md)给出真实出现率均值恒等式的 Lean 证明，并结合经典 TVZ 码显示不存在所有固定字母表统一小于 1 的指数底数。熵渐近、TVZ 推论及完全可见的字母表必要条件仍为书面证明。另有[原三误差精度下的四误差端点定理](supplements/oa-cut-rigidity/Four-Unit-Endpoint.md)覆盖所有 ≥8 的偶数阶、d≥3；[提高一阶整除精度](supplements/oa-cut-rigidity/Four-Unit-Stronger-Precision.md)覆盖所有 ≥4 的偶数阶。一般完整 OA 的全代价谱仍未解决。


**完整正交阵：精度决定秩稳定与失稳。** [长连接秩谱](supplements/oa-cut-rigidity/Minimal-Distance-Long-Join-Spectrum.md)适用于最小码距 k+1，即使每个非支撑点在每个切分都可见；改为计数长距离残差对、删除其公共顶点，排除任意三边游走（含往返环）。在文中充分整除精度和指数级增长的误差对预算下，[平均剪枝精确普通 CP 谱](supplements/oa-cut-rigidity/lean437/current/LongJoinExact.lean)已完整 Lean 验证：任意符合条件的降秩次数 j 最小能量为 jd²，且等号时无非支撑残差。更精细的书面系数、边界秩及符号分类单独列明。[与维数无关的高精度定理及 Fourier 最优构造](supplements/oa-cut-rigidity/High-Precision-Uniform-Spectrum.md)给出另一套书面精确谱及线性 MDS 阵列真实非删除型最优残差（例如三元秩 9→6，d=3，能量 27，在充分高精度下最优）。相反，[弱整除八项见证](supplements/oa-cut-rigidity/TwoWord-Rank-Saving.md)在 d=8、Q=2 时把三元完整阵列秩从 9 降至至多 8，能量 40<64，[真实张量与 CP 因子已通过 Lean](supplements/oa-cut-rigidity/lean437/current/LowCongruenceWitness.lean)。[通用双码字替换及秩一位置编码基线](supplements/oa-cut-rigidity/Positional-Rank-One.md)解释了高精度条件不能随意省略。这些构造允许无限制的整除修正，尚未确定两类精度之间的最优界限。

## 有向三角形与 Caccetta–Häggkvist 猜想

[English paper](CH-Three-Extra.md) · [新结果中文稿](CH-Three-Extra.zh-CN.md) · [不等大与有限阶](CH-Finite-and-Unequal.zh-CN.md) · [三块情形中文论文](CH-Three-Parts.zh-CN.md) · [前篇](CH-Partitions.zh-CN.md) · [Lean 源码索引](lean/README.md#directed-triangles) · [形式化范围](FORMAL-VERIFICATION.md#directed-triangles)

在非空的 $`N`$ 点定向图中，若每个顶点的出度至少为 $`N/3`$，是否必有有向三角形？**我们证明了若干特例。一般三块情形和完整猜想仍未解决。**

### 哪些限制已经去掉

以下结论都允许任意跨块连边。顶点传递指同一块内任意两点都可以通过该块的自同构互相对应，跨块的邻接关系不必保持。

- **[两个任意顶点传递块，加一个或两个点](lean/CHSmallThird.lean)** 必有三角形。两块的大小、内部度数都可以不同，无须内部扩张。额外顶点之间也可任意连边。
- **[额外加入三个任意顶点](CH-Three-Extra.zh-CN.md)** 时，只要前两块中有一块按度数扩张、大小为素数或少于 28 点，就必有三角形。这覆盖了原来的 16 点扩张障碍与任意非空顶点传递块搭配的情况。[大阶证明](lean/CHBothQuotients.lean)从 $`N=66`$ 开始，[全阶推论](lean/CHThreeExtraAllOrders.lean)还用到下方单独核验的有限阶结果。
- **[两块都不要求扩张](lean/CHBothQuotients.lean)** 的一族大小为 $`4q,5q`$，其中 $`q\ge7`$ 是奇数且不被 7 或 13 整除。一般情形下，反例的两块都必须能分解，其中一块有 4、7、10 或 13 点的商图。
- **[两块顶点传递加三个任意点，已覆盖至 98 点](lean/CHThrough98.lean)**。两块大小和内部度数均可不同，都无须扩张。至多 65 点用下方的独立结果。66 至 74 点用[两个七点商图及大小判据](lean/CHThrough74.lean)。75 至 98 点由[共同后继和两处计数](lean/CHCutReduction.lean)排除全部七组候选。$`64+32+3=99`$ 能通过简化数值判据，该判据只给出必要条件。
- **[第三块可任意大](lean/CHArbitraryThird.lean)**。三块大小为 $`m,n,t`$，其中 $`t>0`$。只要求第一块非空、顶点传递、内部度数为 $`r`$，第二块的内部出度至多为 $`s`$，且 $`m+3t\le2n`$、$`3s+2(m-3r)+4t\le n`$。第三块内部任意。[无穷族](lean/CHLargeObstruction.lean)把原 16 点图放进第一块，三块大小分别为 $`48t+16,42t+8,t`$。第一块的边界可比内部度数少五。[达到门槛的具体连边](lean/CHLargeExample.lean)也已形式化。
- **[三块大小接近时](lean/CHRounded.lean)**，最大块大小为 $`q=\lceil N/3\rceil`$、内部度数为 $`r`$。小块少 $`j`$ 个点时，正则度数可少至多 $`j`$，仍需边界下界。顶点传递时可用[整除检验](lean/CHWeakArithmetic.lean)。若块大小为 $`3r+u`$、$`1\le u\le3`$，则无三角形的顶点传递块不按度数扩张的情形已有[精确结构刻画](lean/CHLex.lean)。

### 不需要分块的有限阶结论

**[所有不超过 65 点的图](supplements/ch96a/Finite.lean)**，以及 $`N\equiv1\pmod3`$ 时至多 187 点、$`N\equiv2\pmod3`$ 时至多 125 点的图，达到 CH 门槛就必有三角形。包含任意 48 点图。证明将[字典序平方](lean/CHPower.lean)与 [Anders Houlberg 的出度界](https://aixiv.online/pdf/2612.09102v1)结合。默认检验覆盖[带前提的转换](lean/CHFiniteTransfer.lean)。[单独复验](supplements/ch96a/check.sh)使用 Lean 4.36.0 并引入外部证明。

### 其他已证情形

- **[三个等大的块](lean/CHFullDegree.lean)** 各有 $`m`$ 个点，每个点的块内出度和入度都为 $`r`$。只要每块满足[内部扩张条件](CH-Three-Parts.zh-CN.md)，就必有三角形。**对共同度数 $`r`$ 没有额外限制。** 素数阶顶点传递块自动满足扩张条件。允许某个点完全不向另外一块发边。
- **[三块大小均为 $`3r+1`$](lean/CHCeiling.lean)**，各自顶点传递，内部度数都是 $`r`$ 时，只需每个点向每块至多发出 $`r+1`$ 条边。前篇三块证明里的方向标记与大点集连边要求都已去掉。改用[各目标块的出度下界](lean/CHThreeBalance.lean)，还可以处理大小不同的三块。若各块大小均为 $`3r_i+1`$，这个结论可推广到五块。
- **[第二邻域定理](lean/CHSeymour.lean)** 可处理最小入度也达到 $`N/3`$ 的情形。本文独立形式化了已有证明，来源与论证见[附录](CH-Three-Parts.zh-CN.md)。
- **[两个顶点传递块](lean/CHParts.lean)** 可以大小不同，彼此间的边任意。另一个出度序列判据只要求其中一块顶点传递。
- **[任意有限多个顶点传递块](lean/CHFlow.lean)** 可用指定目标的判据。每块指定另一块，该块每个点只计这两块就有至少 $`N/3`$ 个出邻点。另一个针对等大块的[标记方向判据](lean/CHLift.lean)可以[检测出](lean/CHApply.lean)逐对检查会漏掉的[三层图中的三角形](lean/CHSharp.lean)。

## 双重误差下的张量秩

允许两种误差时，表示一张表最少需要多少个乘积项？一种误差很小，另一种可以很大，但每个位置都必须是 $`Q=2^q`$ 的整数倍。各篇论文研究网格精度、误差预算和表的结构如何影响最小秩。

[从拉丁方的基本模型读起](Latin-Square-Tensor-Rank.md) · [查看 Lean 覆盖范围与复验命令](FORMAL-VERIFICATION.md) · [版本与历史材料](#版本与历史材料)

## 原异或表可以直接降秩

[无缩放论文](Unscaled-Rank-Saving.md) · [Lean 主定理](lean/Unscaled.lean) · [逐项整数复算](check_unscaled.py)

**取 $`L=1`$，三比特异或从 8 项降到 7 项，四比特从 16 项降到 15 项。** 目标仍是原来的 0、1 表。先让高次项给出整数修正，再单独舍入每个乘积项的输出向量，两个输入向量保持相同。

更一般地，对 $`r\ge3`$、$`D=l(r+1)`$ 的有理对角型目标，`Saving.NoScale.unscaled` 证明了原目标的高度和误差能同时达到最优量级。每个 $`q\ge6`$ 都有至多 $`lr`$ 项的分解，充分大的 $`q`$ 时其复 CP 秩与复边界秩都恰为 $`lr`$。

| 未放大的目标 | 结果 |
| --- | --- |
| 整数修正高度 | $`\Theta(Q^{1/r})`$ |
| 临界高度下的最小相对误差 | $`\Theta(Q^{-1/r})`$ |
| 同时达到上述量级所需的最少小数位 | $`2q/r-O(1)\le p_{\min}\le\min(q,3\lceil q/r\rceil)`$ |

**有限精度**　[论文第 4 节](Unscaled-Rank-Saving.md)另给出带固定附加位数的参数。三比特从 $`q=24`$、四比特从 $`q=43`$ 起，相对误差均小于 $`1/2`$。这是充分条件。四比特在起点的修正高度约为 $`1.64\times10^{65}`$。主定理已完整形式化，有限精度推论的 Lean 覆盖范围见[核验说明](FORMAL-VERIFICATION.md#rank-saving-law)。

**构造的极限**　[自适应星形分解障碍](Unscaled-Rank-Saving.md#adaptive-star-obstruction)证明：对于对角权的绝对值均为 2 的整数次幂、四条及以上分支，若两个输入相同且满足文中的整数互素和平衡条件，则即使节点随精度改变、输出任意，也不能以仅差常数的最优位数同时达到高度、误差最优量级。三条分支有可达构造。结论限制现有的单块 Walsh 构造，而非所有 CP 分解；纸面证明已独立复核，尚未 Lean 形式化。

**整个双坐标构造类的障碍。** [自适应稀疏输入的自动规范化](supplements/unscaled-rank-saving/Automatic-Sparse-Inputs.md)取消公共星形输入原来需要的有理性和系数高度假设（包括最初不相同的复系数输入），并证明在临界原始高度下任意双坐标支撑图均被迫进入上述星形障碍。单纯重连稀疏图不足以走出旧构造，一般稠密分解仍开放。独立复核纸面证明，非 Lean 形式化。

**临界高度稠密正规形（书面证明）。** [整数展开正规形](supplements/unscaled-rank-saving/Critical-Dense-Normal-Form.md)突破稀疏输入限制：对实数、前两输入对称、第一展开秩≤r、临界整数修正高度和小误差的序列，非对角展开精确秩为 r，极限核方向只有有限多个有理候选，且修正列空间也只有有限种。在核全支撑情形，取子序列后修正矩阵只能落在固定有理截断多项式（正则幂零）代数中，排除了该情形下的半单多特征代数路线。若再限制输出展开秩，还产生平衡符号数及偶数维判别式平方类条件。二进制网格、核部分支撑或不对称稠密 CP 情形未解决；独立书面复核，未作 Lean 形式化。

## 旧插值公式为什么需要放大目标

[加权 Walsh 插值的最小缩放](Weighted-Walsh-Interpolation.md) · [必要性证明](lean/RankSavingWeighted.lean) · [构造与量级证明](lean/RankSavingFour.lean) · [精确复算](check_weighted.py)

把异或表从 16 项降至 15 项，给两个输入加权并允许节点有奇分母，可将原模板的固定放大倍数降至 **1/27**。下表只比较这三种插值模板。加入输出舍入后，下面的最小倍数限制不再适用。

| 模板内的最小正整数倍数 | 三比特，8 项降至 7 项 | 四比特，16 项降至 15 项 |
| --- | ---: | ---: |
| 不加权，二进有理节点 | 45 | 42,567,525 |
| 加权，二进有理节点 | 45 | 14,189,175 |
| 加权，任意有理节点 | **45** | **1,576,575** |

四比特的有理节点构造在所有 $`q\ge32`$ 时满足网格与整数修正条件。给定构造自身的复 CP 秩和复边界秩都为 15。**这组参数的相对误差从 $`q=307`$ 起才小于 1**，详见论文第 4 节的有限精度计算。Lean 分别核验了有理节点的缩放下界和达到该值的构造。[二进有理节点的一般最小倍数定理](lean/WeightedMinimal.lean)也已通过 Lean。

## 降秩比例与整数修正的代价

[论文与证明](Rank-Saving-Law.md) · [精确整数检查](verify_rank_law.py) · [Lean 定理 A、B](RankSavingBlocks.lean) · [核验范围与复验命令](FORMAL-VERIFICATION.md#rank-saving-law) · 未经同行评审

每组从 $`r+1`$ 项降到 $`r`$ 项，整数修正需要多大？对每个固定整数 $`r\ge2`$，本文给出达到高度下界的张量族。对具有有理对角分解的目标，允许一次与精度无关的固定整数缩放后，在输入对称的条件下得到三项最优量级。

| 临界修正高度 | 该高度下的最小相对误差 | 同时满足两项预算的最少小数位数 |
| --- | --- | --- |
| $`\Theta(Q^{1/r})`$ | $`\Theta(Q^{-1/r})`$ | $`2q/r+O(1)`$ |

**三比特异或的例子**　把目标固定放大 45 倍，可从八项降到七项。论文第 6 节证明，在文中指定的有理节点插值构造内，缩放倍数必须是 45 的倍数。第 6 节的下界只约束该插值公式。

**Lean 4.37.1 已验证定理 A、B。** [一般下界](RankSavingBounds.lean)覆盖输入对称的复边界秩。[分块构造](RankSavingBlocks.lean)给出实际的复 CP 分解。定理 B 只断言高度最优，误差和小数位数给出上界。

[任意比特数的异或推论](RankSavingScale.lean)与[三比特实例和模板限制](RankSavingXor.lean)也已验证。45 倍实例在所有 $`q\ge15`$ 时有七项构造，对充分大的 $`q`$，其复 CP 秩和复边界秩都恰为 7。

## OLS3 的精确秩

两张三阶正交拉丁方给出一个四阶张量，精确复 CP 秩为 9。把近似值限制在 $`1/Q`$ 网格上，扣除 $`Q`$ 的整数倍修正后，要求相对 Frobenius 误差至多为 $`1/Q`$。

| 二进制精度 | 最小复 CP 秩 | 证明进展 |
| --- | --- | --- |
| $`q\ge 3`$ | **恰为 6** | 六项构造给出上界，计算辅助证明排除五项及以下 |
| $`q=2`$ | 5 或 6 | 五项解若存在，残差只能落在四个候选轨道中 |
| $`q=1`$ | 5 或 6 | 已有六项构造，五项能否实现仍未知 |

Lean 已核验六项构造、部分代数恒等式和末轮 48 个输入的模运算。完整下界还需形式化上游枚举的完备性，以及从张量秩到切片条件的推导。

[论文与证明](OLS3-Exact-Rank.md) · [完整复算包](OLS3-Reproduction.zip) · [Lean 证书与独立核查](OLS3-Verification.zip) · [验证详情](FORMAL-VERIFICATION.md#ols3)

## 其他研究

下表列出各篇在自身假设下的结果。点击篇名查看具体条件，点击验证项查看 Lean 覆盖的定理。

| 论文 | 主要结果 | Lean 验证范围 |
| --- | --- | --- |
| [拉丁方张量的秩稳定性](Latin-Square-Tensor-Rank.md) | 当相对误差和 $`b/q`$ 趋于零时，$`D`$ 阶拉丁方的近似秩至少为 $`(1-o(1))D`$。这里 $`b`$ 是网格的小数位数 | [定理 1、引理 2、推论 3](FORMAL-VERIFICATION.md#latin-square) |
| [异或张量的等精度降秩](XOR-Tensor-Rank-at-Equal-Precision.md) | 至少两比特且 $`b=q\ge 7`$ 时，显式构造可节省四分之一的乘积项 | [定理 1](FORMAL-VERIFICATION.md#xor) |
| [圆锥曲线与张量秩 v1.1](Conics-and-Two-Error-Rank-v1.1.pdf) | 对文中的张量族，精度充分高时，参数能写成两个整数的平方和则最小秩为 3，否则为 4 | [定理 1、2 与推论 5 等](FORMAL-VERIFICATION.md#conics) |
| [S₃ 群乘法张量](S3-Precision-Threshold-16.md) | [16 位精度起](S3-Precision-Threshold-16.md)最小秩恰为 6，最低门槛未知 | [六项构造的系数恒等式与误差计数](S3SixTerm.lean) |
| [异或张量的整数修正下界](Height-Rigidity.pdf) | 两比特、秩至多 3、误差至多 $`4/\sqrt Q`$ 时，修正乘数高度至少为 $`\Omega(Q^{1/6})`$ | 暂无 |
| [异或张量的高度、误差与精度](XOR-Height-Tradeoff.pdf) | 固定位数、输入对称且修正高度 $`H\le 10Q^{1/3}`$ 时，秩至多为原秩的四分之三所需的最小误差为 $`\Theta_n(Q^{-1/3})`$ | 暂无 |

## 版本与历史材料

首页各专题链接指向当前稿。保留原路径供既有引用使用。压缩包保留各自的复算环境。自动检查以根目录及 [lean](lean/README.md) 中的源码为准。

- **当前 Lean 源码**使用 [Lean 4.37.1](lean-toolchain)。[统一检查](verify_lean.py)当前配置 177 个模块、至少 663 个具名公理报告（图论 116 个，其余 61 个含条件算术和局部证书）。此为构建清单，不代表端到端数学成果数量，见[复验步骤](FORMAL-VERIFICATION.md#rank-saving-law)。
- **拉丁方、等精度异或与圆锥曲线**共用 [Lean 4.37.1 证明包](MATH-Lean-proofs.zip) 和[源码复验说明](FORMAL-VERIFICATION.md)。[OLS3 活跃源码](lean/README.md)已用 4.37.1 重验，原证书包保留 4.37.0 记录。
- **异或张量**有[等精度论文 PDF](XOR-Tensor-Rank-at-Equal-Precision.pdf)、[构造验证脚本](verify_xor_rank.py)、[整数修正论文源码与脚本](Height-Rigidity-source.zip)和[精度权衡论文源码与脚本](XOR-Height-Tradeoff-source.zip)。
- **圆锥曲线**提供 [v1.1 LaTeX 源码](Conics-and-Two-Error-Rank-v1.1.tex)，另保留 [v1.0 论文](Conics-and-Two-Error-Rank.pdf)与[原版数值检查](check_conics.py)。
- **S₃** 见[模型与渐近证明](S3-Matched-Two-Error-Rank.md)。可分别复算[渐近下界](S3-Rank-Reproduction.zip)和 [16 位充分门槛](S3-Precision-Threshold-16-Reproduction.zip)。[早期门槛推导](S3-Effective-Precision-Threshold.md)保留供对照。

**统一 Lean 验收：** [同一版本复验覆盖表](LEAN-VERIFICATION.md)。[同一次 CI 运行](https://github.com/JA20261201/MATH/actions/runs/51915590894)已全部通过，统一使用 Lean 4.37.1 及指定 Mathlib 提交，包括原先使用旧版的 Yeo 和 CH 证明包。历史快照原样保留；书面结论不因此变成形式化证明。

## 尚未解决的问题

- **有向三角形**　能否覆盖三个任意大小、任意内部度数的顶点传递块？特别要处理[子块分解](lean/CHLex.lean)后，跨块边可以区分同一子块内各点的情形。
- **加权插值** 允许任意有理节点时，31 项及以上的逐素数下界何时可达？在无缩放下能否达到 $`2q/r+O(1)`$ 位？一般 $`r=2`$ 情形能否去掉固定缩放？
- **OLS3** 在前两档精度下能否只用五项？第二档的四个轨道只是残差候选。
- **S₃** 从哪一档开始，最小秩一直等于 6？
- **异或张量** 在两比特、输入对称、秩至多 3、相对误差至多 $`4/\sqrt Q`$ 时，最小修正高度的增长指数是多少？[后续论文](XOR-Height-Tradeoff.pdf)给出的范围是 $`cQ^{3/8}\le H_{\min}\le Q/8`$，适用于充分大的 $`q`$。
- **[六点 Pasch 交换](Pasch-Trade-Fixed-Power-Two-Error.md)** 的分离结果已覆盖固定份数。份数趋于无穷时是否仍成立？

## OLS3 早期笔记

以下笔记记录了不同阶段的构造与排除方法。当前的最小秩结论见[精确秩论文](OLS3-Exact-Rank.md)。

- [从九项到七项](OLS3-seven-terms.md) · [精确复算](verify_ols3_seven_terms.py)
- [第一档精度的六项构造](OLS3-first-grid-six-terms.md) · [逐格复算](verify_ols3_first_grid_six_terms.py)
- [有限精度下的展开下界与二阶反例](OLS3-finite-balanced-cut-criteria.md) · [奇偶矛盾复算](verify_ols3_finite_balanced_cut_example.py)
- [三个展开同为秩 6 仍不够](OLS3-Residue-Class-Obstruction.md)

### 2026 年 12 月 28 日：第十二轮精确代价分类与混合精度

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

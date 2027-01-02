# 研究进度 · Research progress

[最新手稿 · Manuscripts](publications/2027-01-02/README.md) · [中文首页](README.zh-CN.md) · [English](README.md)

**状态说明。** “已复核”指已有独立 AI 检查的固定版本；不代表人类同行评议、期刊录用或完整形式化证明。“复核中”表示仍可能改变，不作为已确立结论引用。时间按北京时间，仓库以 Git 提交时间为准。

**Scope.** This public research log records reproducible milestones. A checked manuscript is a versioned research draft, not a claim of priority. Work in review may change.

## 2027-01-02

### 已复核 · Checked

- [从构造到稀疏系数模 / From construction to sparse coefficients](publications/2027-01-02/groups/CoreObstruction/README.md)：用幂的 Smith 指数和相邻 Farey 分数证明自由子商的分母约束，扩大匹配上下界的适用范围。另给无稀疏条件的稳定格扩张下界及匹配族。附 77 项局部 Lean 目标和三组复算，非全文形式化。

- [移位循环与多对数额外秩 / Shifted cycles and polylogarithmic excess](publications/2027-01-02/groups/ArithmeticBlocks/README.md)：固定 q ≥ 3，以取整势函数和两层正系数分解在每个固定正密度得到整条序列的多对数上界。区分一般模与移位块模型的下界。附 128 项局部 Lean 目标、3,360 组路径及三类整数分块复算，不是全文形式化。

- [额外秩的尺度变化 / A change of scale in excess rank](publications/2027-01-02/groups/ExcessBarrier/README.md)：q = 2 时，以两层极点估计和大子式换格证明不限制构造的平方根障碍。固定 q ≥ 3 时，替换路径与数位分块去掉原有统一上界的 log log 因子。附 98 项局部 Lean 目标、矩阵与路径复算及数位验算，非全文形式化。

- [平均单位成本的阈值 / The unit-average threshold](publications/2027-01-02/groups/DenseCycles/README.md)：用两处边界修正和稠密循环证明平均秩趋于一的充要条件。区分一般模上界与特定分批模型的密度障碍。附 74 项局部 Lean 目标、10 个系数模及 5,629 组分批算术输入的复算。

- [共享循环与配对重数阈值 / Shared cycles and the multiplicity threshold](publications/2027-01-02/groups/SharedCycles/README.md)：用稳定格的初等因子和重叠窗口，证明合做与单份渐近同价的充要条件及全范围同阶界。附 49 项局部 Lean 目标和两套有限复算，未形式化实数逼近与绝对不可分解性证明。

- [单个限制配对的代价 / The price of a single restriction pair](publications/2027-01-02/groups/FreePrices/README.md)：证明单个配对的平方根渐近律和同类配对合做的无界节省；约化为零时建立格判据、双旗最小化和一族精确成本。附 95 项局部 Lean 目标及两套有限复算，未形式化完整上同调与矩阵推导。

- [配对限制余核何时达到维数下界？ / When do paired restriction defects attain their dimension bound?](publications/2027-01-02/groups/FreeSaturation/README.md)：禁止短块后，给出提升障碍公式、单向配对的达界半群、绝对不可分解实现和两倍阶的双层判据。附 79 项局部 Lean 目标及两套有限复算；绝对不可分解性等仍为书面证明。

- [指定 Jordan 型的有界核心 / A bounded core for restriction defects](publications/2027-01-02/groups/BoundedCore/README.md)：把指定第二范数像上第一作用的问题从最优类型扩展到任意类型。证明线性截断、两类零级修补和统一有限域转移。附 67 项局部 Lean 目标与三套有限复算，算术转移未形式化。

- [二阶第二因子下的可加性 / Additive costs for graded restriction defects](publications/2027-01-02/groups/BinaryCost/README.md)：对特征二的 Cᵣ × C₂（r 为 2 的幂且至少为 4），证明分次限制缺陷的最小自由块数对有限直和可加；第二因子换成四阶时则能无界节省。另给出最小 z 分层的指定作用判据。附 110 项局部 Lean 目标、86 个模的杯积复算及小维数穷举，不是全文形式化。

- [限制缺陷的乘积成本与无界节省 / The cost of multiplication in restriction defects](publications/2027-01-02/groups/MixedCost/README.md)：推进《哪些分次模能成为限制缺陷？》留下的混合配对问题。两群阶均大于二时给出最小满长块数的有界优化式、最终斜率和不可加族。附 88 项局部 Lean 目标、44 个模的杯积复算和有限域矩阵枚举。不是全文形式化，未判断一般情形是否真的出现斜率变化。

- [限制缺陷的分次模实现问题 / Graded restriction defects](publications/2027-01-02/groups/DefectModules/README.md)：对两个非平凡循环 p 群，给出保留杯积作用的正分次限制余核的实现判据。第一因子阶大于二时，除周期满射外只需检验前三次的端点条件。证明有限反向配对的最小满长块数，附 171 项局部 Lean 目标和三套有限复算。一般混合配对的最小成本未解。

- [奇偶次数的联合限制与满长块共享 / Sharing blocks across cohomological degrees](publications/2027-01-02/groups/JointCost/README.md)：对两个非平凡循环 p 群的直积，刻画同一模在所有正次数的限制缺陷及最小满长块数。两阶均大于二时给出嵌套关系的通用实现与跨域的全幺模最优秩见证；第二因子为二阶且第一因子阶更大时证明两类成本相加。沿用前稿第一因子二阶的结果。附 182 项局部 Lean 检查和四套有限复算，不是全文形式化。

- [限制缺陷能持续多久？ / Sharp block costs for two cyclic groups](publications/2027-01-02/groups/BlockCost/README.md)：把单次限制问题推进到全部奇数次，证明完整序列的满长块最优界与短块障碍，给出第一因子为二阶时的全次数判据。附 102 项局部 Lean 检查及直接解周期复形方程的有限复算。非 Klein 情形尚未解决任意指定第二作用的完整分类。

- [连通和中整数 p 的作用与高次因子最优界 / The integer prime in connected sums](publications/2027-01-02/geometry/PrimeShears/README.md)：对素域剩余域且有全高次不可分解因子分解的环，证明因子数与匹配后的活跃性不变，给出含幺因子列表数的上界，并为任意非活跃切空间维数构造达到上界的族。另给出指定同构提升判据。附 133 项局部 Lean 目标、图分解与整数进位复算；一般锐性构造是书面证明。

- [不变类的提升缺陷 / The range of restriction defects](publications/2027-01-02/verification/lean-20/README.md)：续验 [Hexagon 2701.01340v1](https://hexagonmath.org/2701.01340v1)。Lean 从交叉同态推出限制余核的商空间公式，在给定坐标下证明固定作用及双作用可变的完整取值范围。共 471 项检查目标（含原有 26 项），另附直接枚举交叉方程的有限复算。不含选基、通常维数的对应和后续刚性命题，未经人类同行评审。

- [同伦不动点的正规化子判据 / Normalizer descent for homotopy fixed points](publications/2027-01-02/groups/NormalizerDescent/README.md)：在 CW 型单连通空间上，将有限层匹配推进到完整路径分支，分别给出从局部恢复整体与仅保证存在的子群族判据。附二维反例构造、134 项局部 Lean 目标和 2,459 个有限群子群列表的复算；不含全文拓扑形式化。

- [从环路到相容截面列 / From loop images to a compatible tower](publications/2027-01-02/verification/lean-19/README.md)：续验 [Hexagon 预印本](https://hexagonmath.org/2701.00270v1) 的同时对齐引理。给定群胚、环路群坐标和障碍理论的相容条件，Lean 推出环路像与陪集，构造匹配全部局部目标的相容截面列。新增 55 项检查目标，独立复算 5,184 对有限模型目标。未形式化拓扑实现及同伦极限。

- [局部 Gorenstein 环的连通和分解 / Connected factors and cancellation](publications/2027-01-02/geometry/ConnectedFactors/README.md)：固定系数域时，用三线性型分块确定高次因子数，特征 2 下同一个环可有无穷多种不同构的高次补因子。一般局部环中，给出因子数不同和等数不同构的反例；奇素数混合特征下，即使各因子的 socle 次数任意高也会失去唯一性。附 160 项局部 Lean 目标和两套有限复算，不是全文形式化。

- [自然变换能延伸多远 / Delayed lifting of natural operations](publications/2027-01-02/groups/LiftingDuality/README.md)：在非线性限制的自然变换问题中，给出障碍空间的对偶和逐层延伸界，并把持续区间与 Iarrobino 的对称分解对应起来。附 81 项条件性 Lean 检查目标及有限复算；区间基构造和乘法秩分类仍为书面证明。

- [三个对象检测自然变换 / Natural operations on bounded test categories](publications/2027-01-02/groups/NaturalOperations/README.md)：在特征 2 下，对初等阿贝尔 2 群，固定线性方向和局部投射维数界，计算两种非线性限制同调函子间的全部自然变换与复合。有限图上的相容变换唯一扩展到指定子范畴，但不一定延伸到更高的界。附 76 项条件性 Lean 检查目标与 1,024 组有限复算，非全文形式化。

- [有限覆盖的联合限制与同时对齐 / Simultaneous restriction and alignment](publications/2027-01-02/verification/lean-18/README.md)：补验 [Hexagon 预印本](https://hexagonmath.org/2701.00270v1) 中的代数步骤。在给定乘积坐标与互素因子数据的正次数齐次模型中，Lean 算出转移权重，证明联合限制与加权转移互逆，并对齐各因子的不变陪集。新增 52 项检查目标，另复算两组一阶例子；未形式化整个拓扑拼接。

- [对象、映射与周期连接映射能识别什么 / Jets of restrictions](publications/2027-01-02/groups/RestrictionJets/README.md)：对特征 2 的初等阿贝尔 2 群，在局部投射维数受限的模类上，指向平凡模的映射秩就足以判定同调函子是否自然同构，反向映射则只与对象的维数检验等强。另给出不同源、目标界与对偶条件下的判据。附 62 项局部 Lean 声明与有限复算；局部投射维数和一般分类尚未完整形式化。

- [非线性限制何时等同于线性限制 / Descent and filtered obstructions](publications/2027-01-02/groups/MaximalLocus/README.md)：特征 2 下初等阿贝尔 2 群的通用同调层可从线性方向拉回，但特化后再取同调未必相同。给出域值限制像张满目标的充要条件、任意交换系数上的最大秩比较，以及可任意晚出现差异的滤过模型。附 33 项局部 Lean 声明和有限复算，未形式化谱序列或全文。

- [正次数看不见的扩张 / Invisible extensions in positive restriction diagrams](publications/2027-01-02/groups/InvisibleExtensions/README.md)：共享系数的补救办法不适用于所有模。对特征 2、秩至少为三的初等阿贝尔 2 群，给出由 Grassmann 簇参数化的不可分解模族，全部正次数限制映射可以同时对应，负次数的带标记乘法则能区别它们。附特例的 44 项 Lean 声明和有限复算；一般参数恢复未完整形式化。

- [有限限制检验的盲点与共享系数 / Limits of finite tests and a shared-scalar remedy](publications/2027-01-02/groups/TriangleMonodromy/README.md)：对秩至少为三的初等阿贝尔 2 群，构造了两种维数相同、但添加投射模后仍不能同构的模。即使遍历全部有限维交换系数代数、增广平坦映射和正次数，它们在原域上的限制余核维数仍相同。共享截断环系数在所构造的模族中可恢复全部初等因子，并非对任意模的分类。附 78 项局部 Lean 声明与三套 Python 复算。

- [从限制余核恢复稳定模 / Recovering stable Klein modules](publications/2027-01-02/groups/RestrictionProfiles/README.md)：对特征 2 的 Klein 四元群模，截断环上的限制余核维数在一个足够高的次数就能确定稳定同构类。任意固定正次数 m 的两点联合检验能区分所有非投射块，唯独长度超过 m 的右奇异块只看到总数。这不是只用三个实际子群的结论。附 63 项局部 Lean 证明及两套 Python 复算；分块公式的上同调推导未形式化。

- [固定循环作用下的一阶限制缺陷 / Restriction with a fixed cyclic action](publications/2027-01-02/groups/FixedAction/README.md)：对特征 p 上的两个非平凡循环 p 群，固定第二因子作用，缺陷恰可取 0 到满长 Jordan 块数之间的每个整数；两个二阶因子则以满长块数的一半下取整为上界且全部可达。附条件性 Lean 独立性证明及 1,029 组有限复算。AI 生成并经独立 AI 复核，未经人类同行评审，不主张已确认首创。

- [补群作用与不变类提升 / Lifting fixed classes](publications/2027-01-02/verification/lean-17/README.md)：在两个顶点集上对齐补群作用，给出模逆条件下的显式提升。另用 Lean 逐类验证非互素四维模的不变类不一定能提升。两个模块共新增 40 个核对目标。补验 [Hexagon 2701.00270v1](https://hexagonmath.org/2701.00270v1) 的部分步骤，非全文形式化，未经人类同行评审。

- [棱柱同伦与模型比较 / Homogeneous prism comparison](publications/2027-01-02/verification/lean-16/README.md)：在齐次等变模型中用显式棱柱算子证明不同截面诱导相同的正次数上同调映射，且与投影拉回互逆。补验 [Hexagon 2701.00270v1](https://hexagonmath.org/2701.00270v1) 所用的模型比较，新增 24 个 Lean 目标，附四组非零上同调比较。非全文形式化，未经人类同行评审。

- [商群上的限制和转移 / Transfer on cohomology quotients](publications/2027-01-02/verification/lean-15/README.md)：在同一个齐次上链模型中，证明转移和限制不依赖代表元，并在实际商群上核对两条复合公式。附五组有限复算，包括特征 2 下作用求和不等于乘以指数的例子。对应 [Hexagon 2701.00270v1](https://hexagonmath.org/2701.00270v1) 的部分步骤，非全文形式化，未经人类同行评审。

- [从余循环构造商群 / Homogeneous cohomology quotient](publications/2027-01-02/verification/lean-14/README.md)：补验 [Hexagon 2701.00270v1](https://hexagonmath.org/2701.00270v1) 正次数的代数步骤。由交错微分构造商群，证明投影满射且核恰为余边界，再推出轨道长度湮灭公式。Lean 新增 26 个目标，24 个有限商空间复算中 12 个非零。非全文形式化，未经人类同行评审。

- [齐次上链收缩 / Homogeneous contraction](publications/2027-01-02/verification/lean-13/README.md)：继续补验 [Hexagon 2701.00270v1](https://hexagonmath.org/2701.00270v1)。在给定表示下，构造任意正次数的等变原像，代替同时对齐步骤中预设的湮灭公式。Lean 新增 17 个目标，另附三组有限上链复算。非全文形式化，未经人类同行评审。

- [集中分配样本 / Concentrated samples](publications/2027-01-02/tensors/ConcentratedSamples/README.md)：多阈值计数与集中分配将指定求值模型的精确余数范围从 q 的线性量级提升到二次量级。若 b=o(n^(2/3)) 且节点充足，则对充分大的 n，轮换构造对所有 a≥1 同时最优。没有解决所有余数。19 项 Lean 声明和有限复算只覆盖部分步骤。AI 生成并经独立 AI 复核，未经人类同行评议。

- [从余循环构造转移 / Transfer on cocycles](publications/2027-01-02/verification/lean-12/README.md)：补验 [Hexagon 2701.00270v1](https://hexagonmath.org/2701.00270v1) 的同时对齐引理。在余循环表示假设下，先对代表元求和，再证明结果不依赖于选择，推导原先作为输入的两条转移公式。Lean 新增 19 个核对目标；另附三组实际有限群的一阶上同调复算。并非整篇形式化。

- [自适应补点 / Adaptive padding](publications/2027-01-02/tensors/AdaptivePadding/README.md)：在节点充足的指定拉格朗日求值模型中，用残余张量的次数控制补点开销，证明 n=bq+c、q≥6、1≤c<b 且 c≤⌊q/2⌋ 等范围内的精确最优长度。未覆盖全部余数。22 项 Lean 声明与有限域复算核对了部分步骤。AI 生成并经独立 AI 复核，未经人类同行评议。

- [用集合交集排除局部取等 / Obstructing local equality](publications/2027-01-02/tensors/ObstructingEquality/README.md)：在节点充足的指定求值模型中，用非均匀 Fisher 不等式为不同输入位置挑选互不重叠的样本子集，同时迫使多个局部估计不能取等。由此确定 n=bq+1（b,q≥2）时的最优样本数，连同前稿覆盖 b≤3 的所有情形。19 项 Lean 声明及有限域复算只覆盖部分步骤。AI 生成并经独立 AI 复核，未经人类同行评议。

- [互不重叠的样本约束 / Disjoint sample constraints](publications/2027-01-02/tensors/DisjointSamples/README.md)：在有足够互异节点的指定拉格朗日模型中，最少样本数与标量插值门槛的比值由前稿的上下界收紧为极限 2。给出最终精确公式，以及标签数能被 b 整除时的最优张量分类。部分有限情形仍未解决。30 项 Lean 声明和三份有限复算覆盖部分步骤。

- [插值与逐标签支撑分配 / Interpolation beyond scalar support packing](publications/2027-01-02/tensors/EvaluationRigidity/README.md)：在具有足够不同节点的指定求值模型中，逐标签分配的名额需求与可实现容量之比可以无界。b=1 时最少样本数为 2a(n−1)+1，并分类取等时的最高次分量张量。一般 b 下给出多项式判据和样本数界。25 项 Lean 声明及两份有限验算不代表完整形式化。

- [不可替代分量的容量上界 / Ordered transfer and capacity](publications/2027-01-02/verification/lean-11/README.md)：Lean 已在有序乘积坐标模型中证明容量定理。由实际行张成条件和对角展开推出，在给定条件下 b+1 个标签中必有一个可省去指定分量。49 项声明含前稿 4 项，非全文或外部抽象代数库的形式化。

- [不可替代的标量积 / Indispensable scalar products](publications/2027-01-02/tensors/IndispensableProducts/README.md)：若每个标签恰命中 a 次、每个位置的标量行张成坐标空间，且不可替代的标量积足以表示各自目标，则容量 b 给出截断自由词上的精确实现判据。缺少张成条件时，a≥3、b≥a+1 有任意域反例，只否定局部容量界。14 项 Lean 声明与有限复算覆盖部分步骤。

- [混合标量的分离判据与反例 / Separating mixed scalar rows](publications/2027-01-02/tensors/ScalarJetSeparation/README.md)：在规定的命中数与分离假设下，给出截断自由词的实现判据。任意域、a,b≥3 时，仅有全部命中位置的一阶分离，仍能让同一主分量承担 b+1 个标签。反例使用辅助分量，不是普通子秩非可加性的反例。23 项 Lean 声明和两个有限复算程序仅覆盖部分证明。

- [给定标量表的 Hall 判据 / A Hall criterion for prescribed scalar patterns](publications/2027-01-02/tensors/ScalarPatterns/README.md)：有序 (b+1)a 输入乘法，在单标签标量、每个标签限于 a 个指定位置的模型中，任意重叠都允许。对截断自由词，存在对角限制当且仅当标签能匹配给完整读取它们的分量，每个分量至多 b 个。一般分裂局部情形在文中根基条件下有必要性。7 项 Lean 声明及有限域程序覆盖部分步骤。

- [独立代表与同时消去 / Independent representatives and simultaneous cancellation](publications/2027-01-02/verification/lean-10/README.md)：Lean 验证了统一缺口稿中从秩不等式到同时选取输入的组合步骤，包含 Rado 独立代表定理的充分性方向及强制分量结论。45 项指定声明中含原稿 8 项；依赖明确的秩、局部实现和不可全消去假设，不是全文形式化。

- [有序乘法的统一缺口 / Uniform deficit for ordered multiplication](publications/2027-01-02/tensors/UniformDeficit/README.md)：m 个分裂局部因子，每个根基 J 满足 J 的 ab+1 次幂为零、J/J² 维数至多 b。对 (b+1)a 输入乘法，普通子秩至多 m(b+1)−m/6，适用于任意域和正整数 a、b、m。12 项 Lean 声明和有限复算覆盖部分步骤，非全文形式化。

- [强制标量位置与双份可加性 / Compulsory scalar slots and two-copy additivity](publications/2027-01-02/tensors/ScalarOwners/README.md)：有序 (b+1)a 输入乘法，b≥3，a≥1。截断至长度 ab 的自由词代数在任意域上的两份普通子秩恰为 2b，取消了前稿双份结论中的 b>a+2 条件。另给出多分量的亏二界，不等于一般可加性。9 项 Lean 声明和独立有限复算覆盖部分步骤。

- [移动单位与线性缺口 / Moving units below scalar saturation](publications/2027-01-02/tensors/MovingUnits/README.md)：k=(b+1)a 个输入，m 个分裂局部代数的直积，每个根基 J 满足 J 的 ab+1 次幂为零，J/J² 维数至多 b。在任意域上，m(b+1) 减普通子秩至少为 max{m/(a+1), bm/(b+a+2)}。对截断自由词，推出 b>(m−1)(a+2) 时的普通可加性，以及 b≥3 时直和率与几何边界子秩的严格差距。19 项 Lean 声明与有限域复算覆盖部分步骤，非全文形式化。

- [普通与几何边界子秩的严格差距 / Ordinary versus border subrank](publications/2027-01-02/verification/lean-09/README.md)：Lean 在词基坐标中验证 Hexagon 2612.13386v1 的有序自由词定理。对 b、a、m ≥ 1，任意域上单因子普通子秩为 b，直积普通子秩至少 mb、严格小于 m(b+1)。实际限制中的标量轴归属、满宽掩码及移动单位的矛盾均由证明导出。结合 b ≥ 3 的几何等式即得严格差距。有限基域的几何读法须转到无限代数闭包；未验证普通可加性或论文全文。

- [有序词乘法的几何边界子秩等式 / Exact geometric width for ordered words](publications/2027-01-02/verification/lean-08/README.md)：对应 Hexagon 2612.13386v1 中相同截断自由词代数直积的几何等式。Lean 在统一的矩阵限制闭包定义下证明 m(b+1) 可达、所有更大宽度不可达。上界使用逐行展开、空词列碰撞与交替多项式分离。无限域、b ≥ 3、a ≥ 1；不包括普通子秩、代数闭包的构造和全文形式化。

- [相同因子直积的几何下界 / Lower bound for identical factors](publications/2027-01-02/verification/lean-07/README.md)：对照 Hexagon 2612.13386v1 的有序词定理，Lean 在无限域上证明宽度 m(b+1) 的对角张量属于 m 个相同分量的矩阵限制闭包。证明覆盖混合坐标消失及多项式拉回。138 项指定声明含 123 项复用；不是上界、普通子秩或整篇论文的形式化。

- [相容模式的表示代价 / The cost of compatibility](publications/2027-01-02/geometry/CostOfCompatibility/README.md)：把有理节点曲线的最少删点数与每标签至多四个严格不等式的表示成本联系起来，误差至多线性。单一极小冲突只需二次代价，但几乎所有标号复形需要指数代价。Lean 检查仿射提升和极小核支撑；Python 复算 17,853 个有理案例，符号计数及几何结论未整体形式化。

- [一般矩阵限制与闭包 / Word restriction closure](publications/2027-01-02/verification/lean-06/README.md)：对照 Hexagon 2612.13386v1 的单因子下界，在无限域上证明宽度 b+1 的对角张量属于有序乘法的一般矩阵限制闭包。Lean 从全词基求和证明稀疏构造的合法性，再通过多项式专化与有限根论证处理零参数。123 项指定声明包含已复用引理；不含相应上界、普通子秩和多因子结论。

- [有理节点曲线与单位秩 / Rational nodes and unit rank](publications/2027-01-02/geometry/RationalNodesAndUnitRank/README.md)：只用分裂普通节点与有理开曲线即可实现任意有限相容复形，特征零扩域不改变模式。n 对互异节点构成极小不相容族时，所需最少有限闭点数是 2n²+O(n)，按有理数域计。Lean 检查商见证与直和独立性，另有四个有理数构造复算；非整体形式化。

- [单点支撑与整数关系 / Pinching with prescribed supports](publications/2027-01-02/geometry/PinchingWithPrescribedSupports/README.md)：在正亏格曲线上，有限次辅助删点允许将每组支撑合为一点，同时保留标记点的全部整数类关系。半正规曲线上每侧一个例外点就能实现任意有限相容复形，分支数不限。Lean 核对稳定子平均与抽象群中的关系保持，非完整几何形式化。

- [从实际字母表到对角系数 / Ordered-word certificate](publications/2027-01-02/verification/lean-05/README.md)：对照 Hexagon 2612.13386v1 的 §4.1–4.3，Lean 已连通四标签起点、扩张、任意正整数拉伸、实际截断基词乘法和归一化。任意合法输入产生的非零项指数非负，恰在对角线上为零。已核验 72 项指定声明；不是整个几何边界子秩定理的形式化。

- [仿射曲线的行列式判据 / Prescribed block ranks](publications/2027-01-02/geometry/DeterminantWindows/README.md)：任意秩向量丛上的分块生成判据包括奇异参数曲线。嵌入维数至多 2 时理想幂足够，从 3 起五阶截断即可给出反例。允许整体改选同一向量丛后，局部行列式条件可被共同幂吸收。Lean 检查双对角展开、五阶系数推导与离散最优性；整体几何证明未形式化。

- [第四批 Lean 证明 / Four preprints](publications/2027-01-02/verification/lean-04/README.md)：核对 2612.13377、13379、13382、13386 的 Hexagon v1 源稿，补上转移数组的群运算与回路条件、秩二修正、公共补空间计数以及有序词的起点和一般成本推导。六个模块、69 项指定声明。两批共十篇预印本现均有局部 Lean 证明，未宣称全文验证或平台认证变更。

- [共用商线丛的相容模式 / Common quotient lines](publications/2027-01-02/geometry/CommonQuotientNerves/README.md)：固定节点曲线、去点椭圆参数曲线与秩一端点，即使所有例外点集两两不交，也能实现任意含空集的有限向下封闭相容模式。给出凸表示维数比较和最优子族检测界。Lean 核对两项一般整数构造，Python 复算 7,020 个标号复形；几何与凸维数论证未形式化。

- [节点曲线上实现分支长度的秩成本 / Rank cost at a node](publications/2027-01-02/geometry/RankCostAtANode/README.md)：固定曲线、商维数与缺口后，同维参数空间的最坏最小秩可以不同。在具有非挠闭点零周类的光滑整仿射底上，乘以仿射直线后最坏成本不变。Lean 验证标量最优性、移位独立性及周期补位，另用 Python 核对 32,735 个满秩二元矩阵的两端公式；几何和交叉理论部分未形式化。

- [图判据的重数归并 / Graph multiplicities](publications/2027-01-02/verification/lean-03/README.md)：对照 Hexagon 2612.13376v1，补上从重复记录到总重数、再到奇边路径判据的推理。Lean 与 Nanoda 复核 16 项指定声明（10 项新增）。只处理同一成分的重复直和，不是一般独立约束的合并，也不是几何构造的形式化。

- [稳定吹起树的余长度半群 / Reflexive colengths](publications/2027-01-02/geometry/ReflexiveColengthTrees/README.md)：允许任意秩时，原始商长度与各正规分支长度的全部可实现组合由每个节点的两类数据生成。分支阶数全为一时，最小成本还能恢复不同的叶簇。Lean 验证了条件化的数值归纳及贪心最优性；Python 复核三个有限窗口的 6,635 对嵌套反身模。局部环构造、下降及识别界并非完整形式化。

- [第二批 Lean 验证 / Removing hypotheses](publications/2027-01-02/verification/lean-02/README.md)：有限覆盖论文中的二倍区间素数供给得到独立的有限计数证明，等变集合提升改为显式构造。有限欧拉极点论文中，周期独立性由不同素数与对数运算律推出。三个模块的 59 项指定声明包括 26 项新增声明，经 Lean 内核与 Nanoda 检查；不等于全文形式化。

## 2027-01-01

**预印本公开记录 · Hexagon preprints**（2027-01-01，v1）：[极化行列式判据](https://hexagonmath.org/2701.00268v1)、[有限覆盖分离](https://hexagonmath.org/2701.00270v1)、[阿贝尔簇平方判据](https://hexagonmath.org/2701.00271v1)、[仿射超曲面形变](https://hexagonmath.org/2701.00272v1)、[有限欧拉极点](https://hexagonmath.org/2701.00273v1)。五篇公开页均已核对。Public preprints, not peer-reviewed publications.

**预印本公开记录 · Hexagon preprints**（2026-12-31，v1）：[图判据](https://hexagonmath.org/2612.13376v1)、[粗扩张判据](https://hexagonmath.org/2612.13377v1)、[秩二障碍](https://hexagonmath.org/2612.13379v1)、[四阶张量稳定性](https://hexagonmath.org/2612.13382v1)、[乘法张量与有序词](https://hexagonmath.org/2612.13386v1)。五篇均已公开，更新了[当日存档](publications/2026-12-31/README.md)中较早的收件状态。预印本公开不等于同行评审。All five versioned records are live; the December archive describes the earlier submission stage.

### 已复核 · Checked

- [首批 Lean 证明与逐项范围 / Selected formal results 01](publications/2027-01-01/verification/lean-01/README.md)：6 篇公开预印本，8 个模块，71 项指定声明（含辅助引理与定义）。Lean 4.37.1 编译、逐项公理核对、导出内核重放及 Nanoda 通过。包括近似关系提升的抽象代数证明、给定谱秩表后的最小证书数及其他条件性结论。不是 6 篇全文形式化，不改变学术平台认证状态。

- [用分支长度识别共同截断展开 / Recognizing common jets](publications/2027-01-01/geometry/RecognizingCommonJets.pdf) · [验算 / Replay](publications/2027-01-01/verification/RecognizingCommonJets/README.md)：至少两个几何分支时，所有反身包含都符合普通长度限制，当且仅当完备局部环由各分支共用某个有限阶截断展开给出。相同剩余域次数下，固定端的可实现长度轨迹无法分辨共用的阶数。分裂时，秩至多二且商长度一的检验已足以识别这一类环；给出剩余域次数为四的反例说明非分裂时不能照搬。有限验算不替代一般证明。

- [指定商与反身族的分支长度 / Prescribed quotients and branch lengths](publications/2027-01-01/geometry/PrescribedBranchQuotients.pdf) · [验算 / Replay](publications/2027-01-01/verification/PrescribedBranchQuotients/README.md)：半正规余维一点上，用剩余域次数加权即可处理非分裂分支。给出固定源或固定目标、商为约化除子结构层的指定份数时，哪些分支长度可在同一个反身族中实现；允许分支闭包相交及仿射基底可约、非约化。程序验证有限整数和矩阵实例，不是一般证明。

- [逐分支控制 v2 复算包 / Branch control v2 replay](publications/2027-01-01/verification/BranchControlV2/README.md)：提供可离线运行的 Python 程序、预期输出、验证范围和版本清单。只核对列出的有限情形，不代表完整的 Lean 证明。

- [逐分支控制与固定端障碍修订版 / Independent branch control, v2](publications/2027-01-01/geometry/BranchControlV2.pdf)：新增第 6、7 节。对分裂普通多重点，若各分支闭包互不相交且分别同构映到其共同的像，在整仿射复参数基底、实际常商、反身纤维条件下，给出固定源和固定目标各自的长度与支撑充要条件。固定源时，同一分支持续缺失的连通区域内，若再缺至少一支，所余支撑只能有一种。

- [逐分支控制与固定端障碍 / Independent branch control](publications/2027-01-01/geometry/BranchControl.pdf)：固定整射影复簇与实际常商条件下，分类无挠纤维的多项联合保秩轨迹。两端可变时，反身纤维也可分别控制同一奇点上方的不同分支；固定一端时，在分裂普通多重点得到长度跳变定律，并给出反身性确实排除某些联合轨迹的曲面例子。未声称分类任意奇点上的反身固定端情形。

- [固定射影簇上的刚性或普适性 / Rigidity or universality for rank loci, v2](publications/2027-01-01/geometry/RigidityOrUniversality.pdf)：保秩刚性稿的修订版，新增定理 4.1。若固定整射影复簇不满足刚性条件，则在同一簇上，一个逐纤维反身、余核在基底上恒定的测试就能实现任意向量丛截面零集的有限布尔组合；拟射影基底上即所有可构造集。秩和余核可随所要实现的轨迹改变，不声称多项同步实现。

- [非仿射基底上的保秩轨迹 / Rank loci beyond affine bases](publications/2027-01-01/geometry/BasesAndRankLoci.pdf)：允许选择整射影复簇时，给定有限型复基底上，所有满足子集关系和空集条件的保秩轨迹恰由向量丛截面零集的布尔组合实现。若实际固定余核并固定一端，则全局函数给出更强约束；仅有逐纤维同构不足。
- [保秩刚性的归一化判据 / When is rank preservation rigid?](publications/2027-01-01/geometry/RigidityOfRankLoci.pdf)：固定整射影复簇，所有逐纤维无挠的平坦泛同构测试族都在连通基底上保秩状态恒定，当且仅当归一化中位于非正则余维一点上方的素除子能加入每个允许支撑。若失败，一对具有固定商的反身层族可实现相反跳跃。

- [保秩轨迹的三分法 / Variation of rank preservation in families](publications/2027-01-01/geometry/VariationOfRankPreservation.pdf)：固定整射影复簇，考察两端对基底平坦且逐纤维泛同构的凝聚层映射。反身反射对所有输入保秩的参数集合，在源固定时闭、在目标固定时开，一般为可构造集。反过来，在有限型仿射复基底上，满足子族包含关系且空集恒通过的这三类轨迹均可同时实现，且可用秩一反身层和固定余核。

- [固定双链曲面上的保秩轨迹 / Rank loci on a fixed pinched surface](publications/2027-01-01/geometry/FixedChainRankLoci.pdf)：在对称双链模型中，两条完整纤维必须各自留有缺口。由此分类满足固定源与指定余核的秩一反身层单射，得到这一模型内的最短链长公式。对于固定标签数，选定足够长的一条链，就能在同一曲面上用平坦族同时实现满足包含关系的主闭集保秩条件。

- [两类奇异曲面上的保秩规则 / Rank-preserving subfamilies on singular surfaces](publications/2027-01-01/geometry/TwoUniversalSurfaceClasses.pdf)：整射影复超曲面与半正规 Cohen–Macaulay 曲面分别都能实现全部有限向下封闭保秩规则（包含空集）。同时要求半正规与 Gorenstein 时，共同余核若来自一条光滑整曲线上的向量丛，则至多有两个极大面；多条不相交支撑对应完全二部图的边覆盖。若支撑允许为连通的有理节点树，则即使固定秩一反身源和树上的线丛余核，也能恢复全部规则。

- [同源同余核的保秩复形 / Rank preservation with a common cokernel](publications/2027-01-01/geometry/RankPreservationComplexes.pdf)：在整射影复曲面上，使用相同源和同构余核的秩一反身层单射，能实现任意包含空集的有限向下封闭族作为反射保秩的子族。所有余核支撑于同一直线。若另固定行列式除子类，则只有全部子集或仅空集两种模式。另给出单分支的 Hodge 指标障碍及一般情形所需分支数的指数级下界。

- [奇异簇上的反射与保秩判据 / Reflection on singular varieties: bundle targets and preservation of rank](publications/2027-01-01/geometry/ReflectionAndDivisorSupport.pdf)：对奇异整射影复曲面上的有限组泛点满射向量丛测试，局部丛类可反射当且仅当各测试两端等秩、行列式支撑避开奇点、合并支撑的不同曲线交矩阵负定（允许空支撑）。对任意维整射影复簇上的有限组泛点满射凝聚层测试，反身反射要么对所有对象保秩，要么把每个固定对象的充分正扭曲送到零。判据在归一化上逐分支检验，借助经典例外除子理论。

- [有限秩向量丛反射的两条分界 / Two boundaries for reflection in finite-rank vector bundles, v2](publications/2027-01-01/geometry/TwoReflectionBoundaries.pdf)：在光滑整射影复簇上，每组泛点满射的右正交类都可反射，当且仅当维数不超过 2。允许任意映射时，只剩点和射影直线。在维数至少为 3 时，任意组泛点满射若定义可反射的局部丛类，该类只能为零或整个向量丛范畴；对有限组向量丛映射，可反射当且仅当每条都是同构。

- [点碰撞反射与高维分界 / Point-collision reflections in vector bundles](publications/2027-01-01/geometry/PointCollisionReflections.pdf)：在固定光滑射影曲线上，有限步构造处理指定点向量消失条件的通用目标。若同一个丛取任意多份直和都不能分离标签，必有一对标签在某个固定点始终重合。若没有这样的点和标签对，两份直和就够。一般检测失败也有秩和斜率有界的见证。维数至少为 2 时，同样的点条件不再定义反射子范畴。

- [关联丛与半稳定丛的检测差异 / Universal subgroup detection for algebraic separation](publications/2027-01-01/geometry/AlgebraicBundleDetectorGaps.pdf)：对维数至少为 2 的固定光滑射影自由群作用模型，给出任意代数丛的检测充要条件。若不满足，可用行列式平凡、对每个极化都斜率半稳定的同一个丛见证失败。文中两族例子把关联丛的最少测试次数与一般代数丛作对比：从 q+1 次变为所有真子群都不够，或从 q+1 次变为 q²+q+1 次。这里比较的是子群数量，不是丛的秩。

- [二步幂零群的联合检测与仿射关联 / Universal subgroup detection and affine incidence sets](publications/2027-01-01/geometry/ClassTwoDetectorIncidence.pdf)：对于幂零类至多为 2 的有限群及其忠实传递作用，给出了子群族检测每个给定表示的充要条件。构造中，奇素数域上有限组二次方程的解对应指定测试族中不可省略的非中心方向。代数结论针对指定关联丛；连续情形限定于有限 p 群、指定秩上限与充分高维模型。

- [固定奇素数下的分离秩差异 / Orbit repair costs and fixed-prime gaps](publications/2027-01-01/geometry/FixedPrimeOrbitRepairGaps.pdf)：对文中两族足够高维的连通覆盖，固定奇素数 p 后，整体分离秩与各真子群分别选丛时所需最大秩的差仍可任意大。这个现象本身已有经典例子。文中求出二次相位扩张在指定低秩区间的精确修复代价，并展示某组子群能测准最小秩，却会漏掉某个给定表示的分离失败。

- [光滑射影覆盖的分离秩差异 / Proper-cover rank gaps and common-bundle detection](publications/2027-01-01/geometry/ProperCoverProjectiveRankGaps.pdf)：对每个奇素数 p，构造连通的有限 étale 覆盖。模型维数充分高时，整体最小分离秩至少为 n+p，所有真子群拉回各自的最小分离秩的最大值恰为 n。若要求分离丛来自同一个整体丛，在构造中只检验一个指定真子群就能得到整体最小秩。连续丛和代数丛均适用；这是加法差距，不是比值无界的结论。

- [真子群覆盖与二次型族分类 / Coherent proper-cover separation and quadratic pencils](publications/2027-01-01/geometry/CoherentProperCoverSeparation.pdf)：在文中的齐次二次型模型内，固定忠实不可约核表示和一个正则轨道。对奇素数 p、秩 b ≥ 2 的初等阿贝尔商群，存在同一提升在所有真子群覆盖上都允许分离、整体却对任意标量均无解的例子，当且仅当 b ≥ 3，或 b = 2 且 p ≥ 5。文中还分类了任意有限维空间上两个独立齐次二次型的共同仿射张成水平集何时存在。

- [循环检验与整体分离 / Cyclic scalar compatibility and Veronese frames](publications/2027-01-01/geometry/CyclicScalarFrameSeparation.pdf)：在文中固定表示类型的有限基底上，各循环覆盖可分别分离，却未必能共用一个标量。另有例子即便使用同一标量，各循环覆盖都能分离，但任何标量都无法实现整体分离。给出了二元齐次二次型铅笔的分类。

- [多方向的整系数分离障碍与标量选择 / Integral collision obstructions and scalar choices](publications/2027-01-01/geometry/IntegralCollisionSeparation.pdf)：这是下列整系数障碍稿的加强版，并非两项独立发现。对文中指定的忠实不可约核表示和自由标签，首障碍维数范围内的分离可用稳定子覆盖上的整系数欧拉类判定。在奇素数情形的 extraspecial 群上，对文中的各向同性内作用族，每个方向的条件都不可省略；另一个外作用例子中，原平坦丛无法分离，而对它作标量扭曲后得到的丛允许常值分离。

- [表示延拓后的整系数分离障碍 / Collision Euler obstructions](publications/2027-01-01/geometry/CollisionEulerSeparation.pdf)：对文中固定忠实不可约类型的奇素数 Heisenberg 群例子，有限基底上的分离必有整系数类 u^(p−1) 为零；维数不超过 2p−2 时此条件也充分。一个有限例子说明只将该类模 p 化会漏掉障碍。AI 生成并经独立 AI 复核，未经人类同行评议。

- [普通分离与等变分离的二面体群例子 / Dihedral separation](publications/2027-01-01/geometry/CompletedDihedralSeparation.pdf)：对文中的有限 p 群扩张、忠实且共轭相容的核表示及核自由作用的标签，建立配置空间的逐纤维完成化比较。再固定八阶二面体群与四个标签，只改变四维基底的胞腔附着，得到普通、真正等变、平坦三种行列式一分离秩的三组结果：(2,2,3)、(2,3,3)、(3,3,3)。第二组说明，丛本身有相同秩的等变选择，并不保证分离截面也能这样选择。

- [平坦球丛的局部截面为何不能拼接 / Local sphere sections](publications/2027-01-01/geometry/QuadraticLocalSphereSections.pdf)：前稿的纤维有理同伦型假设不能直接删去。用固定的克莱因四元群旋转作用构造平坦二球面丛，在有限四维 CW 复形上，逐素数做纤维完成后均有截面，有理化后也有截面，原丛却没有截面。关键在于二进截面与有理截面无法在共同的有理化空间中相容，并非相容数据的拼接失效。

- [有限单值下的整体提升 / Finite monodromy lifting](publications/2027-01-01/geometry/FiniteMonodromyLifting.pdf)：对纤维单连通、有限型且有理同伦型为有限个 Eilenberg–Mac Lane 空间之积的文中纤维化，有限 CW 基底上的提升存在性只需逐一检验有限群阶的素因子。应用于有限 p 群扩张时，指定秩及满足共轭相容条件的核表示后，Borel 空间上存在普通 U(r) 或 SU(r) 丛，等价于覆盖上存在相同类型的等变丛。球面基底上的秩二反例说明这并不逐个匹配同构类。

- [固定次数的射影酉丛实现 / Primary projective realization](publications/2027-01-01/geometry/PrimaryProjectiveRealization.pdf)：固定 k，在任意有限连通 CW 复形上，指定的中心提升类或扭 Dixmier–Douady 类能否由 PU(k) 丛实现，可以逐一检查该类所涉及的素数。这里 k 本身保持不变，还可保留已有局部映射的特征坐标至任意有限精度。由此去掉前稿在普通酉丛存在性判据中的五维限制，不表示任意给定的局部映射都能整体实现，也不取消分离截面的维数条件。

- [射影重数与五维跃迁 / Projective multiplicities](publications/2027-01-01/geometry/ProjectiveMultiplicityBridge.pdf)：在给定核表示的设定下，文章给出任意维数的必要条件，并对维数至多五的有限复形证明相应酉丛存在性的充要判据。对固定奇素数 p 和参数 s ≥ 2，文中的中心扩张族在二至五维骨架上的普通行列式一分离秩依次为 2、p、p、p²，平坦分离秩始终为 pˢ。五维时两者之比可无界。仅针对所构造的骨架，不断言该公式延续至更高维。

- [逐轨道 Brauer 周期与分离 / Orbitwise Brauer periods](publications/2027-01-01/geometry/OrbitwiseBrauerSeparation.pdf)：在有限 p 群扩张、核自由作用于非空标签的设定下，给出维数至多三的普通分离判据。一般有限三维复形上，即使核为中心循环群，行列式为一的基本检测秩为二，普通分离所需秩仍能任意大。四维的丛提升与配置分离须区分，不主张一般秩二的有限层充分性。

- [Hodge 极端权与跨数域系数下降 / Hodge–Schur descent](publications/2027-01-01/monodromy/hodge-schur-descent.pdf)：局部 Schur 指数受各局部因子的次数和 Hodge–Tate 权重重数约束，这一步不依赖互反性。在文中的全构件比较、连通性及根方向正则性假设下，可用同一个显式系数扩域处理所有混合张量次数。若另一数域满足文中的素数幂阶子群不动点条件，便可用它替代原基域来扩张系数，即使原基域不能嵌入它。得到的是逐个张量构造的共同交换子代数，不是整个张量范畴或几何投影子的下降。

- [局部单值与根系识别 / Principal monodromy](publications/2027-01-01/monodromy/principal-monodromy-markers.pdf)：对文中的连通相容系，用局部单值算子的 Jordan 块计算二阶矩。若达到由带标记形式权重决定的上界，就能恢复实际根系，并在达到上界的系数处比较实际阿贝尔部分。另对几乎单的导出群，主幂零元二阶矩相同足以推出群型和中心阶数一致。没有把坏素位的相容性当作已知结论。

- [混合定向与平坦分离 / Mixed inertia](publications/2027-01-01/geometry/MixedInertiaSeparation.pdf)：对不可定向闭曲面上的有限 2 群扩张，核不必交换。在秩至少二的范围，普通稳定分离所需秩至多为基本检测秩的两倍，平坦分离没有统一倍数上界。文中构造的一族覆盖在原亏格下普通最小秩为 2，平坦最小秩为 2ᵗ + 1（t ≥ 2）。额外的一维来自行列式障碍。

- [带标记根系的跨系数比较 / Marked root comparison](publications/2027-01-01/monodromy/marked-root-independence.pdf)：给定各处单值群连通的半单 E 有理相容系，如果各导出群几乎单、类型相同，且在 A₁、A₂、B₂、D₄ 四类中中心阶也相同，则复数上的表示群共轭，实际阿贝尔部分构成 E 有理相容系。另一条件只须在一个系数处检查：导出群在中心同源意义下由 Aᵣ 型因子组成，r ≥ 4 且不为 7、8，A₄ 至多一个，A₅ 数量不限。未断言存在共同 E 形式。

- [不可定向曲面上的二元障碍 / Torsion normal lines](publications/2027-01-01/geometry/TorsionNormalLineSeparation.pdf)：对核包含在中心中的有限 2 群扩张，文中的二元相容条件同时控制普通与平坦的稳定分离。即使增添任意多个平凡坐标，也未必能修复原有的单重特征。把整个基本表示复制一份则足够，并有一族例子达到两倍上界。适用范围包括核为中心子群但扩张不分裂的情形。

- [阿贝尔部分的有理性 / Rationality of the abelian part](publications/2027-01-01/monodromy/abelian-rationality.pdf)：在 [Böckle–Hui 猜想 2.14](https://arxiv.org/pdf/2404.08954v2#page=12) 的连通单值群假设下，原表示的 E 有理性可以传给实际阿贝尔部分的情形包括：导出群几乎单（不限类型和同源型），或者底域不含 CM 子域（例如有实嵌入）。两条都不要求 de Rham、相容系或一般互反猜想。另给出用无穷型和分解群检验的充分条件；在指定实系数嵌入和纯性假设下可再用复共轭。没有解决一般猜想。

- [任意有限 p 群核的稳定分离 / Constrained collision blocks](publications/2027-01-01/geometry/ConstrainedBlockSeparation.pdf)：**第 3 节勘误**：辅助扩张的乘法应使用乘子 α，不是 α⁻¹；核特征仍取逆，故用该特征作坐标时读到的才是 α⁻¹。行列式方程的可解性与文中结论不变。Corrected the extension law in §3, retaining the inverse kernel character. 去掉核须交换的条件。在秩至少二的范围，先满足不变性、行列式一、基本分离和受约束分块的周期条件，再加上行列式次数方程，普通稳定分离所需最小秩至多增加一。文中给出确实必须增加一的例子。充分大亏格的门槛只取决于标签数，未断言任意小亏格均有同一判据。

- [高维 Artin 弱因子的重数判据 / Weak Artin divisors and permutation saturation](publications/2027-01-01/monodromy/artin-saturation.pdf)：在一维弱因子定理的条件下，去掉共同的标量特征后，逐个分量检查单位根的重数就能判断任意有限像表示是否弱整除。若分量只置换单因子、每个循环绕完后不附加图自同构，那么对经投影分量群分解的表示，只需检查维数不超过连通部分的零权重数。文中给出带图自同构时的抽象反例，不声称已作算术实现。

- [一维弱因子与非连通单值群 / Weak rank-one divisors](publications/2027-01-01/monodromy/weak-line-cosets.pdf)：对于在任意有限扩域后仍绝对不可约的表示，一维弱因子若存在，就恰好是某个特征乘上投影单值群分量群的全部一维特征。存在性取决于连通分量的导出群上是否出现零权；若要求有限阶，则需在整个连通分量上出现零权。去掉共同特征后，每个元素的谱都包含其投影分量阶数对应的全部单位根。这是对不同根的结论，不保证任意重数。

- [非中心交换核的标签分离 / Inertia-character phases](publications/2027-01-01/geometry/InertiaCharacterSeparation.pdf)：有限 p 群扩张中的交换核不必居中。普通与平坦的行列式一分离，在充分大的亏格上都可由特征判据决定。障碍要在特征稳定子对应的覆盖上计算，原曲面上看似非平凡的关系可能在那里消失。一族非中心例子还表明，即使不增加亏格，平坦最小秩与普通最小秩的比也能任意大。

- [容纳指定 Artin 弱因子所需的秩 / Rank bounds for prescribed weak Artin divisors](publications/2027-01-01/monodromy/artin-rank-bounds.pdf)：给定有限 Galois 扩张 L/K，群为 G。要求一个在有限扩域后仍绝对不可约的表示，其非零 Artin 弱因子恰为 G 的所有一维特征。若指定连通单值域就是 L，最小秩为 3^μ(G)，其中 μ 表示实现忠实置换作用的最少点数。若不指定该域，则结合 [Lee 等人的阿贝尔商定理（推论 1.2）](https://arxiv.org/pdf/2612.17646v1#page=2)，最小秩为 3^μ(G 的阿贝尔化)。两者均有纯权零的几何构造。对更高维数上限，文中给出一般界，不声称总是最优。

- [指定绕数与曲面标签分离 / Stable annular lifts](publications/2027-01-01/geometry/StableAnnularCentralSeparation.pdf)：曲面加有限个平凡把手后，可同时提升给定的置换和各股的绕数。对有限模绕数有统一的大亏格结论，整数绕数只逐个映射稳定。应用于任意有限 p 群中心扩张：只要曲面亏格足够大，普通与平坦分离都有精确判据，所需亏格门槛仅依赖标签数。没有用更换有限商层替代加把手，也不声称任意小亏格均成立。

- [从局部公共根识别底域 / Recognizing base fields by weak Euler overlap](publications/2027-01-01/monodromy/marked-induction.pdf)：两数域次数均不超过 D，且两边的有限分歧 ℓ 进表示在任意有限扩域后仍绝对不可约。选不同于 ℓ 的素数 r ≥ 5，r > D²。对源表示做一次特选的 r 阶扭曲，再把两边诱导到有理数域。若在密度一的有理素数处两多项式都有公共根，且另一边诱导前的秩小于 3ʳ，则源数域嵌入另一数域。等号处已有二次底域的反例。这个尖锐性只针对公共根，不针对整除；结论也不把公共根等同于实际公共分量。

- [一个几何系统中的全部 Artin 弱因子 / All Artin divisors up to a dimension bound](publications/2027-01-01/monodromy/artin-divisors.pdf)：任给数域的 n 次 Galois 扩张 L/K 和整数 a ≥ 2，从 L 上一条亏格二曲线的雅可比簇构造 K 上的纯权零相容系。它在任何有限扩域后仍绝对不可约。有限像表示的特征多项式在密度一的素处整除该系统的特征多项式，当且仅当该表示经 Gal(L/K) 分解且维数不超过 aⁿ。这个范围内每个表示分别都能通过检验，却没有一个非零表示是实际子表示。

- [固定有限群的二次例外 / The binary exception](publications/2027-01-01/monodromy/fixed-prime-probes.pdf)：给定阶大于 2 的有限群 A，若 A 可解或在 ℚ(t) 上有正则 Galois 实现，选一素数 ℓ 使其 Sylow ℓ 子群的阶大于 2。对每个相对 Galois 群为 A 的扩张，只记哪些有理素数处的余次数最大公约数被 ℓ 整除。这些记录的集合确定底域，无需给定扩张间的对应。其他群需另加实现条件。三次循环扩张足够，二次扩张则不够：文中给出二次情形的完整判据，并构造了不同构底域之间保持弱 Kronecker 类的加性二次特征对应。

- [曲面上的一般标签分离 / Centered stabilizer obstructions](publications/2027-01-01/geometry/CentroidStabilizerSeparation.pdf)：在文中的中心扩张里，核为有限阿贝尔 p 群，换位子群由提升曲面关系给出的元素 z 生成。现在允许任意有限标签作用。对秩至少二的行列式为一的表示，逐个检查每种核稳定子对应商群的 p 阶方向；若有两个以上核固定的标签，还须含平凡字符。平坦情形另有重数整除条件。秩一单独处理，离散群与有限层的结论可能不同。

- [从一项余次数检验恢复数域嵌入 / One residue-degree test](publications/2027-01-01/monodromy/weak-kronecker.pdf)：肯定回答 [Phagan 预印本 v3 备注 4.17](https://arxiv.org/pdf/2408.09666v3#page=15)。所有有限阿贝尔扩张的弱 Kronecker 类组成的集合就能确定底域，不需要预先指定双射。更强的是，对给定数域 K 和任何大于其次数的素数 ℓ，存在一个特选的 ℓ 次循环扩张 L。逐个有理素数，只记录 ℓ 是否整除 L 中各余次数的最大公约数；若另一个数域的记录除密度零的集合外完全一致，它就包含 L 的一个副本，且其中 K 的副本被该数域的全部有理自同构逐点固定。因此 L 是这份记录对应的唯一最低次数域（相差同构），其全部自同构的固定域正是 K。另有底域次数有界时的正误差界。不是用有限个素数作判断，也不声称首解。

- [共同正规闭包与逐对线性无交 / Transverse abelian extensions](publications/2027-01-01/monodromy/abelian-closures.pdf)：给定两个不同构数域间的整对应和任意非平凡有限阿贝尔群，可以构造无穷多对相应扩张。两侧正规闭包相同，但在底层共同正规闭包上，任取跨侧两个共轭扩张都线性无交。群论部分还去掉了正规核相等所需的互素假设。文中区分 [Phagan 的预印本 v3](https://arxiv.org/pdf/2408.09666v3) 已证明的命题 4.2 与命题 5.6 中更强的合成域等式，并对后者给出反例。只讨论该预印本版本，不对期刊版作判断。

- [超平面标签与质心障碍 / Hyperplane labels and centroid obstructions](publications/2027-01-01/geometry/HyperplaneCentroidSeparation.pdf)：在文中指定的曲面群扩张和非自由标签族上，给定行列式为一的核表示，每个超平面 H 对应的非平凡字符（核恰为 H）的总重数，在 H 含指定中心元素时至少为 1，否则至少为 2。这些条件既必要又充分。把整条标签轨道减去质心，可检出只看单个纤维会遗漏的障碍。未断言适用于所有非自由作用。

- [二维线性群与射影线性群中的等价 / Equivalence in linear degree two](publications/2027-01-01/monodromy/degree-two-integral.pdf)：对任意域上的有限二维线性群或射影线性群，子群的局部整等价与可解等价一致，因而这类共同 Galois 闭包群不能给出局部整等价却局部不同构的数域对。非共轭例外投影到 PSL₂(q) 中两类 A₅，q≡±29 (mod 120)；线性情形还需相同的标量交。素域情形有 Scott 和 Sutherland 的直接先例，本文给出任意域分类及其标量提升，不断言这些对子全部在 ℤ 上整等价。

- [同一有限群的三种分离秩 / Cross-commutator multiplicities](publications/2027-01-01/geometry/CrossCommutatorSeparation.pdf)：固定奇素数幂 n，取 k≥2 且 k≡1 (mod n)。保留相同的初始 Heisenberg 群和标签，分别以自由群、曲面群和自由群直积为底，三座塔的平坦分离最低秩为 2、n、n^(⌈k/2⌉)。普通连续秩均为 2，代数秩均为 n^k。三个秩都要求行列式为一，每个充分高维数可分别选取合适的层，并非同一覆盖。抽象整除下界是 [Guérin 分类](https://arxiv.org/pdf/1609.06893#page=21) 的推论，本文重点是有限像实现与几何比较。

- [保持单位元的迹格等距 / Marked trace isometries](publications/2027-01-01/monodromy/marked-trace.pdf)：局部整等价数域的整数迹格在每一处都能等距且保持 1。若有复位，还可在 ℤ 上整体实现，因而迹零子格也整体等距。即便如此，对从指定素数集合选出的有限多个地方，局部代数仍能按任意指定分组出现差异。再要求保留三次迹，局部等距才必然保留乘法。全实情形未由此推出整体等距；低次数排除引用 Sutherland 的已有计算。

- [野惯性稳定子与整数迹格 / Wild stabilizers and trace lattices](publications/2027-01-01/monodromy/wild-trace-lattices.pdf)：对任一素数 p，若两个有限 étale ℚₚ 代数的嵌入置换模在 𝔽ₚ 上同构，则极大整环的迹格在 ℤₚ 上等距。这包括野分歧和 p=2。因而局部整等价数域的整数迹型处处等距；若数域有复位，则还在 ℤ 上等距。全实情形未断言整体等距。这里的等距不要求保持乘法。

- [曲面群的逐轨道平坦延拓 / Orbitwise flat multiplicities](publications/2027-01-01/geometry/OrbitwiseFlatSurfaceSeparation.pdf)：在指定的有限 p 群扩张沿曲面群拉回的情形下，各轨道的重数须且只须被对应曲面上的标量障碍阶整除。满足条件即可用有限 p 群像实现同一限制。对固定奇素数 p 及 m=pᵗ 的非中心例，在每个充分高维数选取合适的层，行列式为一的普通连续、平坦、代数分离最低秩分别是 m+1、m+1、m²。

- [惯性作用一致但局部域不同 / Pointwise matched inertia](publications/2027-01-01/monodromy/matched-ramification.pdf)：从自然密度为 1/32 的素数集中任选有限多个，可在每一个选定素数处独立指定任意有限分组，使两数域恰在同组时局部同构，其余各处一致。全实数域两两不同构且整等价，即使分组从未把某两者分开。共同局部劈裂域的群自同构逐点固定惯性群，在剩余域商上诱导恒等；各因子的分歧指数、剩余次数和差理想指数可配对相等。未要求固定 Frobenius 的指定提升。适当的非分歧扩张可消去这些局部差异。

- [曲面上的中心化子分支障碍 / Surface component obstruction](publications/2027-01-01/geometry/SurfaceComponentSeparation.pdf)：在有限二维分类空间的假设下，行列式为一的连续分离可归结为一个循环核扩张是否分裂。对固定奇素数 p，取 m=pᵗ、n=mᵃ，在每个充分高的维数选择各自合适的层，同一组有效标签在自由群底和曲面群底的两座塔中，普通连续、平坦、代数三种最低秩分别为 (n,n,mn) 和 (n+1,mn,mn)。

- [指定整等价数域的局部差异 / Prescribed local differences](publications/2027-01-01/monodromy/abelian-integral-tests.pdf)：从构造的一组自然密度为 1/32 的素数中任选有限多个，可在每一处指定整等价数域按局部同构分成哪些组；其他所有地方全部一致。共同正规闭包的每个分解群都是阿贝尔群。还能按每个素数各自的共同正整数倍指定一次因子个数。若同时指定检验所需的最少生成元数，各列必须在门槛大于二的等价类上保持常值。不是对所有素数或任意局部域类型的指定。

- [非交换商塔与指定截面 / Cohomological boundaries](publications/2027-01-01/geometry/CohomologicalBoundariesForInflation.pdf)：同一有限群和同一组标签，在两种允许的有限商塔上可以得到相反的秩二分离结论。主定理给出截面空间比较的上同调判据；六标签实例中，某个给定截面倒置素数后满足匹配条件却无法逐阶下降，另一个截面仍能下降。

- [整等价但局部不同构的数域 / Integral equivalence without local isomorphism](publications/2027-01-01/monodromy/integral-not-local.pdf)：针对 [Sutherland 2021 年讲义第 13 页问题 2](https://www.alinacarmencojocaru.com/AFDRT2021-AndrewVSutherland.pdf#page=13)，构造共同对称群正规闭包下的一对全实数域。两者在整数上置换模同构，ζ 函数相同，但只有一方可嵌入 ℚ₉₇，故拓扑阿代尔环不同构。这里改变了前篇模型的循环因子和作用；不是在前篇原群中找到了被排除的局部分解群。沿用 Sutherland §4.2 的固定陪集检验，区别在于证明整体整等价而非仅逐素数整等价。不作首解声明。

- [图子群的局部限制 / Local invisibility](publications/2027-01-01/monodromy/hertweck-local-invisibility.pdf)：对文中明确的 Hertweck 模型，虽然可解子群能区分两组作用，实际局部分解群却不能。论证包含中心取商，在指定群与图子群的每个数域实现中都成立。另可构造任意有限规模的全实数域族，共享一个正规闭包，其伽罗瓦群的交换子群为阿贝尔群，并指定有限多个素数完全分裂。没有证明一般整等价必然推出局部同构。

- [指定截面与路径分类 / Specified integral descent](publications/2027-01-01/geometry/AwayPrimarySectionComparison.pdf)：在指定的有限 p 群升层下，给定的整截面能否逐阶下降由其倒置 p 后的比较判定。保留同伦路径可描述不同下降方式。主比较适用于单连通 CW 型目标，前篇的存在性推论仍保留有限生成假设。三维球面的例子表明，逐阶可实现不代表一个有限层能实现全部截断。

- [整等价不推出可解等价 / Integral equivalence without solvable equivalence](publications/2027-01-01/monodromy/integral-graphs.pdf)：针对 [Sutherland 问题 3.6](https://arxiv.org/pdf/2104.01956v4#page=11)，由 [Hertweck 的正规化子反例](https://annals.math.princeton.edu/articles/10997)和经典双作用方法构造两个传递作用：整数置换模同构，但某个可解子群只在一侧有不动点。进一步得到单一商群检验及任意有限规模的全实数域族。此处数域在所有地方仍局部同构，不是对局部同构的反例。不作首解声明。

- [有限升层与环面零伦的等价判据 / Torus nullity](publications/2027-01-01/geometry/RationalNullInflationCriteria.pdf)：在指定的有限 p 群扩张和坐标升层下，目标二连通且各阶同伦群有限生成。任意高有限骨架上可选层得到截面，等价于离散模型存在一个截面，在某个允许的环面覆盖上能连续收缩为常值。定理 1 给出五个等价条件，允许更换截面；并不要求单个有限层适用于所有维数。另有反例说明，为何不能直接沿用任意一个给定的有理零伦截面。

- [哪些有限群能区分数域？ / Quotient tests](publications/2027-01-01/monodromy/quotient-tests.pdf)：以有限群映入共同正规闭包群后的固定嵌入数作比较。对同次数的一对数域，能区分它们的群恰由一张有限清单刻画：有清单上某个非平凡群作商即可，反之亦然。定理 1 和 6 同时实现相容的多对象表和单调图表，构造可取全实且同用一个对称群正规闭包；循环检验一致时还能保证所有地方的代数同构。定理 7 同时刻画一般、可解及模素数循环检验的最少生成元数。第 4 节应用 Smit 定理解释 L 函数检验，并非新互反定理。

- [全部模数的首次区分长度分类 / Divisor profiles](publications/2027-01-01/monodromy/divisor-profiles.pdf)：对于同维且在辛相似群中开的一对像，模 B 的首次区分长度恰是 f(gcd(B,M))。这里 f 是某个正整数 M 的因子上的正整数或无穷值函数，f(1) 为无穷，且沿整除关系不增加。反过来，每张这样的表都能由同一数域上的一对绝对单纯、几何不同源的超椭圆雅可比簇实现，包括二进高层。定理 4 同时处理任意有限族：对符合上述形式的对称两两门槛表，只要各模数、各长度下要求的分布相等关系满足传递性，就能共同实现所有两两门槛。分类的是联合共轭分布首次出现差异的长度，不是分布本身；维数与数域可以随表变化。有限基论证属标准工具，重点在于同时实现所有幂次和交叠条件。

- [两个素数的深层联合差异 / Two congruence depths](publications/2027-01-01/monodromy/two-depth-entanglements.pdf)：任意两个不同奇素数、任意首次区分长度，可以先固定一对有理数域上的曲线。给定两个至少为二的指数后再选择共同数域，使每个单素数的完整像相同，但联合模数恰在同时达到两道门槛时才能区分。另给出互素核情形下两个局部共轭能否合并的双陪集判据。

- [中心阶二的任意商秩判据 / All-axis separation](publications/2027-01-01/geometry/ScalarHorizontalAssembly.pdf)：对于文中指定的坐标扩张，保留的中心子群为二阶，商是任意多个同阶循环 2 群的直积。给定非空、中心作用自由的有限标签集，任意高有限骨架上存在行列式为一的复秩二连续分离，当且仅当模二交换子型的秩至多为二。每个轨道压至三轴后保留相同的水平丛，从而可同时合并。扩张层可以依赖骨架维数。

- [任意指定素数组合的区分门槛 / Support universality](publications/2027-01-01/monodromy/support-universality.pdf)：对预先指定的有限素数集（可含 2），把空集门槛定为无穷，并要求加入素数时门槛不能上升。任何这样的正整数或无穷门槛表，都可由同一数域上一对超椭圆雅可比簇实现。每个模数的首次区分长度只取决于其中出现了哪些指定素数，不要求共同的二进层。对象绝对单纯、几何不同源，比较的是联合整共轭分布而非逐个元素的相等性。

- [单个素数看不出的联合差异 / Cross-prime entanglements](publications/2027-01-01/monodromy/cross-prime-tuple-entanglements.pdf)：可以先固定一对超椭圆曲线，再选择任意多个允许的辅助奇素数并作一次有限扩域。两边每个素数处的完整紧像都相同。只有模数同时包含所需的二进层和全部指定的辅助素数，才会在预设的元组长度首次区分两边。曲线的亏格不随辅助素数个数增加。第六节进一步处理有共同二进条件的重叠组合。

- [五轴的带符号三点比较 / Signed triple descent](publications/2027-01-01/geometry/SignedTripleFiveAxisSeparation.pdf)：对素数二的指定模型，三轴、四轴的无序对翻转与负平方判据在五轴仍为充要条件。此时三点比较中的余不变量可能含二阶扭结，证明通过修改有限层提升消去剩余差异，同时保持之前的配对数据。文中的例子展示了系数中的扭结，不是分离失败的反例。

- [纯权重一的联合区分门槛 / Pure adelic tuple spectra](publications/2027-01-01/monodromy/pure-adelic-tuple-spectra.pdf)：对任意非空有限素数集，给每个素数指定一个不小于二的整数。存在同一数域上的两条超椭圆曲线，其雅可比簇绝对单纯、几何上不同源，几何自同态环均为整数环。在各指定素数处，模数中的指数足够高后，首次能区分两边联合整共轭分布的元组长度恰为指定值。一般模数取已达到所需精度的各项中最小的一个；若没有，则所有长度均同律。可指定长度而非起效精度，也不意味着各处 Frobenius 逐一相同。

- [完整紧像与全素数联合观测 / Full compact mixed Tate images](publications/2027-01-01/monodromy/full-compact-arity.pdf)：给定 s ≥ 3 和素数 ℓ₀ ≥ 11，存在同一数域上的一对混合 Tate 动机，逐素数选取稳定整格。对少于 s 个独立元素，其完整紧像的联合整共轭分布在所有有限模数下都相同；到 s 个元素时，某个 ℓ₀ 的幂次模数可以区分。跨素数使用的是同一组抽样，不是把各素数的边缘分布相乘。数域和表示维数可随例子变化。这不是逐元素共轭结论。

- [标签对翻转与素数二的分离判据 / Flipping pairs](publications/2027-01-01/geometry/FlippingPairSeparation.pdf)：在三轴和四轴模型中，除原有负平方证书和逐点条件外，还要在同一证书上检查指定的无序标签对稳定子。中心阶二时，至多一个非零交换子块是充要条件；中心阶为至少四的二次幂时，两个轨道就能构成通过原检验而无法分离的反例。范围限于文中规定的扩张与自由作用。

- [紧开子群的辨认无统一界 / Compact unipotent images](publications/2027-01-01/monodromy/compact-unipotent-arity.pdf)：固定 ℓ ≥ 11，任给 s ≥ 3，都能构造一对混合 Tate 动机。两者的代数幺幂根相同，交换化维数都是二。但对实际幺幂核，少于 s 个独立元素的联合整共轭分布在所有有限精度下都相同，恰到 s 个才可区分。每对例子共用一个数域；数域和表示维数可随 s 改变。比较的是核上的分布，不是整个 Galois 像。

- [三点旋转与模三外平方 / Rotating triples](publications/2027-01-01/geometry/RotatingTripleSeparation.pdf)：素数三、商秩五时，原负平方判据还不够。对指定的中心循环扩张及标签模型，需要同一份证书在每个相关的旋转三点组上都满足模三外平方为零。两项合起来是充要条件。第 8–10 页的七轨道例子通过原判据，但所有允许的证书都违反新条件。这里允许层级随骨架维数变化，不含素数二或更高商秩。

- [六轴模型的二局部转移 / Six-axis descent](publications/2027-01-01/geometry/SixAxisTransfer.pdf)：对 p ≥ 5 的指定六轴模型，负平方证书是任意高有限骨架上存在行列式为一的连续秩二分离的充要条件，允许层级变化。通过在圆周邻域内修改局部化的参考构型，同时保持普通构型的相对边界同伦，再用奇数次覆盖转移回整系数。这一论证没有覆盖素数三和七轴模型。

- [带标记元组的恢复阈值 / Marked Frobenius tuples](publications/2027-01-01/monodromy/marked-tuple-recovery.pdf)：在文中开像等假设下，设 r 为非平凡幺幂根交换化的维数。以同一整格为参照，同时比较 r 个带标记元素的各层统计，就能在整换基意义下辨认这个代数幺幂根。从 r = 2 起，每个 r 都有少看一个就分不出的算术例子。统计可以用有限模间的映射计数表达，但各素位独立的特征多项式不够，也没有给出有限取样算法。

- [半单性传递与双塔检验 / Semisimplicity transfer](publications/2027-01-01/monodromy/semisimplicity-transfer.pdf)：对同一源群上的有理 ℓ 进表示，单位元附近逐元素的单向半单性传递，等价于联合代数像向第一像的投影核没有非平凡有理幺幂元。若特征多项式相同，文中的数域情形可在初步有限扩域后，用第一表示分点域内两座子域塔的有限自同态不动元计数极限检验代数因子分解。Hodge–Tate 情形一座即够；这不是有限精度算法，也不判定表示共轭。

- [相同分布与不同群结构 / Equal single-element integral distributions](publications/2027-01-01/monodromy/unipotent-haar-distributions.pdf)：固定一对混合 Tate 动机，任给有限组素数 ℓ ≥ 5，可作一次共同有限扩域并选取稳定整格，使单元素整共轭类在所有有限精度的联合分布相同，幺幂根却分别是交换群和海森堡群。不是同一 Galois 元素逐一共轭，也不主张一个扩域同时适用于无限多个素数。

- [商秩五与三点障碍 / Triple-relative descent](publications/2027-01-01/geometry/TripleRelativeFiveAxisDescent.pdf)：对 p ≥ 5 的指定中心循环扩张及五轴模型，负平方判据仍是任意高有限层骨架上存在行列式为一的连续秩二分离的充要条件，允许层级随维数变化。证明处理三点相对障碍及严格配置的整格匹配，不外推到更高商秩。

- [有限元组上的同时整共轭 / Simultaneous integral conjugacy](publications/2027-01-01/monodromy/bounded-tuples.pdf)：每给定一个 k ≥ 2，存在一个固定秩的无穷环面型 1-动机族。对每个系数素数，各地方的整 Tate 模两两同构，任意 k 个 Galois 元素也能同时作整共轭；但选取圆分特征核中的 k+1 个元素便可区分。即使作有限基域扩张，整体表示仍两两不同。秩可随 k 增长，比较的是混合权重表示。箭图限制的直接先例见 [Bissinger–Farnsteiner](https://arxiv.org/abs/2403.00079v1)。

- [谱密度的主项与单位纤维 / Leading spectral tubes and identity fibers](publications/2027-01-01/monodromy/spectral-identity-fibers.pdf)：在文中紧开像等假设下，未归一化谱密度展开中衰减最快的非零项给出约化群维数；加权与无权的对应系数之比给出单位纤维上的均值。结合实际有限系数上同调计数，可在不要求拟分裂、不预先指定半单化整格的情况下还原幺幂根维数及一般元素的 Jordan 分拆。仅取主项可能丢失这些信息，文中给出混合权重反例。提取需要精确密度与有序极限，不是有限样本算法。局部关键先例见 [Rogawski 的单位轨道公式](https://www.numdam.org/item/CM_1980__42_3_417_0.pdf#page=3)。

- [商秩四的负平方判据 / Square-refined separation](publications/2027-01-01/geometry/SquareRefinedFourAxisSeparation.pdf)：对文中的奇素数中心循环扩张，普通同调检验还须匹配同一证书的负平方条件。对商秩四，这一加强判据可有限计算且为秩二分离的充要条件；更高商秩仅证必要性。每个奇素数都存在一个六轨道例子，离散模型可分离且通过普通同调检验，却无法在任意高有限模型上作秩二分离。

- [条件计数与 Jordan 块恢复 / Generic Jordan partitions](publications/2027-01-01/monodromy/generic-jordan-moments.pdf)：给定贝蒂数，在总上同调的同一半单化同余条件下，有限多个自乘次数的计数极限足以恢复幺幂根中一般元素在各次上同调的 Jordan 分拆。仍需依次取素位密度和两个深度极限。混合权重 Kummer 例子说明它能区分普通 Frobenius 多项式和幺幂根维数未能区分的结构；该例不是光滑固有簇的反例。正向矩公式和端点方法分别参见 [Coulembier 等](https://arxiv.org/abs/2301.00885v2) 和 [Zhou](https://arxiv.org/abs/1512.04142v1)。

- [谱密度与约化单值群维数 / Spectral tubes](publications/2027-01-01/monodromy/spectral-tubes.pdf)：在文中的光滑固有几何情形，若半单化代数单值群的中性分量拟分裂，设 D 为有限系数上同调计数的无条件化衰减指数，E 为谱靠近恒等元的衰减指数，r 为 Frobenius 特征多项式集合的代数闭包维数，则幺幂根维数为 D − 2E + r。无需另指定半单伴随格，仍需两种不同的观测，且不是有限层判定。一般内形式只给上下界。局部展开亦可由 [Kottwitz 的 Shalika 芽齐次性](https://doi.org/10.1007/s00222-015-0583-y) 与 Weyl 积分推出。

- [任意商秩下的交换子块判据 / Commutator blocks](publications/2027-01-01/geometry/CommutatorBlockSeparation.pdf)：保留自由作用的非平凡中心循环核，商群是若干同阶循环 p 群的直积。对任意素数 p，离散模型上的行列式一秩二分离恰好要求交换子交替型至多有一个非零初等块。对任意高有限模型，该条件必要，单轨道时也充分。素数 2、商秩四的例子表明，存在满足限制条件的四次上同调类，并不保证存在实际分离。

- [同余密度与有限系数上同调 / Cohomology and congruence densities](publications/2027-01-01/monodromy/congruence-cohomology.pdf)：固定系数素数 ℓ 和光滑固有簇的一个上同调次数。在半单化模 ℓⁿ 作用为恒等的好位中，考察有限系数上同调群大小的交错对数和达到阈值的比例。先逐层取素位密度，再令 n 增大，衰减指数给出代数单值群幺幂根的维数。无同余条件时得到的是整个群的维数。此处不声称一般半单性，也不是点计数或有限层检验。

- [三变量同余与四轨道检验 / Three-variable orbit criteria](publications/2027-01-01/geometry/ThreeVariableOrbitCriteria.pdf)：在下文有限同调判据的假设下，全体标签能在任意高有限模型上作行列式一的秩二分离，当且仅当每个至多含四个原始轨道的子族都能如此分离。每个奇素数都有同一底空间上任意三个能分离、四个合起来不能分离的例子。各子族可使用不同的向量丛。另给出至多三个变量的同余判定法。抽象陪集的 Helly 界见 [Domokos–Szabó 引理 2.2](https://arxiv.org/pdf/0911.0404v2#page=2)。

- [中心扩张下的有限同调判据 / Finite homology criterion](publications/2027-01-01/geometry/FiniteHomologySeparation.pdf)：对奇素数 p，非平凡中心循环核在有限非空标签集上自由作用，商为三个阶 p^m 的循环群的直积，沿文中指定坐标提升。任意高有限模型能否作行列式一的秩二分离，等价于一个第三同调映射单射。可用有限整数矩阵判定；若轨道大小的最大公因数为 p^b，也可只在 L = max(m,b) + 4b 检验第二陈类证书。该层不保证能实现所有维数的实际分离。

- [正则辅助表示与权重一障碍 / Regular irreducible adjoint hosts](publications/2027-01-01/monodromy/regular-adjoint-hosts.pdf)：对联合派生群为独立标准 SL₂ 因子的实际二维表示，判定指定张量表示能否在某个有限扩域上嵌入一个正则绝对不可约表示的自同态空间。检验的是指数奇偶、归一化后角色是否有限阶、各标号的权重和是否无重复。即使允许原张量范畴之外的辅助表示，障碍仍然成立。权重一的版本先固定连通基域。对文中等权模形式族的交叉扩张应用依赖 [BLGGT](https://arxiv.org/pdf/1010.2561) 及 [A’Campo 等的完整伴随消失定理](https://arxiv.org/pdf/2607.11769v1#page=31)，不是一般半单性结论。

- [多轨道秩二分离的完整斜率判据 / Relative pair-direction lifting](publications/2027-01-01/geometry/RelativePairDirectionDescent.pdf)：取指数为奇素数 p 的三阶矩阵 Heisenberg 群与阶 p 循环群的直积，要求 Heisenberg 中心在非空有限标签集上自由作用。对文中任意高有限模型的行列式一分离，只需比较投影为二维平面的稳定子：其斜率全部相同则最小秩为二，否则为三。只投影到根基直线的稳定子不再施加斜率限制。证明通过逐对调整绕数构造实际分离，不将 Euler 类消失当成充分条件。

- 局部权重的条件推论 / Conditional local purity test：在四次自乘稿所取的有限扩张上，改看平方中间上同调的权零扭转。在好位有酉尖点匹配的前提下，若其整体半单化在其余有限位的实际标准 Euler 因子之积也与对应自守侧匹配，就足以推出权重单值条件。原表示本身的单个标准因子一般看不出全部单值信息。此处仅核对条件推导，不验证上游互反假设。

- [四次自乘的极点与权重单值检验 / Weight-monodromy pole edge](publications/2027-01-01/monodromy/weight-monodromy-pole-edge.pdf)：固定系数素数，先经一次有限扩张消去有限 Weil 惯性。四次自乘的中间上同调经 Tate 扭转后，其完整有限位 Euler 积在 Re(s)>1 全纯，当且仅当文中的权重单值条件成立。若有极点，最右极点的实部恰是最大中心权偏差的两倍。此等价检验不依赖朗兰兹互反假设，也不证明猜想本身。参见 [Scholze 引理 9.5](https://www.numdam.org/item/10.1007/s10240-012-0042-x.pdf) 等先例。

- [单轨道恢复秩二分离 / Transitive rank-two descent](publications/2027-01-01/geometry/TransitiveRankTwoDescent.pdf)：对文中三生成元同阶循环群直积作商的有限扩张族，当核自由作用、标签只有一个轨道时，行列式平凡的秩二分离在离散扩张和任意高有限模型之间等价。与[两个轨道的反例](publications/2027-01-01/geometry/DiscreteFiniteRankTwoGap.pdf)对照，不能直接删除单轨道条件。

- [自乘积上的四项非负分解 / Complete finite pole defects](publications/2027-01-01/monodromy/complete-tate-pole-defects.pdf)：在文中好位互反假设下，完整有限位极点阶与基域上数值圈秩的差由四项组成，分别衡量整体非半单性、缺失的圈类、同调与数值等价的差异，以及坏处轨道余维。让四项全部消失需要额外上界，不能只用删去坏处的 Tate 表述。局部公式有 [Dat 等命题 6.10](https://arxiv.org/pdf/2406.09283#page=26) 等直接先例。

- [离散与有限模型的秩二分离差异 / Rank-two descent gap](publications/2027-01-01/geometry/DiscreteFiniteRankTwoGap.pdf)：对每个大于 2 的素数幂构造一个双轨道例子。离散扩张上有行列式平凡的秩二分离，但有限层两个稳定子上必须消失的第二陈类引出矛盾，在任意高有限模型上需要秩三。这不是连通覆盖的反例。相关上同调计算见 [Adem–Carlson](https://personal.math.ubc.ca/~adem/discrete-groups-large-exp.pdf) 和 [Leary](https://arxiv.org/abs/0711.5007)。

- [三生成元商的第二重分离障碍 / Second transporter obstruction](publications/2027-01-01/geometry/SecondTransporterObstruction.pdf)：使用与分量交换子例子相同的有限群，改取另一个正规核和覆盖族。此时第一重条件自动满足，但对每个素数幂 n≥2，所有最小维候选都遇到阶恰为 n 的三维上同调障碍。对于任意高有限模型，文中判据在秩至少 3 时为充要条件，在秩 2 时只证明必要性。

- [符号环面上的两处判据 / Reciprocal sign orbits](publications/2027-01-01/monodromy/sign-orbit-certificates.pdf)：在文中指定的权重二环面类中，如果任意四个不同符号特征的乘积都不为一，那么只要有限证书存在，两处就够。复乘椭圆曲线构成的六维有理例子恰需两处，7 与 13 即可。并非所有权重二系统都有这个上界。

- [分量交换子与任意秩分离 / Component commutators](publications/2027-01-01/geometry/ComponentCommutatorWidths.pdf)：对任意素数幂 n≥2 和每个充分高的维数，都可选取一个连通覆盖，使行列式平凡的连续最小分离秩为 n+1，代数及全纯最小秩为 n²。这里使用商群的正则标签，扩张群可随维数改变。文中区分了既有忠实表示维数公式和连续分离的障碍。

- [非中心核与交换子障碍 / Fusion and transporters](publications/2027-01-01/geometry/TransporterInflationCriteria.pdf)：对文中指定的有限群扩张族，给出二维、行列式平凡的连续分离判据。四元数群例子说明，核上的表示即使能分离标签且与共轭相容，交换子仍可阻止其在高维实现。图子群的商及严格等变丛的构造归于 [Lashof（1984）](https://doi.org/10.1215/ijm/1256046151)。

- [权重二上同调中的联合检验 / Weight-two certificates](publications/2027-01-01/monodromy/fixed-weight-certificate-places.pdf)：把权重固定为 2，极化行列式检验仍可恰需 k+1 个好位。每个例子由一个阿贝尔簇上的共同代数对应选出，线性增长的是所选子系的维数。允许基域、系数域和阿贝尔簇随 k 改变。下界适用于文中全部共同好位，在每种必需分裂类型中任选一个对有理数域不分歧的剩余次数一好位，就能达到上界。使用 [Casselman 的经典实现定理](https://annals.math.princeton.edu/1971/94-3/p07)。

- [有限层与离散扩张的截面判据 / Discrete section criteria](publications/2027-01-01/geometry/DiscreteInflationCriteria.pdf)：对文中指定的有限 p 群扩张和满足低阶同伦条件的目标，每个固定截断的离散截面同伦类都来自某个有限商，但未必唯一。允许有限商随骨架维数改变。另给出循环中心核情形的覆盖分离判据。V2 统一了定理 1(b) 与证明的分项编号，数学结论不变。

- [极化行列式检验所需的素数个数无界 / Unbounded certificate sizes](publications/2027-01-01/monodromy/unbounded-certificate-places.pdf)：对每个 k≥2 构造一个恰需 k+1 个好素数的有理系数纯兼容系。缺少任一指定分裂类型，检查其他类型再多次也不够。每种必需类型的自然密度均为 2⁻⁽ᵏ⁺¹⁾。维数随 k 线性增长，权重不固定。下界只针对这套检验，不是最小素数的下界，也不限制其他证明方法。

- [固定素数下的忠实覆盖分离 / Faithful finite monodromy](publications/2027-01-01/geometry/FaithfulMixedExponentSeparators.pdf)：固定任一素数 p，在任意高维的指定射影模型上，两个生成元的 p 群忠实地作用于全部标签。连续分离只需至多 4 维复向量丛，代数分离所需的秩却可任意大。这里群随模型改变，而且不能把可变向量丛换成固定维数的平凡丛。

- [非连通分量与有限证书 / Componentwise certificates](publications/2027-01-01/monodromy/component-isotropic-certificates.pdf)：判别相同候选是否能在每个分量上保留。构造的六维几何例子中，每个单独好位都留有候选，但 19 只留下维数 1，7 只留下维数 2，两处联合即可排除。这里需要多处的是这套判据，不是所有半单性证明。

- [有限群扩张与统一配置提升 / Finite Frattini inflation](publications/2027-01-01/geometry/FrattiniInflationSeparators.pdf)：对固定有限群和维数上限，可以预选同一个有限扩张来处理所有单连通目标。在任意高维的八层连通覆盖例子中，有效置换群不变但分裂群随维数变化，连续最小复秩为 2，代数最小秩为 3。另一个族只固定奇素数和生成元数而让有效群变化，代数秩可任意大。

- [分离秩比较的非统一维数门槛 / Large-prime model thresholds](publications/2027-01-01/geometry/LargePrimeModelThresholds.pdf)：在一族连通覆盖上，底空间复维数为 2d−1，连续最小复秩固定为 2，代数与全纯最小秩均为 d，要求行列式平凡则为 d+1。这里群随 d 改变。仅让维数趋于无穷，不能代替[配套有界性定理](publications/2027-01-01/geometry/UniformOrbitTypeWidths.pdf)中每个群各自的充分高维条件。

- [半单性有限证书何时存在 / Isotropic weights](publications/2027-01-01/monodromy/isotropic-weight-certificates.pdf)：在文中连通参考单值群、共同好位及晶体比较等假设下，加入单位条件的行列式检验出现二分：密度一的好位各自就够，或有同一组候选通过所有检验，任何有限组合都无效。后一种结果不说明表示不是半单的。区别于 [Böckle–Hui 的弱整除理论](https://link.springer.com/article/10.1007/s00208-025-03252-0)，这里还限制极化配对允许同时选取的权及其重数。跨系数推论单列假设。修订稿附录 B 补入可约极化表示的分类和三次上同调中的几何例子。

- [有界分离秩与轨道类型 / Uniform widths and orbit types](publications/2027-01-01/geometry/UniformOrbitTypeWidths.pdf)：对每个群分别取充分高维的模型。在连续最小秩有统一上界的前提下，代数最小秩有统一上界，当且仅当不同的轨道同构类型数有统一上界。连通覆盖总满足这个类型数条件。非连通时，即使群为循环群，也可使连续最小秩固定为 2、代数最小秩任意大。限制行列式平凡时相应例子的连续最小秩为 3。

- [逐素数配置与整体分离 / Coherent primary sections](publications/2027-01-01/geometry/CoherentPrimarySections.pdf)：任意有限群的充分高维 Godeaux–Serre 模型上，连续分离可归结为逐素数的实际配置截面与相应低阶匹配。条件涉及截面本身，不等于只比较表示，也没有给出有限判定算法。对 GL₃(𝔽₂) 自然七点覆盖，连续只需至多 5 维，代数恰需 6 维；要求行列式平凡也成立。

- [极化几何表示半单性的有限判据 / Polarized determinants](publications/2027-01-01/monodromy/polarized-determinants.pdf)：若非半单性迫使出现的各向同性子空间，在所选好位找不到任何共同可行的带标记 Hodge–Tate 型，则实际表示半单。若同时满足文中的晶体比较和多项式相容条件，同一份证书可用于所有系数素数。文中给出逐位检验不够、联合检验奏效的几何例子。例子本身的半单性早已知道，也不保证一般情况下总能找到证书。该判据不以一般互反律为前提。

- [融合相容性与连续分离 / Fusion and separation](publications/2027-01-01/geometry/FusionCompatibleSeparators.pdf)：在充分高维的 Godeaux–Serre 模型上，各 Sylow 子群用于分离标签的表示必须在共轭和限制下相容。若每个 Sylow 子群与其不同共轭的交都平凡，该条件也充分。给出一族正则覆盖，各 Sylow 单独只需一维，而整体连续最小秩无界。同类仿射群在 [Mundet i Riera–Turull 第 5 页](https://arxiv.org/pdf/1310.6518#page=5) 已用于说明逐个素数的群论条件不足。文中区分了[既有的向量丛分类](https://doi.org/10.4153/CMB-1988-066-1)与完整标签分离，一般有限群的充分性仍待解决。

- [代数与连续分离秩的无界差距 / Algebraic vs. continuous separation](publications/2027-01-01/geometry/AlgebraicContinuousSeparators.pdf)：对同一个连通覆盖，分别自由选择代数向量丛和连续复向量丛，最小秩之比可以任意大。在充分高维的 Godeaux–Serre 模型上，取不同奇素数对应的三阶上三角幺幂群的直积及其正则覆盖，代数与全纯最小秩是这些素数之和，连续最小秩是其中的最大值。要求行列式平凡也成立。代数一侧的显式维数界不替代连续一侧的充分高维条件。

- [初等阿贝尔群的有效判据 / Effective character criterion](publications/2027-01-01/geometry/ProjectiveRepresentationWidths.pdf)：对 (ℤ/p)ˢ 的正则覆盖，在复维数 D > 2ps 的 Godeaux–Serre 模型上，最小复秩是 s，要求行列式平凡则是 s+1。一般有限标签集的秩 r 判据适用范围是 D > 2pr。这一特例给出了下篇一般 p 群论证未给出的显式充分维数界。

- [有限 p 群覆盖的最小分离秩 / Finite p-group covers](publications/2027-01-01/geometry/FiniteGroupSeparators.pdf)：在充分高维的 Godeaux–Serre 模型上，自由选择连续复向量丛仍不能优于群表示给出的代数构造。对固定的有限 p 群，一个维数门槛适用于所有有限标签集。非交换 Heisenberg 群的连通正则覆盖需要 pᵃ 维，而分别拉回到任意初等阿贝尔子群时至多需要 a+1 维（奇素数 p，不限行列式）。没有给出一般门槛的数值，亦不推广到所有底空间。

- [分次 Lie 模的双支撑与陪集归约 / Graded Lie modules](publications/2027-01-01/monodromy/two-support-modules.pdf)：全局作用有统一幂零界，当且仅当支撑内指定的完整子群陪集块上的对应限制作用都有统一界。只给定单位次作用界时，普遍成立的充要条件是模支撑不含任一允许非单位次数的完整循环轨道。修订稿第 6 节明确注明：单一中心特征情形的半单性论证有直接先例 [Nekovář 定理 2.4、2.6](https://webusers.imj-prg.fr/~jan.nekovar/pu/semi.pdf#page=10)，不计作新的半单性原理。文中与 [Moens 同支撑结果](https://arxiv.org/pdf/1605.05090#page=16) 区分，算术推论需要实际 Frobenius 的信息，不能仅从半单化数据推出。

- [变动向量丛与行列式约束 / Varying vector targets](publications/2027-01-01/geometry/VaryingVectorTargets.pdf)：给定目标丛的变形时，一般纤维可分离与特殊纤维可分离是不同条件，文中给出两个方向的反例。若可自由选择行列式平凡的秩二目标丛，则连通固有复基底上的连通非平凡有限 étale 覆盖可分离，当且仅当它是 Galois 覆盖且覆盖变换群可嵌入 SL₂(C)。

- [向量丛中的全局分离与 Stein 下降 / Global Laurent separation](publications/2027-01-01/geometry/GlobalLaurentBundles.pdf)：对复数域上分离有限型概形的有限 étale 覆盖，若基底固有且目标向量丛固定，允许移动源并不会增加分离能力。稿件还给出了不要求平坦性的 Stein 下降论证，以及在非约化基底上使用同一线丛的逐层判据。经典固有下降与静态扭曲单生成的先例见文中引文。

- [从逐素数到全同源类的高度有限性 / Primary to global](publications/2027-01-01/monodromy/global-isogeny-northcott.pdf)：对数域上的阿贝尔簇 A，整个几何同源类具有 Northcott 性质，当且仅当每个素数 p 的 p 幂次同源类分别具有该性质。若整体失败，必有一个固定的 p，在高度不超过 A 自身时已经有无穷多个几何同构类。论证依赖[固定素数配套稿](publications/2027-01-01/monodromy/fixed-prime-heights.pdf)和 [Kisin–Mocz 的局部高度理论](https://people.math.harvard.edu/~kisin/dvifiles/northcott.pdf)。这是等价关系，并不证明所有 A 都满足有限性。第 6 节从一个素数传递的推论另有假设。

- [有限群作用与拟阵跳变除子 / Divisorial constraints](publications/2027-01-01/geometry/DivisorialMatroidConstraints.pdf)：对正规仿射簇上随有限群作用变化的标号点，考察哪些线性依赖关系会在除子上改变。对复环面的逐坐标 p 次幂覆盖（p 为素数），分离坐标数加一，再加上覆盖变换在这些除子上的置换群秩，至少是环面维数。这不是对坐标数单独的普遍下界。

- [固定素数的高度有限性与平方判据 / Fixed-prime heights](publications/2027-01-01/monodromy/fixed-prime-heights.pdf)：固定一个素数 p。对平方 A²，在其 p 幂次同源类中，稳定 Faltings 高度不超过 A² 自身高度的几何同构类只有有限多个，当且仅当 A 的所有正整数次幂都具有相应的有界高度有限性。证明使用 [Bellaïche 的平均权重公式](https://people.brandeis.edu/~jbellaic/BKHawaii5.pdf#page=9) 和 [Kisin–Mocz 第二节](https://people.math.harvard.edu/~kisin/dvifiles/northcott.pdf) 的斜率与紧致性论证。修订稿第 5 节结合 [Hui–Larsen 定理 1.3(a)](https://arxiv.org/pdf/1707.07366v2#page=5)，证明对固定的 A 和每个充分大的 p，检验原簇 A 自身就够了。该等价性并不证明所有簇都满足判据，也不把不同素数的同源类合并起来。

- [单个辅助素位与 Hodge 余特征生成 / Hodge cocharacters](publications/2027-01-01/monodromy/hodge-generation.pdf)：对 End(V) 的真实不可约分量，假设自守匹配、带标号的零权传递及一个满足满秩与分裂条件的辅助素位上的精确晶体比较，可推出所有带标号 Hodge 余特征及其共轭生成单值群的单位连通分支。不能只凭几乎处处匹配，也不由此推出 Mumford–Tate 猜想。对照 [Pink §3.17–18](https://people.math.ethz.ch/~pink/ftp/AMT-v3.pdf#page=24) 和 [Kisin–Mocz 推论 2.4.7](https://people.math.harvard.edu/~kisin/dvifiles/northcott.pdf#page=13)。

- [形式 Laurent 生成与移动分离 / Moving separation](publications/2027-01-01/geometry/FormalLaurentMovingWidths.pdf)：固定光滑仿射复基底，有限 étale 覆盖的移动分离宽度等于系数环完成再反演参数后的代数生成数，可用有限阶截断实现。修订稿通过改变族的源，在所有宽度下用相同数目的坐标实现整个去零参数线上的闭嵌入；新源不保证光滑。非平凡覆盖的宽度为一，当且仅当它可分解为逐层单生成的有限 étale 塔。仿射修改参见 [Kaliman–Zaidenberg](https://arxiv.org/pdf/math/9801076v2#page=5)，三角变形构造已有 [Catanese–Lee](https://arxiv.org/pdf/1708.07745#page=5) 等先例。

- [稳定伴随子空间与相对四阶矩 / Relative fourth moments](publications/2027-01-01/monodromy/stable-adjoint.pdf)：在特征零、同一表示空间内，给出比较连通约化群的两类充分条件。特别地，若已知群包含关系，第四矩相等就能确定导出群；去掉包含假设则不成立。经典 [Larsen 判据及相关结果](https://arxiv.org/abs/math/0502080) 已覆盖一批自然表示。文中的 Mumford–Tate 应用只归约到比较两个维数，并未证明它们相等。

- [奇素数次覆盖的真子集检验 / Prime-degree covers](publications/2027-01-01/geometry/PrimeCoverProperSubcoverGaps.pdf)：对任意固定奇素数，可构造这一次数的循环覆盖族。每一种真子集的关联覆盖单独只用一个代数坐标即可分离，但完整覆盖的连续分离和代数移动变形所需坐标数差距仍无界。

- [有限层收缩与导出群根数据 / Intrinsic contractions](publications/2027-01-01/monodromy/intrinsic-contractions.pdf)：在特征零、连通约化群的忠实表示中，保留指定置换、乘法和直接收缩后，四对向量与对偶位置足以恢复根系，五对足以恢复导出群的整数根数据。层内运算可重复。高阶 Casimir 计算采用 [Isaev §4.1.1](https://arxiv.org/pdf/2601.01612#page=30) 等先例，不声称这些层数最优。

- [秩二良素位对应 / Rank-two attachments](publications/2027-01-01/monodromy/quadratic-base-attachments.pdf)：对全实数域的二次扩域，包括混合签名情形，从已有定理推导指定良素位的匹配，固定有限例外集。修订稿以二元多重集简化零迹情形，补充 [Henniart 定理 4、5](https://numdam.org/item/10.24033/bsmf.2622.pdf#page=7) 的局部相容性出处。平行权二、平凡中心特征的情形（无普通性要求）已有 [Boxer–Calegari–Gee–Pilloni 定理 2.7.3](https://www.ma.imperial.ac.uk/~gboxer/abeliansurfacesmodular.pdf#page=35) 等更强先例。此稿不证明一般互反律，也不推出新的 de Rham 结论。

- [移动变形中的无界坐标差距 / Moving finite covers](publications/2027-01-01/geometry/MovingConfigurationObstructions.pdf)：对给定覆盖和固定目标，连续分离与代数变形所需附加坐标数的差距可以任意大，即便代数族的源和投影都允许变化。使用 [First–Florence–Rosengarten 推论 5.13](https://arxiv.org/pdf/2401.04458v2#page=16) 的既有扭线丛例子。

- [有限 Schur 检验与全部普通张量矩 / Finite Schur tests](publications/2027-01-01/monodromy/schur-obstructions.pdf)：给定任意一张有限的 Schur 维数清单，即使再匹配全部普通混合张量矩，也会有不同根系的几何例子无法区分。清单先固定，例子随之改变；不假设完整维数数据相同。

- [跨张量层的偏迹 / A missing tensor arrow](publications/2027-01-01/monodromy/tensor-arrows.pdf)：用阿贝尔簇的一阶上同调给出两组例子。即使逐层保留所有指定代数结构，补上第二层到第一层的一条完整偏迹仍能看出差异。不是对所有张量系统的最小次数断言。

- [统一的有限维检验 / Uniform finite witnesses](publications/2027-01-01/geometry/UniformFiniteWitnesses.pdf)：固定有限群与目标维数上界后，一个光滑、单连通的仿射源可同时检验任意有限标签集。检验的是连续相容构型，不是代数变形的充分条件。采用经典[表示球面障碍](https://ir.library.osaka-u.ac.jp/repo/ouka/all/67005/ojm54_04_647.pdf)，不动点比较应用 [Miller 定理](https://math.mit.edu/~hrm/papers/miller-sullivan-conjecture.pdf)。

- [因子标记与联合单值群 / Factor marks](publications/2027-01-01/monodromy/factor-gluing.pdf)：已识别各个因子并满足标记条件时，不必另给混合张量伴随系统。联合群连通时可用同一正上密度集合上的比较；中性分量的推广保留密度一前提。这是有限伴随数据论文的技术补充。

- [有限覆盖的选择性相容构型 / Selective configurations](publications/2027-01-01/geometry/SelectiveCoherentMonodromy.pdf)：同一连通覆盖上，对任意奇素数 p 和 d ≥ 2，两种选择都包含大小不超过 p−1 的全部非空子集，最大子集大小也同为 (p−1)^d，相容性结论仍可不同。图的团相容描述采用 [Koberda–Suciu，推论 6.3](https://arxiv.org/abs/2612.21043)。与下中心级数商的严格区分只在有限 CW 复形上主张。

- [非正则系统的正则标记组 / Regular Hodge markers](publications/2027-01-01/monodromy/regular-marker-packets.pdf)：在给定的 s 因子椭圆曲线例族中，s ≥ 3 时，单个 Hodge–Tate 正则的不可约标记无法分离全部所需对称性；保留顺序的 s−1 个三维标记可以做到。

- [一阶上同调的带标记下降障碍 / Marked arithmetic descent](publications/2027-01-01/monodromy/marked-arithmetic-descent.pdf)：从阿贝尔簇构造四种可能。给定一个全局标记，仍剩两种非同构的非分裂扩张；原基域上的一次指定 Frobenius 迹比较即可区分。此例并不保留原基域的所有迹。
- [部分投影 / Partial projections](publications/2027-01-01/monodromy/partial-corners.pdf)：补充代数对应判据。给出多条椭圆曲线的例子，并明确区分各分量内的映射与分量之间的映射。

- [代数对应与伴随系 / Correspondence criterion](publications/2027-01-01/monodromy/correspondence-gate.pdf)：为有限伴随数据补入一个几何充分条件。迹配对的秩检验只在明确满足互反输入的系数处推出半单性和完整自同态空间，不是一般 Tate 猜想的证明。

- [补录三份早期配套稿 / Earlier manuscripts](publications/2027-01-01/README.md)：Hecke 融合张量、由精确迹恢复局部参数、二阶上同调的仿射约束。三份 PDF 已从源码重编并逐字节核对。索引列出配套依赖和前后版本关系。

- [辫群下中心级数商 / Lower central quotients](publications/2027-01-01/geometry/FiniteSubgroupsLowerCentral.pdf)：在第 k 层，指定置换子群 G 能提升当且仅当其阶与 k! 互素。所有提升在纯辫群作用下共轭。正文区分了低阶先例及充分高层无扭的已知结果。

- [辫群删除商与相容构型 / Braid deletion quotients](publications/2027-01-01/geometry/DeletionQuotientsAndCoherentObstructions.pdf)：保留至多 k 股的删除信息，给出有限置换群可提升的判据和共轭分类。已在正文补明 Zaremsky 的 k-loose 命名及二阶先例。

- [等张量矩 / Equal tensor moments](publications/2027-01-01/monodromy/equal-tensor-moments.pdf)：构造不同根系的例族，所有混合张量次数下的不变量维数相等，但对称与交替分量可以不同。

- [Weil 限制的分裂域 / Permuted elliptic factors](publications/2027-01-01/monodromy/weil-cycle-fields.pdf)：在构造的椭圆曲线族中按分量确定分裂域的群作用，特别处理高阶循环与分圆作用。二次交换情形已有先例。

- [有限伴随数据与单标记 / Finite companions](publications/2027-01-01/monodromy/finite-companions.pdf)：17 页加强版，从指定实际对应表示的迹匹配恢复共同根数据。密度结论要求这些比较本身覆盖密度一的系数素数集。保留下方原版供对照，不重复计为独立成果。

- [仿射几何](publications/2027-01-01/README.md)：从单生成塔判据到局部与整体的差距，再到依赖具体映射的构型空间障碍。首批五篇正文和一份补充证明。
- [表示与单值群](publications/2027-01-01/README.md)：共同模型、局部恢复、单个迹标记和所需张量次数。初版四篇正文，含有条件的算术应用。
- [四次环复验证书](publications/2026-12-31/quartic-parity-certificates/README.md)：补齐两篇张量稿的五个 Python 文件和三项入口的复验记录。前一批稿件见 [2026-12-31](publications/2026-12-31/README.md)。

### 复核中 · In review

- 反射与分支：进一步考察共同截断展开以外的分支如何按不同层级分组。

- 数域上的表示比较：正检验带标记的 Hodge 条件能否从各构件的系数下降推进到群的局部内型，并区分局部判据和整体拼接所需的额外条件。

- 无中间域的情形：已在内部笔记中核查部分原始置换作用的归约。用 Spiga 的结果排除散在群候选时要求两边作用均原始。一般情形尚未解决。

- 符号轨道的交叠：内部研究笔记通过两路 AI 数学复核。对两个满足条件的轨道，是否存在非空符号选择使总权为零，可以归约为共同支撑上的有限傅里叶检验。已核实支撑交叠本身不够。该判据不处理任意多个轨道，也不单独成篇。

- 重根与半单性判据：重根可能让行列式检验始终保留某些候选。正在核对实际外幂配对和代数对应是否能排除这些候选。用外幂构造回缩见 [Moonen 备注（iv），归功于 Scholze](https://arxiv.org/pdf/1709.04489v2#page=3)，不作为新方法。

- 非连通单值群：逐分量的实际 Frobenius 半单密度公式与两组算术对照例已通过内部数学复核。总密度相同、原表示特征多项式相同，不保证每个标记分量上的密度相同。例子不满足处处 Hodge–Tate 条件，不是纯几何情形的反例。 在连通部分只有一个完整中心特征的前提下，另有一个只观测部分分量的充分判据，已通过内部数学复核。其反向构造仅在抽象代数群层面成立。

- 半单化与扩张：对照 [Ito–Zou 命题 2.2](https://www.math.uni-bielefeld.de/~hzou/papers/semisimplicity/) 和[固定版本的重数定义](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/Challenge.lean#L21822-L21825)，区分合成因子的重数和原表示的不变向量维数。不能仅凭前者断定原扩张分裂。结合同权纯性和 [Newton–Thorne 定义 1.1 附近的局部判据](https://arxiv.org/pdf/1912.11265#page=5)，可以检查局部 Selmer 条件；全局消失性仍需独立论证。

- 互反命题的假设核对：按经典对象解释时，[固定版本的双向匹配条款](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/Challenge.lean#L23721-L23727)和[逐位相容性与独立性](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/Challenge.lean#L31992-L32026)，连同局部对应数据的存在性，可提供单处判据所需的标号与局部比较。只在几乎处处匹配不够。本项只分析条件，未核验该仓库的证明或形式定义与经典理论的完整对应。

- 带标号的权重宽度：对照 [Pink 第四节](https://people.math.ethz.ch/~pink/ftp/AMT-v3.pdf#page=25)，利用各标号的权重检查能否排除遗漏一整组局部共轭因子。该充分判据已通过两路数学复核；检验未通过不等于确有因子遗漏。

- 重合点与分离坐标：在逐层单生成的仿射有限 étale 覆盖塔上，若给定坐标组在任一纤维中的同值类至多有 k 个点，则可再用至多 k−1 个坐标分离。该论证已通过独立数学复核；能否事先给出统一的 k 仍未解决。

- 局部迹值检验：若良素位满足额外的分离条件，已知总谱的子多重集可由其迹辨认。结合真实晶体子商及零权传递的条件推导已通过两路数学复核。这里每次比较只用一个迹值，但仍可能需要多个比较嵌入；不适用于任意指定的素位。

- 有限参数替换：对系数独立的通用首一多项式，已检查沿有限局部自由覆盖选取参数以避开零点的次数限制。这排除了一种统一有界次数的替换方法，但不限制任意分离坐标组的最小长度。

- 有限乘积的高度问题：至少两个因子时，将整个乘积的 Northcott 性质归约到所有两两乘积的证明已通过两路数学初审。加入复乘因子的情形也已核查。该推导依赖前述高度判据，区别于 [Commelin 的 Mumford–Tate 乘积定理](https://arxiv.org/abs/1804.06840)。不主张任意两个单独满足有限性的因子都可直接合并。

- 单生成塔的静态宽度：逐层都能用一个连续复坐标分离的有限覆盖，可按每层的片间距连续缩放后合成一个分离坐标。因而单靠连续分离的下界无法回答静态代数生成数能否无界。在逐坐标平方的复环面上，已复核一类指定支撑的泛型前置坐标：即使最后一个 Laurent 多项式没有次数限制，也无法补充分离。这不能推出任意坐标组的最小生成数无界。

- 首一多项式开集上的限制：利用射影直线的标准开覆盖，可把固定目标的同伦类相等性传回基底。已复核该辅助论证；欧拉类消失不自动给出实际处处非零截面。

- 环面覆盖的附加条件：从[现有手稿第五节](publications/2027-01-01/geometry/FormalLaurentMovingWidths.tex)的三角方程消去基底坐标，可见该例的源对参数线光滑，投影对整个目标有限自由。这些条件仍不足以让移动宽度等于静态生成数。若整个投影在含零的参数开集上有限 étale，经典基本群论证则恢复静态生成数。一般覆盖的最小宽度能否用有限平坦投影实现，仍在核查。
- 二重覆盖：在整个目标上要求投影有限平坦时，所需坐标数等于迹零线丛的静态生成数。用 [Beauville–Laszlo 粘合](https://stacks.math.columbia.edu/tag/0BNI) 和 Bass–Quillen 排除了形式 Laurent 生成数至多二时的下降，已通过独立初审。[Schäppi 命题 2.5](https://arxiv.org/pdf/2204.06303#page=8) 说明不能任意延拓高秩补丛，但并不提供生成数下降的反例。与首一多项式局部化后幺模元存在性问题的归约已通过初审。结合 [Bhatwadekar–Keshari 定理 5.3](https://www.math.iitb.ac.in/~keshari/Nori.pdf#page=20) 和 [Asok–Bachmann–Hopkins 定理 7.1.1](https://arxiv.org/pdf/2306.04631v3#page=68) 等已知结果，二重覆盖在光滑复仿射基底维数不超过四时没有这一差距。更高维剩余范围未在此解决。

- 正则标记的推广：联合几何例子已通过首轮数学复核。单个辛群因子的大像结论已有 [Weiss 等相关工作](https://arxiv.org/abs/1802.08537)，不另计为发现。当前保留不同几何来源的标记如何联合区分各因子这一问题。
- 跨系数比较：附加条件下排除稀疏例外的论证已通过初审。所构造的歧义只出现在逐个素位选择数据时，不是两个真实全局表示的反例。潜在阿贝尔情形已有 [Johansson 的结果](https://arxiv.org/abs/1307.6478)。
- 迹匹配密度：对照 Rajan 的强重数一定理，分别检查原基域和扩域后同构的条件。
- 局部表示：已检查两类几何实现。指定地点的逐元素共轭不等于整体共轭，也不构成同一相容系在不同素数处失配的证明。
- 极点与不变量：对照 Li–Zhang 和 Artin 的先例后，仅保留为辅助论证。检测到不变向量不代表已构造相应的代数循环。

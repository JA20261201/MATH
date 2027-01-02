# 研究手稿与证明 · 2027-01-02

[研究进度](../../RESEARCH-PROGRESS.md) · [上一批手稿](../2027-01-01/README.md) · [SHA256SUMS](SHA256SUMS)

## 局部环与几何 · Local algebra and geometry

| 稿件 · Manuscript | 页数 | 验证 · Checks |
| --- | ---: | --- |
| [稳定吹起树上反身包含的余长度](geometry/ReflexiveColengthTrees/ReflexiveColengthTrees.pdf) · Normalized colengths on stable blowup trees · [TeX](geometry/ReflexiveColengthTrees/ReflexiveColengthTrees.tex) | 6 | [范围与命令](geometry/ReflexiveColengthTrees/README.md) · [Lean](geometry/ReflexiveColengthTrees/manifest.json) · [有限枚举](geometry/ReflexiveColengthTrees/check_lattices.py) |
| [节点曲线上的最小秩](geometry/RankCostAtANode/RankCostAtANode.pdf) · The rank cost of branch lengths at a node · [TeX](geometry/RankCostAtANode/RankCostAtANode.tex) | 5 | [范围与命令](geometry/RankCostAtANode/README.md) · [Lean](geometry/RankCostAtANode/manifest.json) · [有限枚举](geometry/RankCostAtANode/replay.py) |
| [共用商线丛的相容模式](geometry/CommonQuotientNerves/CommonQuotientNerves.pdf) · Common quotient lines at a node · [TeX](geometry/CommonQuotientNerves/CommonQuotientNerves.tex) | 5 | [范围与命令](geometry/CommonQuotientNerves/README.md) · [Lean](geometry/CommonQuotientNerves/manifest.json) · [有限枚举](geometry/CommonQuotientNerves/check_cones.py) |
| [仿射曲线的行列式判据与五阶障碍](geometry/DeterminantWindows/DeterminantWindows.pdf) · Prescribed block ranks · [TeX](geometry/DeterminantWindows/DeterminantWindows.tex) | 6 | [范围与命令](geometry/DeterminantWindows/README.md) · [Lean](geometry/DeterminantWindows/manifest.json) · [有限复算](geometry/DeterminantWindows/check_widths.py) |
| [保留除子关系的捏合](geometry/PinchingWithPrescribedSupports/PinchingWithPrescribedSupports.pdf) · Pinching with prescribed supports · [TeX](geometry/PinchingWithPrescribedSupports/PinchingWithPrescribedSupports.tex) | 5 | [范围与命令](geometry/PinchingWithPrescribedSupports/README.md) · [Lean](geometry/PinchingWithPrescribedSupports/manifest.json) · [有限复算](geometry/PinchingWithPrescribedSupports/orbits.py) |
| [有理节点曲线与单位秩](geometry/RationalNodesAndUnitRank/RationalNodesAndUnitRank.pdf) · Rational nodes and unit rank · [TeX](geometry/RationalNodesAndUnitRank/RationalNodesAndUnitRank.tex) | 5 | [范围与命令](geometry/RationalNodesAndUnitRank/README.md) · [Lean](geometry/RationalNodesAndUnitRank/manifest.json) · [精确复算](geometry/RationalNodesAndUnitRank/check_nodes.py) |
| [相容模式的表示代价](geometry/CostOfCompatibility/CostOfCompatibility.pdf) · The cost of compatibility · [TeX](geometry/CostOfCompatibility/CostOfCompatibility.tex) | 5 | [范围与命令](geometry/CostOfCompatibility/README.md) · [Lean](geometry/CostOfCompatibility/manifest.json) · [符号判据复算](geometry/CostOfCompatibility/check_signs.py) |
| [连通和分解与消去律失效](geometry/ConnectedFactors/ConnectedFactors.pdf) · Connected factors of local Gorenstein algebras · [TeX](geometry/ConnectedFactors/ConnectedFactors.tex) | 10 | [范围与命令](geometry/ConnectedFactors/README.md) · [Lean](geometry/ConnectedFactors/manifest.json) · [有限实例](geometry/ConnectedFactors/check.py) · [奇素数族](geometry/ConnectedFactors/check_high.py) |
| [连通和中整数 p 的作用与高次因子最优界](geometry/PrimeShears/PrimeShears.pdf) · The integer prime in connected sums · [TeX](geometry/PrimeShears/PrimeShears.tex) | 10 | [范围与命令](geometry/PrimeShears/README.md) · [Lean](geometry/PrimeShears/manifest.json) · [图分解](geometry/PrimeShears/check.py) · [多变量进位](geometry/PrimeShears/digits.py) |

## 有序乘法张量 · Ordered multiplication tensors

**[集中分配样本与增长参数下的精确公式 / Concentrated samples and a growing tangent bound](tensors/ConcentratedSamples/ConcentratedSamples.pdf)** · 7 页 · [TeX](tensors/ConcentratedSamples/ConcentratedSamples.tex) · [范围与命令](tensors/ConcentratedSamples/README.md) · [Lean](tensors/ConcentratedSamples/manifest.json) · [有限复算](tensors/ConcentratedSamples/check_concentration.py)

在指定拉格朗日模型中，若 b=o(n^(2/3))，则对所有充分大的 n，最少样本数的精确公式对所有 a≥1 同时成立，前提是域中有足够的互异节点。

**[自适应补点与最优求值长度 / Adaptive padding and sharp evaluation lengths](tensors/AdaptivePadding/AdaptivePadding.pdf)** · 6 页 · [TeX](tensors/AdaptivePadding/AdaptivePadding.tex) · [范围与命令](tensors/AdaptivePadding/README.md) · [Lean](tensors/AdaptivePadding/manifest.json) · [有限复算](tensors/AdaptivePadding/check_adaptive.py)

指定求值模型中，从不能张成全空间的最大样本池构造残余张量，按剩余次数预算自适应选点。证明一段非零余数范围内的轮换构造最优。

**[用集合交集排除局部取等 / Obstructing local equality by nonuniform Fisher](tensors/ObstructingEquality/ObstructingEquality.pdf)** · 4 页 · [TeX](tensors/ObstructingEquality/ObstructingEquality.tex) · [范围与命令](tensors/ObstructingEquality/README.md) · [Lean](tensors/ObstructingEquality/manifest.json) · [有限复算](tensors/ObstructingEquality/check_obstructions.py)

指定拉格朗日求值模型中，n=bq+1 且 b,q≥2 时旋转构造达到最优。结合前稿，解决 b≤3 的全部标签数。

**[互不重叠的样本约束与精确渐近式 / Disjoint sample constraints and sharp asymptotics](tensors/DisjointSamples/DisjointSamples.pdf)** · 6 页 · [TeX](tensors/DisjointSamples/DisjointSamples.tex) · [范围与命令](tensors/DisjointSamples/README.md) · [Lean](tensors/DisjointSamples/manifest.json) · [模检验](tensors/DisjointSamples/check_modules.py) · [轮换](tensors/DisjointSamples/check_rotations.py) · [框架](tensors/DisjointSamples/check_frames.py)

指定求值模型最少样本数与标量门槛之比趋于 2。固定 a、b 后给出所有充分大 n 的精确值；b 整除 n 时分类最优最高次张量。

**[插值如何突破逐标签分配 / Interpolation beyond scalar support packing](tensors/EvaluationRigidity/EvaluationRigidity.pdf)** · 6 页 · [TeX](tensors/EvaluationRigidity/EvaluationRigidity.tex) · [范围与命令](tensors/EvaluationRigidity/README.md) · [Lean](tensors/EvaluationRigidity/manifest.json) · [构造检验](tensors/EvaluationRigidity/check_interpolation.py) · [刚性复算](tensors/EvaluationRigidity/check_rigidity.py)

指定拉格朗日标量行时，单字母情形得到精确最少样本数及取等分类。一般参数给出多项式张量判据和样本数界。

**[不可替代的标量积与容量判据 / Indispensable scalar products in ordered multiplication](tensors/IndispensableProducts/OneGate.pdf)** · 5 页 · [TeX](tensors/IndispensableProducts/OneGate.tex) · [范围与命令](tensors/IndispensableProducts/README.md) · [Lean](tensors/IndispensableProducts/manifest.json) · [支撑检验](tensors/IndispensableProducts/check_supports.py) · [标记反例](tensors/IndispensableProducts/check_markers.py)

在命中数、坐标张成和不可替代支撑假设下，截断自由词上的实现等价于容量条件。任意域上构造缺少张成条件时的反例。

**[混合标量的分离判据与反例 / Separating mixed scalar rows in ordered multiplication](tensors/ScalarJetSeparation/ScalarJetSeparation.pdf)** · 6 页 · [TeX](tensors/ScalarJetSeparation/ScalarJetSeparation.tex) · [范围与命令](tensors/ScalarJetSeparation/README.md) · [Lean](tensors/ScalarJetSeparation/manifest.json) · [分离检验](tensors/ScalarJetSeparation/check_jets.py) · [反例复算](tensors/ScalarJetSeparation/check_boundary.py)

给出一类混合标量表的实现判据。对所有 a,b≥3，在任意域上构造反例，说明仅凭全部命中位置的一阶分离无法推出局部容量界。

**[给定标量表的 Hall 判据 / A Hall criterion for prescribed scalar patterns](tensors/ScalarPatterns/ScalarPatterns.pdf)** · 4 页 · [TeX](tensors/ScalarPatterns/ScalarPatterns.tex) · [范围与命令](tensors/ScalarPatterns/README.md) · [Lean](tensors/ScalarPatterns/manifest.json) · [有限验算](tensors/ScalarPatterns/check_patterns.py)

每个非零标量只读一个标签，每个标签只允许在指定的 a 个位置出现。允许任意部分重叠。截断自由词上的实现等价于容量 b 的所有者匹配，不覆盖任意标量混合。

**[有序乘法的统一缺口 / A uniform gap via simultaneous scalar cancellation](tensors/UniformDeficit/UniformDeficit.pdf)** · 4 页 · [TeX](tensors/UniformDeficit/UniformDeficit.tex) · [范围与命令](tensors/UniformDeficit/README.md) · [Lean](tensors/UniformDeficit/manifest.json) · [有限验算](tensors/UniformDeficit/check_quotas.py)

在相应根基条件下，m(b+1) 减普通子秩至少为 m/6。这个下界对所有正整数 a、b、m 统一成立。

**[两份截断自由词乘法的普通子秩可加性 / Compulsory scalar slots and two-copy additivity](tensors/ScalarOwners/ScalarOwners.pdf)** · 4 页 · [TeX](tensors/ScalarOwners/ScalarOwners.tex) · [范围与命令](tensors/ScalarOwners/README.md) · [Lean](tensors/ScalarOwners/manifest.json) · [有限验算](tensors/ScalarOwners/check_owners.py)

任意域，b≥3，任意 a≥1：两份普通子秩恰为 2b。一般 m,b≥2 且 (m−1)b≥3 时，在相应根基条件下普通子秩至多 m(b+1)−2。

**[未满宽时移动单位 / Moving units below scalar saturation](tensors/MovingUnits/MovingUnits.pdf)** · 4 页 · [TeX](tensors/MovingUnits/MovingUnits.tex) · [范围与命令](tensors/MovingUnits/README.md) · [Lean](tensors/MovingUnits/manifest.json) · [有限域验算](tensors/MovingUnits/check_shift.py)

在分裂局部代数直积上给出随分量数线性增长的普通子秩缺口。截断自由词在 b>(m−1)(a+2) 时普通子秩可加。未断言所有参数下可加。

## 群上同调 · Group cohomology

**[固定循环作用下的一阶限制缺陷 / Restriction in degree one with a fixed cyclic action](groups/FixedAction/FixedAction.pdf)** · 4 页 · [TeX](groups/FixedAction/FixedAction.tex) · [说明与命令](groups/FixedAction/README.md) · [Lean](groups/FixedAction/Chains.lean) · [有限复算](groups/FixedAction/check_defect.py) · [Hexagon 2701.01340v1](https://hexagonmath.org/2701.01340v1)

固定第二因子的模作用，确定两个循环 p 群直积中不能提升的不变类的独立维数范围，并刻画满维取等情形。

**[用一个上同调次数恢复 Klein 四元群的模 / One-degree recovery of stable Klein modules](groups/RestrictionProfiles/RestrictionProfiles.pdf)** · 6 页 · [TeX](groups/RestrictionProfiles/RestrictionProfiles.tex) · [说明与复验](groups/RestrictionProfiles/README.md) · [Lean 清单](groups/RestrictionProfiles/manifest.json) · [截断环](groups/RestrictionProfiles/check_jets.py) · [实际子群](groups/RestrictionProfiles/check_profile.py) · [Hexagon 2701.01335v1](https://hexagonmath.org/2701.01335v1)

特征 2、模维数不超过 n 时，在次数 2n 用截断环上的代数限制恢复全部非投射块。任意正次数的两点联合检验还给出恰好不可区分的部分。

**[有限限制检验的盲点与共享系数 / Monodromy on a triangle and shared scalars](groups/TriangleMonodromy/TriangleMonodromy.pdf)** · 6 页 · [TeX](groups/TriangleMonodromy/TriangleMonodromy.tex) · [复验说明](groups/TriangleMonodromy/README.md) · [Lean 清单](groups/TriangleMonodromy/manifest.json) · [共享系数复算](groups/TriangleMonodromy/check_repair.py) · [Hexagon 2701.01336v1](https://hexagonmath.org/2701.01336v1)

在特征 2 的初等阿贝尔 2 群中，秩从二升到三后，所有正次数的原域限制余核维数也不足以辨认稳定类型。在构造的三角形模族里，让三组测量共用截断环上的系数，可恢复矩阵相似类。

**[正次数看不见的扩张 / Invisible extensions and two negative degrees](groups/InvisibleExtensions/InvisibleExtensions.pdf)** · 5 页 · [TeX](groups/InvisibleExtensions/InvisibleExtensions.tex) · [复验说明](groups/InvisibleExtensions/README.md) · [Lean 清单](groups/InvisibleExtensions/manifest.json) · [有限矩阵检验](groups/InvisibleExtensions/check_extensions.py)

固定秩至少为三的初等阿贝尔 2 群和特征 2。在所构造的不可分解模族中，全部正次数限制图同构；保留一次作用的标签后，相邻两个负次数之间的 Tate 乘法能恢复参数。

**[非线性限制的同调层下降与滤过标准形 / Nonlinear restrictions in characteristic two](groups/MaximalLocus/MaximalLocus.pdf)** · 6 页 · [TeX](groups/MaximalLocus/MaximalLocus.tex) · [复验说明](groups/MaximalLocus/README.md) · [Lean 清单](groups/MaximalLocus/manifest.json) · [有限复算](groups/MaximalLocus/check.py)

对初等阿贝尔 2 群，在最大秩区域上，全部正次数限制映射只取决于线性部分。区域外，两种限制的首次差异可以推迟到谱序列中任意指定的第 r 页（r ≥ 2，允许群的秩增长）。

**[从对象、映射与周期连接映射识别限制算子 / Jets of restrictions](groups/RestrictionJets/RestrictionJets.pdf)** · 6 页 · [TeX](groups/RestrictionJets/RestrictionJets.tex) · [复验说明](groups/RestrictionJets/README.md) · [Lean 清单](groups/RestrictionJets/manifest.json) · [有限复算](groups/RestrictionJets/check.py)

在给定局部投射维数上界的模类中，所有对象的同调维数都相同，也可能被指向平凡模的一张映射区分。给出两种检验各自的充要条件，以及保留严格周期连接映射时的判据。

**[非线性限制之间的全部自然变换 / Natural operations between nonlinear restrictions](groups/NaturalOperations/NaturalOperations.pdf)** · 6 页 · [TeX](groups/NaturalOperations/NaturalOperations.tex) · [复验说明](groups/NaturalOperations/README.md) · [Lean 清单](groups/NaturalOperations/manifest.json) · [有限复算](groups/NaturalOperations/check.py)

在局部投射维数有界的模类上，用三个对象及指定箭头刻画全部自然变换。给出变换的复合规则，以及将它扩展到更大模类时会遇到的障碍。

**[自然变换的延伸障碍与对偶 / Delayed lifting of natural operations](groups/LiftingDuality/LiftingDuality.pdf)** · 6 页 · [TeX](groups/LiftingDuality/LiftingDuality.tex) · [复验说明](groups/LiftingDuality/README.md) · [Lean 清单](groups/LiftingDuality/manifest.json) · [有限复算](groups/LiftingDuality/check.py)

在特征 2 下，用二次项的余秩和剩余项的最低次数确定检验全局可延伸性需要的最坏层数，并刻画剩余乘法秩最小和次小的情形。

**[同伦不动点的正规化子判据 / Normalizer descent for homotopy fixed points](groups/NormalizerDescent/NormalizerDescent.pdf)** · 10 页 · [TeX](groups/NormalizerDescent/NormalizerDescent.tex) · [复验说明](groups/NormalizerDescent/README.md) · [Lean 清单](groups/NormalizerDescent/manifest.json) · [有限复算](groups/NormalizerDescent/check.py)

在 CW 型单连通空间上，对有限群的有限非空列表（各项是非平凡子群），分别刻画何时能从局部分支唯一恢复全局分支，何时只能保证存在。两个判据都可用有限单连通二维复形检验，证明不要求同伦群有限生成。

**[限制缺陷能持续多久？ / How long can a restriction defect survive?](groups/BlockCost/BlockCost.pdf)** · 8 页 · [TeX](groups/BlockCost/BlockCost.tex) · [复验说明](groups/BlockCost/README.md) · [Lean 清单](groups/BlockCost/manifest.json) · [周期复形](groups/BlockCost/check.py) · [短块检验](groups/BlockCost/short.py)

对两个循环 p 群，刻画所有奇数次限制缺陷及最少满长块数。第一因子为二阶时覆盖全部正次数；没有短块时奇数次缺陷恒定。

**[奇偶次数的联合限制与满长块共享 / Sharing blocks across cohomological degrees](groups/JointCost/JointCost.pdf)** · 12 页 · [TeX](groups/JointCost/JointCost.tex) · [复验说明](groups/JointCost/README.md) · [Lean 清单](groups/JointCost/manifest.json) · [关系](groups/JointCost/check.py) · [粘合](groups/JointCost/glue.py) · [秩](groups/JointCost/packets.py) · [二阶](groups/JointCost/binary.py)

同时指定全部正次数的限制缺陷，求第二因子的最少满长块数。两阶均大于二时由两个最小值决定共享量；只有第二因子为二阶时不能共享。

**[哪些分次模能成为限制缺陷？ / Which graded modules occur as restriction defects?](groups/DefectModules/DefectModules.pdf)** · 9 页 · [TeX](groups/DefectModules/DefectModules.tex) · [复验说明](groups/DefectModules/README.md) · [Lean 清单](groups/DefectModules/manifest.json) · [杯积](groups/DefectModules/check.py) · [配对](groups/DefectModules/diagrams.py) · [最优构造](groups/DefectModules/price.py)

不仅指定每个正次数的维数，还保留杯积映射。给出实现的充要条件、第一因子阶大于二时的四类基本块和重数恢复方法，并证明只看维数可能把所需满长块数低估任意大的倍数。

**[限制缺陷的乘积成本与无界节省 / The cost of multiplication in restriction defects](groups/MixedCost/MixedCost.pdf)** · 10 页 · [TeX](groups/MixedCost/MixedCost.tex) · [复验说明](groups/MixedCost/README.md) · [Lean 清单](groups/MixedCost/manifest.json) · [杯积复算](groups/MixedCost/check.py) · [矩阵秩](groups/MixedCost/windows.py)

两群阶均大于二时，把保留杯积的混合配对最小成本化为两个有界空间上的优化。只用一个正向配对和一个反向配对，联合实现就能比分别最优实现少任意多个满长块。

**[二阶第二因子下的可加性 / Additive costs for graded restriction defects](groups/BinaryCost/BinaryCost.pdf)** · 9 页 · [TeX](groups/BinaryCost/BinaryCost.tex) · [复验说明](groups/BinaryCost/README.md) · [Lean 清单](groups/BinaryCost/manifest.json) · [周期复形](groups/BinaryCost/check.py) · [指定作用](groups/BinaryCost/slice.py)

特征二、第一因子阶至少为四、第二因子为二阶时，保留杯积的最小自由块数对有限直和可加。给出显式公式、指定作用的分层判据和第一因子阶大于四时的全部最优 Jordan 型。

**[指定 Jordan 型的有界核心 / A bounded core for restriction defects](groups/BoundedCore/BoundedCore.pdf)** · 9 页 · [TeX](groups/BoundedCore/BoundedCore.tex) · [复验说明](groups/BoundedCore/README.md) · [Lean 清单](groups/BoundedCore/manifest.json) · [核心修补](groups/BoundedCore/core.py) · [嵌入](groups/BoundedCore/embed.py) · [固定作用](groups/BoundedCore/fixed.py)

指定第一作用在第二范数像上的类型。第一群阶至少为三时，三类计数截到目标串表权重的四倍不改变答案。另给出第一群阶为二的判据以及有限域上的统一扩域结论。

**[配对限制余核何时达到维数下界？ / When do paired restriction defects attain their dimension bound?](groups/FreeSaturation/FreeSaturation.pdf)** · 7 页 · [TeX](groups/FreeSaturation/FreeSaturation.tex) · [复验说明](groups/FreeSaturation/README.md) · [Lean 清单](groups/FreeSaturation/manifest.json) · [系数模](groups/FreeSaturation/coeff.py) · [两层判据](groups/FreeSaturation/jets.py)

要求第二作用完全自由。正向或反向同类配对达到秩下界的重数由同一个整数区间决定，每种可行重数都有绝对不可分解的实现。第二群阶为第一群阶两倍时，正向达界还可由重标度矩阵的前两层识别。

**[单个限制配对的代价 / The price of a single restriction pair](groups/FreePrices/FreePrices.pdf)** · 8 页 · [TeX](groups/FreePrices/FreePrices.tex) · [复验说明](groups/FreePrices/README.md) · [Lean 清单](groups/FreePrices/manifest.json) · [系数模](groups/FreePrices/check.py) · [双旗公式](groups/FreePrices/flags.py)

要求第二作用自由，群阶为 r 和 qr。固定 q 时，单个正向配对的最低秩渐近于 √(r/q)，但足够多份合做时每份只需一个单位。再要求第一作用约化为零，q=2 时单个就要 r/2。另给出有限长度模扩张的生成元最小化公式。

**[多少个配对能共享单个配对的主要成本？ / How many restriction pairs can share the price of one?](groups/SharedCycles/SharedCycles.pdf)** · 6 页 · [TeX](groups/SharedCycles/SharedCycles.tex) · [复验说明](groups/SharedCycles/README.md) · [Lean 清单](groups/SharedCycles/manifest.json) · [系数模](groups/SharedCycles/coeff.py) · [整数拟合](groups/SharedCycles/fit.py)

固定阶数比 q，令 u=√(r/q)。合做 g 份的最低秩与单份之比趋于 1，当且仅当 g=o(u)。在此范围内，所有最优系数模最终都绝对不可分解。另给出任意偶次余核的多重度下界。

**[每份配对的平均代价何时趋于一？ / When does the average price of a restriction pair approach one?](groups/DenseCycles/DenseCycles.pdf)** · 6 页 · [TeX](groups/DenseCycles/DenseCycles.tex) · [复验说明](groups/DenseCycles/README.md) · [Lean 清单](groups/DenseCycles/manifest.json) · [系数模](groups/DenseCycles/check.py) · [分批验算](groups/DenseCycles/batch.py)

固定 q，令 u=√(r/q)。平均秩趋于一当且仅当重数与 u 的比值趋于无穷。一般额外秩有 O_q(u log log r) 上界；几乎处处同阶的下界只适用于文中指定的直和模型。

**[配对限制缺陷的额外秩何时改变尺度？ / A change of scale in the excess rank of paired restriction defects](groups/ExcessBarrier/ExcessBarrier.pdf)** · 7 页 · [TeX](groups/ExcessBarrier/ExcessBarrier.tex) · [复验说明](groups/ExcessBarrier/README.md) · [Lean 清单](groups/ExcessBarrier/manifest.json) · [子式](groups/ExcessBarrier/verify_excess.py) · [路径](groups/ExcessBarrier/contrast.py) · [分块](groups/ExcessBarrier/digits.py)

q = 2 时，固定有理密度 0 < α < 1 的最低额外秩与 √r 同阶。固定 q ≥ 3 时，最坏额外秩仍与 √r 同阶，但几乎每个饱和门槛以下的固定正密度均有归一化额外秩趋零的子序列。

**[从移位循环到多对数额外秩 / From shifted cycles to polylogarithmic excess for restriction pairs](groups/ArithmeticBlocks/ArithmeticBlocks.pdf)** · 7 页 · [TeX](groups/ArithmeticBlocks/ArithmeticBlocks.tex) · [复验说明](groups/ArithmeticBlocks/README.md) · [Lean 清单](groups/ArithmeticBlocks/manifest.json) · [路径](groups/ArithmeticBlocks/paths.py) · [分块](groups/ArithmeticBlocks/packing.py) · [两层分解](groups/ArithmeticBlocks/nested.py)

固定 q ≥ 3，任意固定正密度的额外秩在整条序列上有多对数上界。重数不超过 (r−1)^(2/3) 时给出不限构造的同阶双边界。几乎处处的对数指数 2 下界只适用于文中移位块直和。

**[稀疏系数模的有理逼近障碍 / A rational obstruction for sparse coefficients in paired restriction defects](groups/CoreObstruction/CoreObstruction.pdf)** · 7 页 · [TeX](groups/CoreObstruction/CoreObstruction.tex) · [复验说明](groups/CoreObstruction/README.md) · [Lean 清单](groups/CoreObstruction/manifest.json) · [函数图](groups/CoreObstruction/cores.py) · [幂与分数](groups/CoreObstruction/obstruction.py) · [格权重](groups/CoreObstruction/spread.py)

固定 q ≥ 3，从指定构造推广到任意每列至多一个非零元的作用矩阵及带返回条件的矩形块图，得到门槛下几乎处处的对数指数 2。另对一般系数模证明稳定格权重的分离不等式，不声称一般额外秩也有同一对数下界。

## Lean 形式化 · Selected formal proofs

**[第二十批：不变类的提升缺陷 / The range of restriction defects](verification/lean-20/README.md)** · [Lean](verification/lean-20/FixedRange.lean) · [有限复算](verification/lean-20/check.py) · [清单](verification/lean-20/manifest.json)

[固定循环作用](https://hexagonmath.org/2701.01340v1)：从交叉同态构造实际限制余核。给定对应线性坐标后，证明固定 T 和两个作用都可变时的全部可达维数，包括两个对合的例外。未形式化坐标存在性、与通常维数的对应或全文。

**[第十九批：从环路到相容截面列 / From loop images to a compatible tower](verification/lean-19/README.md)** · [Lean](verification/lean-19/Alignment.lean) · [有限复算](verification/lean-19/groupoid.py) · [清单](verification/lean-19/manifest.json)

[有限覆盖分离](https://hexagonmath.org/2701.00270v1)：用两个群胚和路径运算，推导局部目标的可达陪集。在给定几何相容条件下证明存在严格相容的逐层截面列；不含拓扑模型的构造和同伦极限。

**[第十八批：联合限制与同时对齐 / Simultaneous restriction and alignment](verification/lean-18/README.md)** · [Lean](verification/lean-18/Simultaneous.lean) · [有限复算](verification/lean-18/check.py) · [清单](verification/lean-18/manifest.json)

[有限覆盖分离](https://hexagonmath.org/2701.00270v1)：由乘积坐标与互素因子数据证明正次数联合限制与加权转移互逆，并构造不变陪集的同时提升。不含拓扑逐层拼接。

**[第十七批：补群作用与不变类提升 / Lifting fixed classes](verification/lean-17/README.md)** · [Lean](verification/lean-17/Compare.lean) · [非互素例子](verification/lean-17/Nonlift.lean) · [有限复算](verification/lean-17/check_compare.py) · [清单](verification/lean-17/manifest.json)

[有限覆盖分离](https://hexagonmath.org/2701.00270v1)：在给定模逆的正次数齐次模型上构造不变类提升；另验证特征 2 下存在不能提升的不变类。

**[第十六批：棱柱同伦与模型比较 / Homogeneous prism comparison](verification/lean-16/README.md)** · [Lean](verification/lean-16/Prism.lean) · [有限复算](verification/lean-16/check_prism.py) · [清单](verification/lean-16/manifest.json)

[有限覆盖分离](https://hexagonmath.org/2701.00270v1)：在全体顶点元组的齐次等变模型上证明投影与截面诱导互逆的正次数上同调映射。与补群作用及转移的完整对接尚未形式化。

**[第十五批：商群上的限制和转移 / Transfer on cohomology quotients](verification/lean-15/README.md)** · [Lean](verification/lean-15/OnClasses.lean) · [有限复算](verification/lean-15/check_on_classes.py) · [清单](verification/lean-15/manifest.json)

[有限覆盖分离](https://hexagonmath.org/2701.00270v1)：在共同顶点集上的齐次等变模型中直接定义两张商群映射，证明复合公式。未形式化整个拓扑拼接。

**[第十四批：从余循环构造商群 / Homogeneous cocycles modulo coboundaries](verification/lean-14/README.md)** · [Lean](verification/lean-14/Classes.lean) · [有限复算](verification/lean-14/check_classes.py) · [清单](verification/lean-14/manifest.json)

[有限覆盖分离](https://hexagonmath.org/2701.00270v1)：在齐次等变上链模型中构造商群和自然投影，正次数湮灭公式不再预设投影性质。具体群模型的识别和拓扑拼接尚未完整形式化。

**[第十三批：正次数的群阶湮灭 / Annihilation by a homogeneous contraction](verification/lean-13/README.md)** · [Lean](verification/lean-13/Annihilate.lean) · [有限复算](verification/lean-13/check_contraction.py) · [清单](verification/lean-13/manifest.json)

[有限覆盖分离](https://hexagonmath.org/2701.00270v1)：从交错删点和等变轨道求和构造余边界原像，推出给定齐次表示下的湮灭公式。具体群上同调模型与拓扑拼接仍需外部论证。

**[第十二批：从余循环构造转移 / Transfer on cocycles](verification/lean-12/README.md)** · [Lean](verification/lean-12/Transfer.lean) · [一阶复算](verification/lean-12/check_transfer.py) · [清单](verification/lean-12/manifest.json)

[有限覆盖分离](https://hexagonmath.org/2701.00270v1)：在明确的余循环表示假设下推导限制与转移的两条复合公式，接回联合零检测和同时对齐。具体 EG 上链模型及拓扑拼接未完整形式化。

**[第十一批：不可替代分量的容量上界 / Ordered transfer and capacity](verification/lean-11/README.md)**

[主证明](verification/lean-11/Transfer.lean) · [清单](verification/lean-11/manifest.json) · [复验](verification/lean-11/verify.py) · [预期输出](verification/lean-11/expected.txt)。从标量与根基项的坐标展开推导容量定理，包含联合核分离、满射和整列保序转移。抽象代数与坐标间的对应仍为书面论证。

**[第十批：独立代表与同时消去 / Independent representatives and simultaneous cancellation](verification/lean-10/README.md)**

[主证明](verification/lean-10/IndependentRepresentatives.lean) · [清单](verification/lean-10/manifest.json) · [复验](verification/lean-10/verify.py) · [预期输出](verification/lean-10/expected.txt)。补充统一缺口稿：在抽象秩结构下证明 Rado 充分性、配额调度及强制分量的组合论结论。具体域上的实现和后续张量步骤未全部形式化。

**[第九批：有序词的普通与几何边界子秩 / Ordinary versus border subrank](verification/lean-09/README.md)**

[主证明](verification/lean-09/OrdinaryAndBorder.lean) · [清单](verification/lean-09/manifest.json) · [复验](verification/lean-09/verify.py) · [预期输出](verification/lean-09/expected.txt)。每个分量有 b 个字母，单因子的普通子秩恰为 b。对 m 个相同分量，普通子秩至少 mb，严格小于 m(b+1)；b ≥ 3 时几何边界子秩为 m(b+1)。没有断言普通子秩可加。

**[第八批：有序词乘法的几何边界子秩等式 / Exact geometric width for ordered words](verification/lean-08/README.md)**

[主证明](verification/lean-08/WordEquality.lean) · [标量轴计数](verification/lean-08/SlotCount.lean) · [清单](verification/lean-08/manifest.json) · [复验](verification/lean-08/verify.py) · [预期输出](verification/lean-08/expected.txt)。无限域、b ≥ 3、a ≥ 1，m 个相同分量的几何最大宽度为 m(b+1)。主证明同一坐标下核实上下界，不含普通子秩。

**[第七批：相同因子直积的几何下界 / Lower bound for identical factors](verification/lean-07/README.md)**

[Lean 源码](verification/lean-07/ProductWords.lean) · [清单](verification/lean-07/manifest.json) · [复验](verification/lean-07/verify.py) · [预期输出](verification/lean-07/expected.txt)。将单因子闭包定理扩展到任意 m 个相同分量。完整矩阵允许混合分量；不包括上界。

**[第六批：从有序词到一般矩阵限制的闭包 / Word restriction closure](verification/lean-06/README.md)**

[Lean 源码](verification/lean-06/WordClosure.lean) · [清单](verification/lean-06/manifest.json) · [复验](verification/lean-06/verify.py) · [预期输出](verification/lean-06/expected.txt)。任意无限域上的单因子下界，含所有基词求和及多项式闭包；不包括上界和多因子情形。

**[第五批：任意大小的有序词构造 / Ordered-word certificate](verification/lean-05/README.md)**

[合并证明](verification/lean-05/OrderedDegeneration.lean) · [版本](verification/lean-05/manifest.json) · [复验](verification/lean-05/verify.py) · [预期输出](verification/lean-05/expected.txt)。从实际四标签初始表推导任意字母数、任意正块长的单因子系数判据。

**[第四批：四篇预印本的局部证明 / Four preprints](verification/lean-04/README.md)**

[有限指标转移](verification/lean-04/CoarseTransfer.lean) · [秩二障碍](verification/lean-04/RankTwo.lean) · [混合秩稳定性](verification/lean-04/MixedStability.lean) · 有序词：[起点](verification/lean-04/WordSeed.lean)、[扩充](verification/lean-04/AlphabetStep.lean)、[拉伸](verification/lean-04/OrderedWords.lean)

[版本和范围](verification/lean-04/manifest.json) · [复验](verification/lean-04/verify.py) · [预期结果](verification/lean-04/expected.txt)。六个模块分别验证关键推理，不构成四篇主定理的完整形式化。

**[第三批：图判据的重数归并 / Graph multiplicities](verification/lean-03/README.md)**

[Lean](verification/lean-03/GraphTotals.lean) · [清单](verification/lean-03/manifest.json) · [复验](verification/lean-03/verify.py) · [预期结果](verification/lean-03/expected.txt)。同一成分按无序端点合并后再取奇偶，不能把独立成分合并。

**[第二批：减少三个外部前提 / Removing hypotheses](verification/lean-02/README.md)**

- [素数供给](verification/lean-02/PrimeSupply.lean)：对任意给定的起始位置和数量，证明存在更晚的二倍区间，其中素数多于所给数量。不再假设这一数论步骤。
- [有限群平均](verification/lean-02/FiniteAveraging.lean)：从任取的商类代表构造等变集合截面，不是线性分裂。
- [素数周期](verification/lean-02/PrimePeriods.lean)：从不同素数和明确的对数规律推出周期独立。真实欧拉积和解析输入尚未形式化。

[清单](verification/lean-02/manifest.json) · [复验程序](verification/lean-02/verify.py) · [预期结果](verification/lean-02/expected.txt) · [Lean 版本](verification/lean-02/lean-toolchain) · [包校验值](verification/lean-02/SHA256SUMS)

## 核验边界 · Scope

AI 辅助完成的研究稿与验证材料，未经人类同行评议。核验只覆盖逐项标明的命题及范围，未声称完整形式化全部论文或首创性。AI-assisted work, not human peer-reviewed. The Lean checks apply to the named statements with their explicit inputs. Checksums establish file integrity, not mathematical validity.

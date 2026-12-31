# 研究进度 · Research progress

[最新手稿 · Manuscripts](publications/2027-01-01/README.md) · [中文首页](README.zh-CN.md) · [English](README.md)

**状态说明。** “已复核”指已有独立 AI 检查的固定版本；不代表人类同行评议、期刊录用或完整形式化证明。“复核中”表示仍可能改变，不作为已确立结论引用。时间按北京时间，仓库以 Git 提交时间为准。

**Scope.** This public research log records reproducible milestones. A checked manuscript is a versioned research draft, not a claim of priority. Work in review may change.

## 2027-01-01

### 已复核 · Checked

- [辫群删除商与相容构型 / Braid deletion quotients](publications/2027-01-01/geometry/DeletionQuotientsAndCoherentObstructions.pdf)：保留至多 k 股的删除信息，给出有限置换群可提升的判据和共轭分类。已在正文补明 Zaremsky 的 k-loose 命名及二阶先例。

- [等张量矩 / Equal tensor moments](publications/2027-01-01/monodromy/equal-tensor-moments.pdf)：构造不同根系的例族，所有混合张量次数下的不变量维数相等，但对称与交替分量可以不同。

- [Weil 限制的分裂域 / Permuted elliptic factors](publications/2027-01-01/monodromy/weil-cycle-fields.pdf)：在构造的椭圆曲线族中按分量确定分裂域的群作用，特别处理高阶循环与分圆作用。二次交换情形已有先例。

- [有限伴随数据与单标记 / Finite companions](publications/2027-01-01/monodromy/finite-companions.pdf)：17 页加强版，从指定实际对应表示的迹匹配恢复共同根数据。密度结论要求这些比较本身覆盖密度一的系数素数集。保留下方原版供对照，不重复计为独立成果。

- [仿射几何](publications/2027-01-01/README.md)：从单生成塔判据到局部与整体的差距，再到依赖具体映射的构型空间障碍。首批五篇正文和一份补充证明。
- [表示与单值群](publications/2027-01-01/README.md)：共同模型、局部恢复、单个迹标记和所需张量次数。初版四篇正文，含有条件的算术应用。
- [四次环复验证书](publications/2026-12-31/quartic-parity-certificates/README.md)：补齐两篇张量稿的五个 Python 文件和三项入口的复验记录。前一批稿件见 [2026-12-31](publications/2026-12-31/README.md)。

### 复核中 · In review

- 代数对应与伴随系：已写出有限伴随数据的补充判据，正检查从一个实际投影得到各处特征多项式的步骤。半单性与不可约性须另核对各系数处的假设。
- 迹匹配密度：对照 Rajan 的强重数一定理，分别检查原基域和扩域后同构的条件。
- 局部表示：已检查两类几何实现。指定地点的逐元素共轭不等于整体共轭，也不构成同一相容系在不同素数处失配的证明。
- 极点与不变量：对照 Li–Zhang 和 Artin 的先例后，仅保留为辅助论证。检测到不变向量不代表已构造相应的代数循环。
- 下中心级数商：每一层的有限子群判据和首次无扭层级通过独立 AI 数学初审。已对照已有的充分高层无扭结论和低阶分类。独立提升证明及中心化子的诱导滤过已通过数学初审。证明针对具体的扩张类，不主张整个二阶上同调群为零。整稿的数学与先例核查已通过，已补充低阶文献出处并重建 PDF，正在核对终版。

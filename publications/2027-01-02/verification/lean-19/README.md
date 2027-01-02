# 从环路到相容截面列 · From loop images to a compatible tower

[Hexagon v1](https://hexagonmath.org/2701.00270v1) · [原稿源包](https://hexagonmath.org/src/2701.00270v1) · [前一批：联合限制](https://github.com/JA20261201/MATH/tree/7f27a8f3969fbaaa9c6f449b46232c2b29e13e95/publications/2027-01-02/verification/lean-18) · [Lean](Alignment.lean) · [有限复算](groupoid.py)

**怎样保证逐层选出的解能拼成同一列？** 只证明每一层都有解还不够。新证明从已选的下层截面出发，在不改变它的前提下，选择一个同时满足全部局部要求的上层截面。最终得到一列截面，每个投影等式都成立。

对应 *Separating finite covers: algebraic rigidity and Sylow assembly of continuous configurations* 的引理 `lem:assembly`，特别是 `eq:loop` 和随后的归纳。上一批已核查 `eq:res` 的正次数齐次上同调计算，但在对齐时输入的是一个带有子群和位移的陪集 `Joint.Choice`。本批从两个群胚及其间的函子构造这些数据。**群胚**在这里把点和可逆的路径类分开记录；同一分支中的点并不要求相等。

## 证明链 · Proof chain

1. **路径给出位移。** `CommaAssembly.Model` 使用函子 κ 和目标群胚中一个基点的环路群坐标。提升由下层对象 x 及路径 t（从基点到 κx）表示。给定从 x 到 y 的箭头 f 和另一条参考路径 u，位移由顺次走 t、κf、u 的逆路径得到。`Model.translate` 证明箭头等式等价于坐标平移。这里使用所有参考路径，不要求在所有对象上选取等变坐标。
2. **环路给出陪集。** `LoopAssembly.Paths` 证明环路像对加法和整数倍封闭。把局部目标移到给定下层原点上，可达的坐标恰是该子群的一个陪集。由补群作用保持可达性、在原点按给定线性作用变换以及目标分支不变，推出代表的位移落在环路像中。`Datum.choice` 据此生成前版的输入。
3. **所有因子共用一个类。** `CommaAssembly.simultaneous` 将平均与联合限制的逆映射接回路径模型，得到一个整体类。对每个因子，它的限制平移原点后，都有一条来自目标的下层箭头满足相应的路径等式。无需假设某个任意给定的代表本身不变。
4. **一次选择延伸为相容列。** `TowerAssembly.Layer.restrictedZero` 从下层匹配、局部目标相容性、障碍自然性及可提升分支的局部障碍为零推出限制为零。`unobstructed` 用 n+1 次联合检测，`advance` 用 n 次同时对齐，`TowerAssembly.compatibleSections` 通过依赖递归构造相容列。塔的第 t 个位置是论文第 t+1 层；从这里走一步时 n=t+2。存在性证明使用经典选择，不是求截面的数值算法。

## 边界 · Scope

The Lean endpoint produces one sequence of global section objects with exact bonding equalities and the prescribed local observations at every finite stage. It assumes an aligned start, a nonempty finite factor list with compatible product charts, actions, permutations and coprime size data, a loop-group chart, functorial path transport, a strictly fixed origin and a target invariant up to arrows. For an unobstructed lower section the data must supply translation by a global cohomology class, lying over that section and observed locally by restricted translation. These are **inputs**, not derived topological facts. The local observations must agree along the specified arrows. Neither an aligned successor nor an invariant coset representative is supplied.

尚未从拓扑空间构造这些群胚及其相容律，也没有形式化系数系统的几何识别、Postnikov 塔的存在或其同伦极限。这里的可达性只比较分支，不能用它取代下一层所需的整个基本群胚。结论不包含唯一性，也不声称匹配极限中的完整局部同伦类。This is partial formal verification, not a proof in Lean of the full lemma or the whole paper. AI-generated and independently AI-checked, not human peer-reviewed.

## 有限实例 · Finite checks

[程序](groupoid.py) 独立使用循环群 C₆ 的二次上同调模型（不变元模范数像），系数为四维二元空间与四维三元空间的直和。先遍历上层图的连通分支，再与基点环路像逐一比较。两个局部模型分别有 64、243 个提升，环路像大小为 8、9；分别有 2/2、3/9 个分支不变。非基点处坐标变换包含平移。5,184 是逐对对齐的目标数，不是不同的陪集数；共产生 36 个整体类。这个程序不模拟整座塔，也不证明循环模型与一般上同调的识别。

## 复验 · Reproduction

Linux x86-64，CPython 3.12.16 标准库；将 [Lean 4.37.1 官方发行包](https://github.com/leanprover/lean4/releases/tag/v4.37.1) 的 bin 放在 PATH 首位，需 lean、leanchecker、leanexport、nanoda_bin。仅导入 Std，无需 Mathlib。使用本目录中已审查的整套文件：

```sh
sha256sum -c SHA256SUMS
python3 -I -B verify.py > lean-run.txt && diff -u expected.txt lean-run.txt
python3 -I -B groupoid.py > run.txt && diff -u groupoid-expected.txt run.txt
python3 -I -B -O groupoid.py > opt.txt && diff -u groupoid-expected.txt opt.txt
```

[版本](lean-toolchain) · [清单](manifest.json) · [验证器](verify.py) · [Lean 输出](expected.txt) · [有限复算输出](groupoid-expected.txt) · [校验值](SHA256SUMS)

The runner checks the Lean hash, strict compilation, axiom lists, module replay, exports, kernel replay and Nanoda. Only propext, Classical.choice and Quot.sound are permitted. It is not a sandbox. The source archive was checked separately: main.tex SHA256 `3898c6ae063641000be089e242abcf50dbf06aa1e047ffb966f312cdda428b37`. The offline runner does not download the manuscript.

保留前版 Simultaneous.lean 的 131,143 字节原始前缀，旧注释仅描述各自模块。原有 204 项，新增 55 项（路径 28、群胚模型 22、塔 5），共 259 项核查目标，含定义，不是 259 个独立定理。下列负对照分别执行，均须退出 1，且报指定信息：

```sh
python3 -I -B verify.py --negative-fixture
# EXPECTED REJECTION: Lean rejected the false theorem
python3 -I -B groupoid.py --negative-control
# FAIL: ignoring the chart shift changes the upper component
```

# 联合限制与同时对齐 · Simultaneous restriction and alignment

[Hexagon v1](https://hexagonmath.org/2701.00270v1) · [原稿源包](https://hexagonmath.org/src/2701.00270v1) · [前版单个直积分解](https://github.com/JA20261201/MATH/tree/b85b0661633f5d970d5f956e3133d054c5d1d8e5/publications/2027-01-02/verification/lean-17) · [Lean 源码](Simultaneous.lean)

**从一个全局类出发，同时限制到各个因子，能否原样恢复？反过来，局部选择能否同时实现？** 在下述正次数齐次上同调模型中，答案都是肯定的。给定每个因子的精确不变类，整体类有且只有一个。若只给定不变陪集，证明构造一个相容选择，不主张唯一。

## 对应原稿的哪一步

核对 *Separating finite covers: algebraic rigidity and Sylow assembly of continuous configurations* 的同时对齐引理（`lem:assembly`）中的公式 `eq:res` 和 `eq:loop` **之后**的陪集平均。公式描述正次数整体上同调与各个 Sylow 因子的补群不变部分之间的同构。有限个因子时，这里用元组表示直和。

入口是 `ProductAssembly.simultaneous`。令 eᵢ 为第 i 个因子的轨道列表长度，dᵢ 为其余长度之积，也等于对应补群的平移列表长度。证明从两两互素和这些长度计算整数 βᵢ，使 Σ βᵢdᵢ = 1。对局部不变类元组 b，逆映射是 Σ βᵢ corᵢ(bᵢ)。

1. **统一整体坐标。** `Charts` 通过顶点双射和作用相容性拉回上链，证明各个直积坐标给出同一整体上同调的双向线性识别，而不把商空间同构作为最终定理的输入。
2. **证明交叉项为零。** `Weights` 与 `Joint` 利用 eᵢ 消去第 i 个局部类，且 eᵢ 整除其他 dⱼ，从而 βᵢdᵢ 在该局部群上作用为恒等。对不同因子，先转移再限制得到零。对相同因子，得到补群作用之和，在不变类上就是乘 dᵢ。
3. **先平均陪集，再同时提升。** 只要求给定代表与每个平移之差落在指定加法子群内。先用 βᵢ 倍的补群作用和得到同陪集的不变代表，再应用上述逆映射。原代表本身不必不变。

## 证明边界 · Scope

要求非空无重复的完备有限指标表、正次数、整数模及作用律、每个因子的乘积坐标与顶点及系数作用的匹配、列表置换性质、两两互素和补积长度公式。用于有限幂零群时，要在外部把群写为 Sylow 直积，选取相应的乘积坐标及枚举，并确认这一齐次模型与通常群上同调、限制的对应。**没有**在 Lean 中从抽象群构造 Sylow 分解、证明环路像公式、建立几何挠子对应或完成 Postnikov 塔及其极限。不能据此宣称整个引理或论文已形式化。这里验证经典代数步骤，不主张新发现。

The integrated theorem constructs mutually inverse joint restriction and weighted transfer on actual homogeneous cohomology quotients in positive degrees, under the stated vertex charts, factor actions, orbit permutations and coprime size data. It constructs representatives in compatible cosets. There is no input asserting a cohomology isomorphism, a transfer identity or a modular inverse at this endpoint. This does not formalize the full topological assembly or uniqueness of sections.

## 独立有限复算 · Finite checks

[检查程序](check.py) 独立使用循环生成元的交叉同态模型。对 C₂ × C₃ × C₅ 和 C₄ × C₃ × C₅，系数为 ℤ/4 ⊕ ℤ/3 ⊕ ℤ/5 ⊕ 𝔽₃² ⊕ 𝔽₂²。整体生成元在前三项上作用平凡，在后两项上分别取负 Jordan 块和三阶作用。逐个枚举一阶余循环，模掉主余边界，检查限制和转移是否与代表选择无关。

- 两组分别得到 30、60 个整体类，与局部不变类的元组逐一对应。除了两个方向的复合公式，还检查了 44、60 个跨因子转移结果。
- 将局部类投影到前三个系数分量，取核作为子群。分别有 7、13 个不固定的局部类得到非零固定平均。360、720 是逐一对齐的**输入类元组数**，并非不同陪集数。
- Python 和 Lean 独立求解整数权重，解不必逐项相同。Python 只核对这两个例子的一阶上同调，不验证高次或任意群。

## 环境与复验

Linux x86-64，CPython 3.12.16 标准库，[Lean 4.37.1 官方发行包](https://github.com/leanprover/lean4/releases/tag/v4.37.1) 的 bin 置于 PATH 首位，包含 lean、leanchecker、leanexport、nanoda_bin。Lean 只导入 Std。在本目录执行：

```sh
sha256sum -c SHA256SUMS
python3 -I -B verify.py > lean-run.txt && diff -u expected.txt lean-run.txt
python3 -I -B check.py > run.txt && diff -u assembly-expected.txt run.txt
python3 -I -B -O check.py > opt.txt && diff -u assembly-expected.txt opt.txt
```

[Lean 版本](lean-toolchain) · [清单](manifest.json) · [验证器](verify.py) · [Lean 预期结果](expected.txt) · [有限复算预期结果](assembly-expected.txt) · [校验值](SHA256SUMS)

正常退出 0。验证器检查文件散列、严格编译、公理、leanchecker、导出目标、导出内核及 Nanoda。只允许 propext、Classical.choice、Quot.sound。它不是执行不受信代码的沙箱。两个负对照分别运行，应退出 1 且输出指定错误：

```sh
python3 -I -B verify.py --negative-fixture
# EXPECTED REJECTION: Lean rejected the false theorem
python3 -I -B check.py --negative-fixture
# EXPECTED REJECTION: missing transfer weight breaks the right inverse
```

本文件保留前版 Compare.lean 的完整字节前缀（152 个核对目标），追加 52 个目标，共 204 项，含定义和辅助引理，并非 204 个独立定理。前缀开头的说明仅针对其所在的早期抽象模块。发布前另行核对原稿源包中 main.tex 的 SHA256 为 `3898c6ae063641000be089e242abcf50dbf06aa1e047ffb966f312cdda428b37`；离线验证器不会下载原稿。AI 生成并经独立 AI 复核，未经人类同行评议。

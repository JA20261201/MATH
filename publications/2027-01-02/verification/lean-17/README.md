# 从子群的不变类构造整体提升

[Hexagon 原稿 v1](https://hexagonmath.org/2701.00270v1) · [论文源包](https://hexagonmath.org/src/2701.00270v1) · [上一版：棱柱比较](https://github.com/JA20261201/MATH/tree/bc33b811a7446cac32bf4b407a022a4e4c076fa3/publications/2027-01-02/verification/lean-16) · [主证明](Compare.lean) · [非互素例子](Nonlift.lean)

**一个局部上同调类什么时候可以提升到整体？** 在这里的正次数齐次模型和下述互素条件下，判据正好是它在补群作用下不变。证明还给出了一个具体的提升，而不要求从每个类中预先选出不变代表。

## 证明如何接起来

以直积 P×Q 为应用背景。P 作用在 Y 上，Q 在 Y 上不动顶点，只作用于系数。在共同模型 Y×Q 上，Q 还要平移第二个顶点坐标。设 π 为第一坐标投影，i 为选择第二坐标的截面。

1. π 的拉回在上链上就与 Q 作用交换。i 的拉回在上链上却可能不交换。利用棱柱同伦证明两种拉回在正次数上同调上互逆，才可推出 i 的拉回在类上也与 Q 作用交换。
2. 把共同模型的限制与转移移到 Y 上。先转移再限制是 Q 的作用求和；先限制再转移是乘以指数 d。限制的像由不变类组成。
3. 取 P 作用下被置换的顶点列表，长度为 e。前版的收缩证明给出 e 湮灭正次数局部类。若有整数 u、v 使 ud=1+ve，则每个不变类 b 的一个整体提升是 u·cor(b)，因为再限制得到 ud·b=b。

在有限群应用中，可取 Y=P，列表恰好枚举 P 和 Q，分别得到 e=|P|、d=|Q|。Lean 的假设是明确的作用与交换律、平移列表与逆变换、置换条件、正次数以及上述整数等式。列表长度计入重数。结论不要求系数是域，也不声称单个限制必为单射。

[Compare.lean](Compare.lean) 完整保留前版 Prism.lean 的 96,839 字节。新增 22 个检查目标，其中 `Compare.productTransfer` 将两条复合公式、不变类判据和显式提升放在同一个结论里。这是对原稿同时对齐引理（`lem:assembly`）中代数步骤的补验，未把整套 Sylow 分解、所有素数的拓扑选择及 Postnikov 塔形式化。

## 非互素时：相同的群，不同的答案

在特征 2 下取 P=Q=C₂，指数不可逆。若 P 在二元二维空间上作用平凡、Q 交换两坐标，有限复算中不变类仍全部可提升。换成下面的四维模，结论就失败了。

在 F₂⁴ 上让两个生成元分别作用为 I+N 和 I+T，其中 N 把 e₂ 送到 e₁，T 把 e₂ 送到 e₃、把 e₄ 送到 e₁，其他基向量的像均为零。局部一阶上同调的类可用 c e₃+d e₄ 表示，全都不变，但只有第四坐标为零的类能提升。

例如，若 e₄ 所代表的类可以提升，整体交叉同态在两个生成元的值 x、y 应满足 x=e₄ 模 ⟨e₁⟩、Ny=Tx=e₁ 以及 Ty=0。第二式迫使 y 的第二坐标为 1，因此 Ty 的第三坐标为 1，矛盾。

[Nonlift.lean](Nonlift.lean) 的 18 个目标独立验证该四维模的群作用、交叉同态、主余边界和提升分类，入口为 `Nonlift.classification`。它是一个补充例子，不是对互素条件下结论的反例。两个模块合计 170 个核对目标，包含前版的 130 项、定义和辅助结果，不是 170 个独立主定理。

**English scope.** In the positive-degree homogeneous quotient model, projection intertwines the complementary action on cochains; its inverse on classes does so by the prism comparison. Restriction has precisely the invariant image under the stated inverse-index condition, with an explicit lift by scaled transfer. A separate degree-one crossed-homomorphism certificate exhibits failure outside the coprime range. This neither proves injectivity of one restriction nor formalizes the topological assembly.

## 复算与版本

[Python 有限复算](check_compare.py) · [预期输出](compare-expected.txt)。六组正次数比较核对 562,536 个链映射矩阵项与 778 项降到商空间的条件。截面在上链层面有 7 组不交换，但在相应的上同调类上交换。脚本另用生成元取值穷举核对两个特征 2 例子。

在 Linux x86-64、CPython 3.12.16、[Lean 4.37.1 官方发行包](https://github.com/leanprover/lean4/releases/tag/v4.37.1) 下，先将发行包的 bin 放在 PATH 首位，需 lean、leanchecker、leanexport 和 nanoda_bin。仅依赖 Std 及 Python 标准库。在本目录运行：

```sh
sha256sum -c SHA256SUMS
python3 -I -B verify.py
python3 -I -B check_compare.py
```

[版本与目标清单](manifest.json) · [Lean 预期输出](expected.txt) · [验证器](verify.py) · [校验值](SHA256SUMS)。正常退出 0。两个程序分别加 `--negative-fixture` 时应退出 1：Lean 拒绝 0=1，有限复算报告 `FAIL: section does not intertwine Q on cohomology`。验证器严格编译，核对声明、公理和导出结果，用 Lean 内核和 Nanoda 复核。只允许 propext、Classical.choice、Quot.sound。它不是运行不可信程序的沙箱。

原稿源包 main.tex SHA256：`3898c6ae063641000be089e242abcf50dbf06aa1e047ffb966f312cdda428b37`。发布前另行核对，离线验证器不下载原稿。AI 生成并经独立 AI 复核，未经人类同行评审。

# 截断自由词代数直积的几何边界子秩等式

[主证明](WordEquality.lean) · [辅助的标量轴计数](SlotCount.lean) · [原论文](https://hexagonmath.org/2612.13386v1) · [原始源包](https://hexagonmath.org/src/2612.13386v1) · [上一版下界](https://github.com/JA20261201/MATH/tree/c6a71df0e63398a09d247286038ad28850242522/publications/2027-01-02/verification/lean-07)

**最终定理：`Cayley.free_geometric_max`（第 5022 行）。** 给定任意无限域、b ≥ 3、a ≥ 1 和 m ≥ 1。每个分量有 b 个不交换的字母，基包括空词，长度超过 ab 的词截为零。取 m 个相同分量的直积和 k = (b+1)a 个有序输入。令 n 是目标对角张量的宽度。在一般逐模式矩阵限制的消失多项式闭包中：

- 宽度 m(b+1) 的单位对角张量属于闭包；
- 宽度 n 的单位对角张量若属于闭包，则 n ≤ m(b+1)。

上下界都使用同一个 `Cayley.Attains` 定义。特别地，改变 n 不会改变源字母数、源截断度、输入槽数或源分量数。这是论文 `thm:free` 中几何边界子秩等式的词基坐标形式，含 m = 1。此处的改进是**形式化覆盖**，不是再次宣称论文的数学结论为新结果。

## 上界如何排除任意更大的 n

1. `Cayley.actualFlat` 在每个输入槽对全部基词收缩，再对 m 个分量求和。每个槽的矩阵可自由混合源分量，输出矩阵也可自由取值。`actualFlat_budget` 从实际有序乘法递归证明各输出行能展开为有限个纯项，每项输入词总长至多 ab。各行的系数不同，但输入矩阵的列必须共享。
2. 有 k 个输入，所以每个纯项至少在 a 个槽选空词。从每个输出行各选一项。若 na > km，必有两行在同一个槽、同一分量使用同一个空词列。见 `ScalarCollision.scalar_collision`。
3. `Exterior.D` 用递归删列构造交替形式。重复行直接给出零，不除以 2，在特征二仍成立。将 k 个槽的行列式相乘得到 `Cayley.K`。上一步的碰撞使这个乘积为零。
4. `RowExtension.extend_coeffs` 与 `Cayley.polynomial` 将纯行上的值延拓为坐标多项式。`eval_zero` 证明逐行有限线性组合保留消失，`separator_diagonal` 证明同一多项式在单位对角上等于 1。于是 `free_upper` 在闭包层面排除了所有更大宽度，不以曲线选择、DVR 饱和或行列式公式作外部假设。

## 下界与统一坐标

第七批的 3340 行保留为字节相同的前缀。它从四标签构造开始，处理字母扩张、正整数伸长、截断词乘法、非零参数处的真实矩阵限制、原点特化以及分量复制。随后 `FlatBridge` 把一维槽号和目标编号重排为分块坐标；`arrange_actual` 证明重排后的每个实际限制仍属于同一个 `ImageAt`，`free_lower` 用多项式拉回把下界放回 `Attains`。

[SlotCount.lean](SlotCount.lean) 是单独的交叉检查。它用线性消元证明 m 个向量的张成空间最多包含 m 个不同坐标轴，在给定每个标签至少出现 a 次的前提下证明计数上界及等号饱和。**它不是主证明的前提**，也没有独自验证从退化得到这些入射条件的步骤。

## 范围与版本

原稿 main.tex SHA256：`e3663f57f921ebe9ceb764ef7987196c9a49e4aca56f2b54865bc359537f7c61`。主文件核对 222 项指定声明（含复用的 138 项），辅助文件核对 12 项。声明数不是不同数学定理数。

形式化使用 Lean.Grind.Field、InfinitePoints、词基坐标和由有限表达式定义的消失多项式闭包。任意基域上的几何解释是在其无限代数闭包上应用该定理；这里没有在 Lean 内构造代数闭包，也未与第三方张量库核对。没有证明普通子秩、异质分量、论文其他定理或全文。未更改学术平台记录，未经过人类同行评议。

**English scope.** For the ordered multiplication tensor of m identical free associative algebras on b ≥ 3 generators truncated beyond length ab, with (b+1)a inputs and a ≥ 1, the exact maximum diagonal width in the vanishing-polynomial closure of the full restriction image over any infinite field is m(b+1). Both directions use the same width predicate. The upper proof constructs a separating polynomial by extending the product of alternating forms, proves collision from actual word contraction, and evaluates the separator on the diagonal. It does not assume a curve selection theorem or a determinant identity. The independent scalar-span count is conditional on incidence hypotheses and is not used in the main proof. Interpreting the result geometrically over a finite base requires application over an infinite algebraic closure. Ordinary subrank and the entire paper are not certified.

## 复验 · Reproduction

在 Linux x86-64 使用 CPython 3.12.16 和 [Lean 4.37.1 官方发行包](https://github.com/leanprover/lean4/releases/tag/v4.37.1)。将发行包的 bin 目录放在 PATH 首位，需要 lean、leanchecker、leanexport、nanoda_bin。只依赖 Std。核对 [SHA256SUMS](SHA256SUMS) 后在本目录运行；验证程序不是运行不可信代码的沙箱。

```sh
python3 -I -B verify.py
```

正常应退出 0，并与 [expected.txt](expected.txt) 一致。单独运行负例 `python3 -I -B verify.py --negative-fixture` 应退出 1，拒绝 0 = 1。详见 [声明及版本清单](manifest.json) 和 [验证程序](verify.py)。

Linux x86-64; use the official Lean 4.37.1 tools above and Python 3.12.16. Run offline from this directory. The runner checks file pins, compiles with warnings as errors, audits the named declarations, replays them and verifies their exports with the Lean kernel and Nanoda. Only propext, Classical.choice and Quot.sound are allowed. The separate negative control must fail. AI-assisted; not human peer-reviewed. This does not certify the mathematical hypotheses outside the named formal proofs.

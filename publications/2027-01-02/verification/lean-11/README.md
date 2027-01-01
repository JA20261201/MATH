# Lean 11 · 不可替代分量的容量上界

[对应手稿](https://github.com/JA20261201/MATH/tree/e3c7b64090bf098a7af4f7963b6f09ac086753a8/publications/2027-01-02/tensors/IndispensableProducts) · [完整 Lean 文件](Transfer.lean) · [核对清单](manifest.json)

**本次从有序乘法的坐标展开证明了手稿的容量定理。** 原有验证在给出局部秩界后核对命中次数。本次还证明了局部秩界从哪里来，以及如何把一整列根基类按原顺序转移到另一标签的测试上，得到矛盾。

最终声明：`Capacity.Data.indispensable_capacity`，对应 `OneGate.tex` 的 `thm:capacity`，源文件 SHA256 为 `3f1a44f61f03bbf80901e62190aeee5352f0a7bc00795778318b5c28e5e3663c`。手稿名指上方固定提交中的文件，不是当前目录的副本。

## 结论的确切含义

在任意域上，选定 b+1 个不同标签及一个切空间维数至多 b 的分量。假设每个所选标签恰好命中 a 次，输入位置的标量张成空间与这组标签满足论文中的交空间条件，并且给出了指定的对角限制。于是至少一个所选标签的目标标量张量可以不用该分量来表示。等价地，同一分量不可能对这 b+1 个标签都不可替代。

这不是任意普通子秩可加性结论。不同分量可能分别可以被省去，却不能同时省去。

## 核对路径

- `Data.Axes` 和 `Data.Intersection` 使用实际有限行的线性张成。通过消元和坐标对偶性，从交空间条件构造在联合核中按要求取值的输入，而非假定逐槽满射。
- `Data.Diagonal` 以有序列表递归展开乘积中的标量项、根基项。低于 ab 次的读出允许任意给定，高于 ab 次的读出为零，恰好 ab 次时使用按原顺序排列的一阶根基类。`tested_of_diagonal` 推出在非命中位置全部取联合根基输入时的测试恒等式。
- `FixedCoefficient.scale_at` 通过消去两个表示的系数证明不可替代项的系数必须同比例变化，不假设已经有分离泛函。
- `detector`、`slot_duals` 和 `saturation` 从线性读出构造双正交向量族。逐坐标消元证明维数约束和等号时的满射性，再用实际布尔命中表双重计数。
- `RadicalLists.lift_word` 在另一个标签的非命中位置逐个实现同一列根基类。`capacity` 用另一标签的测试读取原标签坐标，迫使同一系数既非零又为零。

共核对 49 项声明，包括手稿原有 `Cover.lean` 的 4 项。清单记录证明文件与手稿版本，复验器核对 Lean 文件哈希，手稿哈希另行核对。

## 仍需书面数学的部分

坐标模型使用 `Lean.Grind.Field`，并显式给出标量行、一阶坐标映射和最高次逐位置线性读出。把任意抽象分裂局部结合代数及其根基商空间选基写成该模型、把逐元组函数等式识别为张量等式，仍依赖书面论证。未形式化原稿的所有推论、构造和周期标记反例，也没有使用外部代数库来宣称全文验证。AI 生成，经独立 AI 审核，未经人类同行评审。

**English scope.** This certificate proves the capacity obstruction in an ordered scalar/radical coordinate model over an arbitrary field. It derives the top tests, fixed-coefficient rule, kernel interpolation, dimension inequalities, surjectivity and actual list transfer. The final theorem exhibits an omitted-component representation for at least one of b+1 distinct labels. Passing from an abstract algebra to coordinates and identifying multilinear functions with tensors remain external. The result is not a formalization of the entire manuscript.

## 复验 · Reproduction

在 Linux x86-64 使用 CPython 3.12.16 和 [Lean 4.37.1 官方发行包](https://github.com/leanprover/lean4/releases/tag/v4.37.1)。将发行包的 bin 目录放在 PATH 首位，需要 lean、leanchecker、leanexport、nanoda_bin。只依赖 Std。核对 [SHA256SUMS](SHA256SUMS) 后在本目录运行；验证程序不是运行不可信代码的沙箱。

```sh
python3 -I -B verify.py
```

正常应退出 0，并与 [expected.txt](expected.txt) 一致。单独运行负例 `python3 -I -B verify.py --negative-fixture` 应退出 1，拒绝 0 = 1。详见 [声明及版本清单](manifest.json) 和 [验证程序](verify.py)。

Linux x86-64; use the official Lean 4.37.1 tools above and Python 3.12.16. Run offline from this directory. The runner checks file pins, compiles with warnings as errors, audits the named declarations, replays them and verifies their exports with the Lean kernel and Nanoda. Only propext, Classical.choice and Quot.sound are allowed. The separate negative control must fail. AI-assisted; not human peer-reviewed. This does not certify the mathematical hypotheses outside the named formal proofs.

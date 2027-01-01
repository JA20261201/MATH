# 从截断词乘法到一般矩阵限制的闭包

[Lean 源文件](WordClosure.lean) · [论文](https://hexagonmath.org/2612.13386v1) · [原版源包](https://hexagonmath.org/src/2612.13386v1) · [上一版逐项证明](https://github.com/JA20261201/MATH/tree/330485da44ea352c4539539be40d09ca71b27990/publications/2027-01-02/verification/lean-05)

**主入口：`FullMap.universal_closure`（第 3070 行）。** 固定任意无限域，取 b≥3、a≥1、q=b+1。在 b 个字母的自由结合代数中，把长度超过 ba 的词截为零。对 qa 个输入的有序乘法，宽度 q 的单位对角张量属于一般逐模式矩阵限制的多项式零集闭包。

这是论文 `thm:free` 中**单因子几何边界子秩下界**的坐标表述。它比单看每一项的指数多走了两步：证明非零参数给出的确是矩阵限制，并把参数取零的结论放进消失多项式所定义的闭包。

## 如何对照

1. **所有输入。** `SparseMap.Cell` 给出输出标签和连续 q 块、每块 a 个的输入标签。没有预设乘积非零、词序或单位位置。分块只是对 qa 个有序位置编号。
2. **实际构造。** 从四标签表推到任意字母数和任意正块长，计算截断乘积和归一化指数。参数非零时 `SparseMap.normalized_product` 把各模式标量的乘积化为自然数幂；`actual_sparse_member` 给出稀疏限制族中的实际见证。
3. **闭包。** `ClosureLine.Expr` 用常数、变量、加法和乘法表示任意有限多项式。`finite_roots` 从综合除法证明非零一元多项式的根只落在有限列表中。`monomial_line_in_closure` 由此证明非零参数处恒为零则在原点为零，不把多项式恒等定理作为假设。
4. **一般矩阵。** `FullMap.words_iff` 与 `words_nodup` 证明恰好枚举全部合法基词。第 2909 行的 `contract` 在每个输入位置对所有源词求和，输出也对全部源词求和。`transformed` 允许不同块、块内不同位置、不同目标标签使用不同的任意矩阵行。然后才证明 `sparse_is_full` 与 `image_inclusion`，没有预先把一般限制等同于稀疏选择。
5. **最终量词。** 证明使用 Lean 的 `Lean.Grind.Field` 和 `InfinitePoints`（任一有限列表外还有元素）。有限基域的几何读法要在无限的代数闭包中应用；这里没有构造代数闭包，也没有声称在有限域有理点中取闭包即可。

本文件共 3,083 行、123 个指定声明，包含复用的旧引理和定义。没有形式化普通子秩、上界或多因子结论，也没有把自定义的词基坐标与第三方张量库逐一对接。没有更改论文或平台认证。

**English scope.** For every infinite field and b ≥ 3, a ≥ 1, the width-(b+1) diagonal is in the vanishing-polynomial closure of the full coordinate restriction image of the ordered multiplication tensor, with (b+1)a inputs and truncation degree ba. The full image sums over all legal source words with arbitrary slot-dependent matrices. The sparse inclusion and the polynomial identity argument are proved, not premises. This certifies the single-factor lower-bound construction in coordinates, not the matching upper bound, ordinary subrank, products, or an entire article.

## 复验 · Reproduction

在 Linux x86-64 使用 CPython 3.12.16 和 [Lean 4.37.1 官方发行包](https://github.com/leanprover/lean4/releases/tag/v4.37.1)。将发行包的 bin 目录放在 PATH 首位，需要 lean、leanchecker、leanexport、nanoda_bin。只依赖 Std。核对 [SHA256SUMS](SHA256SUMS) 后在本目录运行；验证程序不是运行不可信代码的沙箱。

```sh
python3 -I -B verify.py
```

正常应退出 0，并与 [expected.txt](expected.txt) 一致。单独运行负例 `python3 -I -B verify.py --negative-fixture` 应退出 1，拒绝 0 = 1。详见 [声明及版本清单](manifest.json) 和 [验证程序](verify.py)。

Linux x86-64; use the official Lean 4.37.1 tools above and Python 3.12.16. Run offline from this directory. The runner checks file pins, compiles with warnings as errors, audits the named declarations, replays them and verifies their exports with the Lean kernel and Nanoda. Only propext, Classical.choice and Quot.sound are allowed. The separate negative control must fail. AI-assisted; not human peer-reviewed. This does not certify the mathematical hypotheses outside the named formal proofs.

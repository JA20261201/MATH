# 有序词乘法：普通子秩与几何边界子秩的严格差距

[Lean 主文件](OrdinaryAndBorder.lean) · [论文](https://hexagonmath.org/2612.13386v1) · [论文源包](https://hexagonmath.org/src/2612.13386v1) · [上一版几何等式](https://github.com/JA20261201/MATH/tree/0b1384d617d78f74b754ec212896abed34b65890/publications/2027-01-02/verification/lean-08)

## 结论

对 b 个不交换的字母，保留空词和长度不超过 ab 的词，乘法是按顺序拼接，超长即为零。考察 k = (b+1)a 个输入的乘法张量及其 m 个相同分量的直和。如下表，a ≥ 1，m ≥ 1。

| 问题 | 已证结论 | Lean 入口 |
| --- | --- | --- |
| 单因子普通子秩，b ≥ 1 | 恰为 b | `Ordinary.free_ordinary_max`（7379 行） |
| 直积普通子秩，b ≥ 1 | 至少 mb，严格小于 m(b+1) | `PurePowerLower.ordinary_lower`（7247 行）、`Ordinary.strict_upper`（7361 行） |
| 直积几何边界子秩，b ≥ 3 | 恰为 m(b+1) | `Cayley.free_geometric_max`（5022 行） |
| 两类宽度的严格差距，b ≥ 3 | 同一套坐标下合并以上结论 | `Ordinary.free_product`（7391 行） |

**m > 1 时没有证明普通子秩一定等于 mb。** 上下界之间仍可能有未排除的宽度。证明的是论文 `thm:free` 的子秩结论，不是论文全文，也不把原稿结论当成新发现。

## 怎么检查

`Cayley.ImageAt`（4660 行）枚举所有合法源词，对每个输入槽允许任意矩阵，最后对源分量求和。`Ordinary.AttainsOrdinary` 要求实际限制就等于单位对角张量；`Cayley.Attains` 只要求该点在同一限制像的消失多项式闭包中。两者都允许矩阵混合不同分量。

主文件前 5032 行与第八批的 WordEquality.lean 字节相同。后续并入标量轴计数、从实际限制推导其前提的证明、普通上下界，合计 7408 行。310 个核对声明包含复用的 234 项，不是 310 个独立研究结论。

1. **不再假设每个输出标签出现足够多次。** 在不含该坐标轴的每个槽，用消元构造线性泛函，令它在轴上取 1、在全部单位列上取 0。对实际对角行收缩，至少一个词元组必须保留下来。长度预算迫使它至少使用 a 个空词，这些位置都必须含有该轴。见 `separate_axis`、`scalar_witness`、`forced_hits`。
2. **满宽时的精确结构。** 双重计数使每个槽恰好命中 m 个标签，每个标签恰好命中 a 个槽。由 `support_rigid`，单位列在其余坐标上为零。`mask_realizes` 证明只保留指定的单位和单字母输入、只读取最高次输出，仍然实现整个对角张量，包括非对角坐标。
3. **排除满宽。** `kill_axis` 与 `interpolate_functional` 从对角等式证明低次列可以逐个选取，不假设矩阵可逆。将一个单位移到该输出标签未命中的位置，同时保持全部字母顺序。`moved_coefficient` 证明选出的最高次输出系数必须为零。对每个词和分量都成立，故整行不可能等于单位对角行。见 `exclude_full`。
4. **实际下界。** 给每个字母分配互不相交的 a 个单位槽，其余槽选该字母。输出只读相应的纯幂。证明先强制所有分配的单位位置，再由词长排除多余的单位，最后排除错分量的坐标。
5. **几何部分。** 四标签构造、字母扩张和伸长给出退化；用交替形式延拓的分离多项式证明上界。不需要把任何普通限制替换成闭包中的点来证明普通上界。

## 适用范围

原稿 main.tex 的 SHA256 为 `e3663f57f921ebe9ceb764ef7987196c9a49e4aca56f2b54865bc359537f7c61`。普通结论只需要 Lean.Grind.Field，允许有限域。几何等式在任意无限域的词基坐标上证明；要按论文解释任意基域上的几何量，可在其无限代数闭包上应用该结论。不能把合并定理直接代入有限基域。抽象商代数与词基模型的同构、代数闭包的构造及无限性、与外部张量库的等价性、一般分裂局部代数及其对称性结论不在本次验证内。未更改学术平台记录，未经人类同行评审。

**English scope.** The check covers the subrank conclusions of the ordered-free-words theorem in full matrix coordinates. For b, a, m ≥ 1 over any field, one copy has ordinary subrank b, and m identical copies have ordinary subrank at least mb and strictly below m(b+1). For b ≥ 3 the maximum diagonal width in the vanishing-polynomial closure over any infinite field is m(b+1). Thus the gap is strict. The proof derives the incidence bound from the actual restriction and proves the complete masked tensor equality; it does not assume a low-matrix inverse. No exact ordinary additivity is asserted for m > 1. An abstract quotient-to-word identification, algebraic closure construction, identification with a third-party tensor library and the rest of the paper are not part of the certificate.

## 复验 · Reproduction

在 Linux x86-64 使用 CPython 3.12.16 和 [Lean 4.37.1 官方发行包](https://github.com/leanprover/lean4/releases/tag/v4.37.1)。将发行包的 bin 目录放在 PATH 首位，需要 lean、leanchecker、leanexport、nanoda_bin。只依赖 Std。核对 [SHA256SUMS](SHA256SUMS) 后在本目录运行；验证程序不是运行不可信代码的沙箱。

```sh
python3 -I -B verify.py
```

正常应退出 0，并与 [expected.txt](expected.txt) 一致。单独运行负例 `python3 -I -B verify.py --negative-fixture` 应退出 1，拒绝 0 = 1。详见 [声明及版本清单](manifest.json) 和 [验证程序](verify.py)。

Linux x86-64; use the official Lean 4.37.1 tools above and Python 3.12.16. Run offline from this directory. The runner checks file pins, compiles with warnings as errors, audits the named declarations, replays them and verifies their exports with the Lean kernel and Nanoda. Only propext, Classical.choice and Quot.sound are allowed. The separate negative control must fail. AI-assisted; not human peer-reviewed. This does not certify the mathematical hypotheses outside the named formal proofs.

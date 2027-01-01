# 有序词退化：从四标签表到任意字母数和块长

对应 [Hexagon 2612.13386v1](https://hexagonmath.org/2612.13386v1) 的 §4.1–4.3，尤其是 `thm:free` 的单因子构造。核对的是[源包](https://hexagonmath.org/src/2612.13386v1)里的 main.tex。本包补上[第四批验证](https://github.com/JA20261201/MATH/tree/dfb615a1335f6c4092634eb9e89aba01107c34de/publications/2027-01-02/verification/lean-04)中分开检查的步骤之间的推理。

## 现在证明到哪里

对任意字母数 b≥3，存在一张 q=b+1 行的表，**同一张表对每个正整数块长 a 都成立**。把输入写成 q 个连续块、每块 a 个标签。对任意输出标签 h，计算截断的有序词乘积；若它与指定拉伸词不同，该项为零。若相同，归一化后的指数非负，且**恰在所有输入标签都是 h 时为零**。这给出逐项计算所需的对角常数项，不需要预先指定单位出现在哪里。

[完整 Lean 文件](OrderedDegeneration.lean) · 共 72 个指定声明，含旧引理和辅助定义，不是 72 条独立主定理。

1. `WordEnlarge.seed_strict`、`WordEnlarge.all_sizes`：使用实际字母、逆表、权重和目标词。从这些数据推出扩张后的各类成本，构造任意大小的新表，不再把成本递推与实际字母的对应当作输入。
2. `WordEnlarge.Table.actual_word_exhaustive`：从任意产生指定词的合法输入反推插入单位的位置和标签。
3. `Stretch.split_blocks`、`Stretch.base_eq`、`Stretch.paid_eq`：从按原顺序去掉单位后的拼接等式推导单位总数和各块形状，再把实际支付的权重与基础日程对接。允许重复字母。
4. `Stretch.truncated_iff`、`Stretch.coefficient_certificate`、`Stretch.all_alphabets_and_stretches`：用实际截断乘法计算每个条目，证明指数与对角判据。最后一项量化所有 b≥3、a≥1 和合法输入。
5. `Stretch.regular_specialization`：`none` 表示零项，`some 0` 表示系数为一的常数项。证明转为自然数指数不丢信息，读取常数项得到对角阵列。

**边界。** 这是单个自由截断代数的稀疏系数证明。没有把 Laurent 线性映射、多项式环、Zariski 闭包、一般上界或多因子定理全部形式化，也不改变平台状态。

**Ordered-word degeneration.** Starting from the actual four-label seed, this file proves the all-size, all-stretch coefficient certificate for the single-factor construction. It derives the schedule from the input, computes the truncated basis product and the normalized exponent, then extracts the constant coefficient. A coefficient is represented as zero or one monomial with integer exponent. This is not a library-level formalization of multilinear restrictions, Laurent fields, geometric border subrank, or the whole article.

## 复验 · Reproduction

在 Linux x86-64 使用 CPython 3.12.16 和 [Lean 4.37.1 官方发行包](https://github.com/leanprover/lean4/releases/tag/v4.37.1)。将发行包的 bin 目录放在 PATH 首位，需要 lean、leanchecker、leanexport、nanoda_bin。只依赖 Std。核对 [SHA256SUMS](SHA256SUMS) 后在本目录运行；验证程序不是运行不可信代码的沙箱。

```sh
python3 -I -B verify.py
```

正常应退出 0，并与 [expected.txt](expected.txt) 一致。单独运行负例 `python3 -I -B verify.py --negative-fixture` 应退出 1，拒绝 0 = 1。详见 [声明及版本清单](manifest.json) 和 [验证程序](verify.py)。

Linux x86-64; use the official Lean 4.37.1 tools above and Python 3.12.16. Run offline from this directory. The runner checks file pins, compiles with warnings as errors, audits the named declarations, replays them and verifies their exports with the Lean kernel and Nanoda. Only propext, Classical.choice and Quot.sound are allowed. The separate negative control must fail. AI-assisted; not human peer-reviewed. This does not certify the mathematical hypotheses outside the named formal proofs.

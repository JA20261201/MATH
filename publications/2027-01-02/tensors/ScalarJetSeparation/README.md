# 混合标量的分离判据：少用一个位置为什么关键？

[英文手稿 · 6 页](ScalarJetSeparation.pdf) · [TeX](ScalarJetSeparation.tex) · [前稿：单坐标标量表的 Hall 判据](https://github.com/JA20261201/MATH/tree/f86906095948e36a1b2862254b88686d121bc41e/publications/2027-01-02/tensors/ScalarPatterns)

前稿要求每个非零标量只读一个标签。现在允许它读任意线性组合。问题是：能不能只看标量表，就判断给定的对角限制是否可以实现？

我们得到了一类表的充要判据，还给出了一个说明适用范围的反例。**能在全部位置上辨认一个标签，并不保证该分量只能负责 b 个标签。** 当每个标签的测试都可以少用一个命中位置时，容量上限才由这里的论证得到。这里比较的是两种判据的适用条件，不是说混合表本身排除了单坐标表。

## 判据怎么用

在任意域上取 m 个分量。每个分量是分裂局部结合代数，根基 J 满足 J 的 ab+1 次幂为零，J/J² 维数至多 b。考察 (b+1)a 个输入的有序乘法。

1. 如果一个标签的坐标泛函能由某位置的标量行线性组合出来，就算命中一次。这里要求每个标签恰好命中 a 次。
2. 对候选分量以外的每个分量，取其标量行在测试位置上的张量积，再加入任意替换其中一个位置所得的张量。若目标标签的坐标张量不在这些向量的张成空间中，就能做一阶分离。检验可归结为秩比较，但矩阵维数可能随位置数指数增长。
3. a≥3 时，每个标签须能在省去一个命中位置后仍通过检验；a=2 时，使用两个位置即可。通过后，检查每个选定分量在该标签全部命中位置是否都只读这个标签且权重非零，并检查每个分量是否至多分到 b 个标签。这两项是必要条件，在截断自由词代数上也充分。

反例覆盖任意域和所有 a,b≥3。一个主分量能让 b+1 个标签都通过不省位置的测试。其余分量逐项修正混合输入上的误差，又不破坏这些测试。这个构造可能需要很多辅助分量，**没有推翻普通子秩可加性**。文末另有二元域例子，说明只测试逐位置相乘的分离器会漏掉有效的线性分离器。

**English scope.** Under the paper’s tightness and deletion-separation hypotheses (full separation for a=2), purity and capacity characterize realization for truncated free words. The all-field construction for a,b≥3 invalidates a local capacity rule based on full tests alone. It does not exhibit superadditive ordinary subrank.

## 验证覆盖

- [Purity.lean](Purity.lean)：9 项声明。使用域上的有限加权求和，在给定原始逐元组等式和归一化分离条件后，推出标量行是目标坐标的非零倍数。
- [JetBudget.lean](JetBudget.lean)：9 项声明。按实际列表求和，在给定各项次数和位置分组后，证明哪些高阶项必然超限。
- [Words.lean](Words.lean)：5 项声明。对按分块坐标公式定义的词证明每块至多一处变化等距离结论，未形式化该公式与一般列表插入、删除操作的对应。
- [check_jets.py](check_jets.py) · [预期输出](jets-expected.txt)：二元域复验 128 个一阶替换、512 次公式比较和 80 个归一化乘积候选。两例实际截断乘法分别核对全部 1,024 和 16 个基输入元组。
- [check_boundary.py](check_boundary.py) · [预期输出](boundary-expected.txt)：b=3 时检查 a=3、5 的全部删除位置集合。a=3 时按适配基精确计算 880 个输出切片的稀疏残差，核对 6,752 个非零系数及对应修正项的支撑。没有逐项枚举原坐标中的全部输入，也没有把这些有限检查当成任意域证明。

这 23 项 Lean 声明不是手稿的端到端形式化。张量代数到这些假设的转换、完整移位、一般纠正构造仍依赖书面论证。AI 生成并经独立 AI 复核，未经人类同行评审。

```sh
python3 -I -B check_jets.py
python3 -I -B check_boundary.py
```

两个脚本分别附加 `--negative-fixture` 应退出 1。前者故意损坏分离器，输出 `FAIL: target normalization failed for label 0`；后者破坏相邻方向的消去条件，输出 `FAIL: near word did not vanish`。The finite checks and 23 selected Lean declarations are partial, not a complete formalization.

## 复验 · Reproduction

在 Linux x86-64 使用 CPython 3.12.16 和 [Lean 4.37.1 官方发行包](https://github.com/leanprover/lean4/releases/tag/v4.37.1)。将发行包的 bin 目录放在 PATH 首位，需要 lean、leanchecker、leanexport、nanoda_bin。只依赖 Std。核对 [SHA256SUMS](SHA256SUMS) 后在本目录运行；验证程序不是运行不可信代码的沙箱。

```sh
python3 -I -B verify.py
```

正常应退出 0，并与 [expected.txt](expected.txt) 一致。单独运行负例 `python3 -I -B verify.py --negative-fixture` 应退出 1，拒绝 0 = 1。详见 [声明及版本清单](manifest.json) 和 [验证程序](verify.py)。

Linux x86-64; use the official Lean 4.37.1 tools above and Python 3.12.16. Run offline from this directory. The runner checks file pins, compiles with warnings as errors, audits the named declarations, replays them and verifies their exports with the Lean kernel and Nanoda. Only propext, Classical.choice and Quot.sound are allowed. The separate negative control must fail. AI-assisted; not human peer-reviewed. This does not certify the mathematical hypotheses outside the named formal proofs.

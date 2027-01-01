# 集中分配样本：切空间维数上限增长时的精确公式

[英文手稿 · 7 页](ConcentratedSamples.pdf) · [TeX](ConcentratedSamples.tex) · [前稿：自适应补点](https://github.com/JA20261201/MATH/tree/204f8f403f8b40665579662806b0c77d17566337/publications/2027-01-02/tensors/AdaptivePadding) · [基础模型与轮换构造](https://github.com/JA20261201/MATH/tree/a4ac3b183c462652971b941b5f86af85feac9752/publications/2027-01-02/tensors/DisjointSamples)

**不再需要把输入位置数和切空间维数上限都固定下来。** 随着标签数 n 增长，只要切空间维数上限 b 与 n 的 2/3 次方之比趋于 0，最少样本数的同一个公式最终就对每个正整数 a 同时成立。例如可以取 b=⌊√n⌋，而 a 也可以随 n 改变。这里的“一致”指充分大的 n 的门槛不依赖于 a，域仍须有足够的互异节点。

## 问题和结论

在指定拉格朗日求值的有序乘法模型中，前 a 个输入位置的标量行固定，后 ab 个位置取值于根基。每个分裂局部因子的根基 J 满足 J 的 ab+1 次幂为零，J/J² 的维数至多 b。目标是以最少分量实现 n 个标签的对角限制。

当 n≥b，写 n=bq+c，0≤c<b。轮换分组给出的上界为

$$
U=a(n-1)+1+a(n-b)+\left\lceil\frac{ac(b-c)}n\right\rceil.
$$

- 定理 1.1：当 q≥2、1≤c<b，存在整数 ℓ 满足 1≤ℓ≤q−1、ℓ²≥c 和 q−1≥2ℓ+√(2c) 时，最少样本数恰为 U。
- 固定任意正数 κ 小于 1/(2+√2)²。对充分大的 q，上述结论覆盖 1≤c≤κq² 且 c<b 的整个区间。前稿的自适应补点条件只覆盖到 q 的线性量级。
- 推论 1.2：若 b=o(n^(2/3))，则 c/q² 趋于 0，而 c=0 的情形已经由基础模型解决。这给出开头的一致精确公式。

这不是所有参数下的通式。第 5 节利用更高余维的样本池给出两个条件性判据，没有证明总能满足它们，也未推广到一般普通子秩。

## 为什么集中分配会更好

样本充足时，挑选张成空间维数尽量大的子集。如果它仍未张成全空间，每个样本都不可删除。将若干次数阈值上的约束相加，并避免重复计算同一项损失，就能把这类子集的损失下界提高到 ℓ²。

余量不足时，不再平均分配样本。把仍可使用的样本集中给至少一半需要改进的位置，让这些位置拿到完整的样本组。剩余张量的次数限制迫使其中一些位置出现低次数的多项式向量。每个位置只计第一列带来的平方损失，累加后已足以证明下界。其余位置不需要各自达到同样的损失。

**English scope.** For prescribed Lagrange evaluation with enough distinct nodes, the rotating count is eventually exact for every a≥1 simultaneously when b=o(n^(2/3)). The proof combines a multi-threshold loss estimate with concentration on complete assignments. Higher-codimension criteria are conditional. No unrestricted subrank formula or priority claim is made.

## 验证范围

- [Fresh.lean](Fresh.lean)：7 项声明。对应引理 3.1 中未张成全空间的分支。从次数列表、损失分解与逐阈值不等式推出平方损失下界，证明不同阈值上额外列的总计费不会超出其损失。
- [Concentrate.lean](Concentrate.lean)：12 项声明。对应定理 1.1 的分配预算、截断平方的整数切线界和实际有限列表上的集中损失求和。与手稿一致，给定各位置的次数和损失关系，证明选中的位置已经贡献所需总损失。
- [check_concentration.py](check_concentration.py) · [预期输出](concentration-expected.txt)：对 22 个有限域多项式模独立行化简，其中包括 10 个显式取等构造。共检查 1,740 个子集，1,101 个子集中每个样本都不可删除，其中 83 个达到平方损失下界。另检验 3,536 组整数列表。

```sh
python3 -I -B check_concentration.py
```

加上 `--negative-fixture` 时应退出 1，报告 `designated exact-family sample set is not all essential`。The 19 formal declarations check selected implications, not the derivation from polynomial modules, the full selection procedure or the asymptotic theorem end to end. 有限复算不替代一般证明。AI 生成，独立 AI 复核，未经人类同行评审。

## 复验 · Reproduction

在 Linux x86-64 使用 CPython 3.12.16 和 [Lean 4.37.1 官方发行包](https://github.com/leanprover/lean4/releases/tag/v4.37.1)。将发行包的 bin 目录放在 PATH 首位，需要 lean、leanchecker、leanexport、nanoda_bin。只依赖 Std。核对 [SHA256SUMS](SHA256SUMS) 后在本目录运行；验证程序不是运行不可信代码的沙箱。

```sh
python3 -I -B verify.py
```

正常应退出 0，并与 [expected.txt](expected.txt) 一致。单独运行负例 `python3 -I -B verify.py --negative-fixture` 应退出 1，拒绝 0 = 1。详见 [声明及版本清单](manifest.json) 和 [验证程序](verify.py)。

Linux x86-64; use the official Lean 4.37.1 tools above and Python 3.12.16. Run offline from this directory. The runner checks file pins, compiles with warnings as errors, audits the named declarations, replays them and verifies their exports with the Lean kernel and Nanoda. Only propext, Classical.choice and Quot.sound are allowed. The separate negative control must fail. AI-assisted; not human peer-reviewed. This does not certify the mathematical hypotheses outside the named formal proofs.

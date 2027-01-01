# 指定求值模型：最少样本数的精确渐近式

[英文手稿 · 6 页](DisjointSamples.pdf) · [TeX](DisjointSamples.tex) · [前稿：插值构造与单字母刚性](https://github.com/JA20261201/MATH/tree/0f8ef0967bc9b56df1da428844c0427b7b608f9f/publications/2027-01-02/tensors/EvaluationRigidity)

**前稿只能把最优比例夹在黄金比例和 2 之间。这次证明了极限恰好是 2。** 还给出固定输入参数后，所有充分大的标签数对应的精确答案。这个比例是所需分量数与标量插值门槛的比值，不是程序加速比。

## 问题和结论

在有足够多互异节点的域上，考虑 k=(b+1)a 输入的有序乘法。目标是用 m 个分量实现 n 个标签的对角限制。前 a 个位置的标量行固定为拉格朗日求值，后 r=ab 个位置只有根基输入。每个分裂局部因子的根基满足 J 的 r+1 次幂为零，J/J² 维数至多 b。以下结论只针对这一指定模型。

设 K=a(n−1)+1，最少样本数记作 μ。当 n≤b 时，μ=K。当 n≥b 时，记 c 为 n 除以 b 的余数，B=K+a(n−b)，则

$$
 B+\mathbf 1_{c>0}\ \le\ \mu\ \le\ B+\left\lceil\frac{ac(b-c)}{n}\right\rceil .
$$

- 当 n≥ac(b−c) 时，两端相等。也就是说，能整除时是 B，不能整除时是 B+1。固定正整数 a、b，让 n 增长并保证节点足够，μ/K 趋向 2。
- 当 b 整除 n 时，还能刻画所有取等的最高次分量张量。每个根基输入位置都有一组全局多项式向量，样本处的子空间由同一组向量给出。这里分类的不是原始代数映射。
- 有些有限参数尚未确定。例如 a=4、b=3、n=7 时，本稿只得到 42≤μ≤43。没有把这个模型的结果推广到一般普通子秩。

## 关键思路

若把同一个样本同时交给多个输入位置计算秩损失，就可能重复计数。证明把样本分给不同位置，每个样本至多使用一次。各位置的约束于是可以合并，且不会在同一个点重复引入分母。对低次数列逐层计数，再把各位置的结果相加，得到新的下界。

构造方向不再沿用同一套分组。各个位置轮换分组，让需要较高插值次数的大组负担尽量均匀地分布在各个标签上。输出读取各位置依次指定的词，因此允许不同位置使用不同字母。

**English scope.** For the prescribed Lagrange table, the minimum sample count divided by K tends to two at fixed a,b, and an exact eventual formula holds. In the divisible case the paper classifies all optimal top tensors by polynomial frames. The proof assigns disjoint sample constraints to different input modes. Some finite cases remain open. No general subrank formula or priority claim is made.

## 验证范围

- [Sharp.lean](Sharp.lean)：22 项声明。给定多项式模提供的次数前缀界、各目标的次数预算以及平衡分配，证明截断求和、跨位置计数和整数下界，包括不能整除时的严格性。最终声明为 `Sharp.under_balanced_split`。
- [Equality.lean](Equality.lean)：8 项声明，证明取等时的逐项饱和、首批次数的确定和额外低次数列的排除，需给定手稿中对应的数值条件。
- [check_modules.py](check_modules.py) · [预期输出](modules-expected.txt)：用有限域线性方程组核对 1,232 个受约束多项式模，包含非坐标子空间。首行反例针对未截断的过强猜测，不是手稿定理的反例。
- [check_rotations.py](check_rotations.py) · [预期输出](rotations-expected.txt)：11 个有限域构造，19,970 次实际乘法输出检查，另有 2,044 组参数的整数预算检验。含 n=1 的边界自检。
- [check_frames.py](check_frames.py) · [预期输出](frames-expected.txt)：14 组稠密多项式框架，25,955 次输出检查，3,622 个样本子集的线性方程组独立复算。

这 30 项 Lean 声明不包括从代数到多项式模型、在互异点施加约束、饱和子模的次数推导、一般构造和框架拼接的完整形式化。三个有限检验程序也不能替代一般证明。AI 生成，独立 AI 复核，未经人类同行评审。

```sh
python3 -I -B check_modules.py
python3 -I -B check_rotations.py
python3 -I -B check_frames.py
```

各脚本分别附加 `--negative-fixture` 时应退出 1，依次报告 `sample rank constraint violated`、`rotation exceeds big-group quota`、`frame target identity failed`。The 30 formal declarations verify selected implications under explicit hypotheses. The three finite replays are supplementary checks.

## 复验 · Reproduction

在 Linux x86-64 使用 CPython 3.12.16 和 [Lean 4.37.1 官方发行包](https://github.com/leanprover/lean4/releases/tag/v4.37.1)。将发行包的 bin 目录放在 PATH 首位，需要 lean、leanchecker、leanexport、nanoda_bin。只依赖 Std。核对 [SHA256SUMS](SHA256SUMS) 后在本目录运行；验证程序不是运行不可信代码的沙箱。

```sh
python3 -I -B verify.py
```

正常应退出 0，并与 [expected.txt](expected.txt) 一致。单独运行负例 `python3 -I -B verify.py --negative-fixture` 应退出 1，拒绝 0 = 1。详见 [声明及版本清单](manifest.json) 和 [验证程序](verify.py)。

Linux x86-64; use the official Lean 4.37.1 tools above and Python 3.12.16. Run offline from this directory. The runner checks file pins, compiles with warnings as errors, audits the named declarations, replays them and verifies their exports with the Lean kernel and Nanoda. Only propext, Classical.choice and Quot.sound are allowed. The separate negative control must fail. AI-assisted; not human peer-reviewed. This does not certify the mathematical hypotheses outside the named formal proofs.

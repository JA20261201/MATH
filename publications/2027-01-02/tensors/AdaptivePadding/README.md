# 自适应补点与指定求值模型的最优长度

[英文手稿 · 6 页](AdaptivePadding.pdf) · [TeX](AdaptivePadding.tex) · [互不重叠的样本约束](https://github.com/JA20261201/MATH/tree/a4ac3b183c462652971b941b5f86af85feac9752/publications/2027-01-02/tensors/DisjointSamples) · [前稿：用集合交集排除取等](https://github.com/JA20261201/MATH/tree/8f33223076bace9346aa2f806293d70965103524/publications/2027-01-02/tensors/ObstructingEquality)

前稿证明，挑选合适的样本能让多个输入位置的局部估计各损失至少 1。**如果标签数除以切空间维数上限的余数是 c，能否把每个位置的损失提高到 c？** 这次给出一段参数范围内的肯定答案。在这段范围里，已知的轮换分组构造就是最优构造。

## 精确范围

仍在指定拉格朗日求值模型中。前 a 个输入位置的标量行固定，后 r=ab 个位置取值于根基。各分裂局部因子满足 J 的 r+1 次幂为零，J/J² 维数至多 b。目标与样本节点两两不同，域中有足够的点。

写 n=bq+c，q≥3、1≤c<b。若有整数 ℓ 满足 c≤ℓ≤q−c 且 ℓ²≥q+ℓ，则对任意正整数 a，最少样本数为

$$
\mu=a(n-1)+1+a(n-b)+\left\lceil\frac{ac(b-c)}n\right\rceil.
$$

这包括 q≥6 且 c≤⌊q/2⌋ 的所有非零余数，以及 (q,c)=(5,1)、(5,2)、(4,1)，都要求 c<b。例如 a=100、b=5、n=32 时，前稿给出 5814 至 5820；现在确定为 5820。本稿未确定所有余数的最优值，也不是一般普通子秩公式。

## 怎么挑样本

先找最大的一个样本集合，使它在某个位置仍然无法张成整个空间。沿这个位置消去该集合的贡献，用剩余多项式的次数限制其他位置的总开销。给每个需要改进的位置先分 q 个样本。如果它们的秩已经足够低，就不必再挑选；否则再补 ℓ 个点，使张成空间的维数尽量大。

若补完后仍未张成全空间，每个新点都不可删除，否则可以换进一个使维数上升的点。这就把“选样”转化成可核算的维数损失。关键在于，只给确实有需要的位置补点，剩余次数预算才够用。

**English scope.** In the prescribed Lagrange model with sufficiently many nodes, a maximal proper pool yields a residual tensor. Its degree pays for extensions of selected seeds only. Seed rank and essential-sample inequalities force a loss of at least c on each odd assignment in Theorem 1.1. This is a partial range, not a claim of priority or unrestricted subrank.

## 验证范围

- [SeedRank.lean](SeedRank.lean)，4 项声明。对应引理 3.1，给定投影秩估计、精确损失分解与阈值松弛量界，按次数列表验证逐列损失与总和，推出 δ≥bq−R。
- [Essential.lean](Essential.lean)，3 项声明。对应引理 3.2，给定张成维数、前缀与插值不等式及损失分解，证明不可删除样本的维数贡献总和不超过 δ。
- [Adaptive.lean](Adaptive.lean)，15 项声明。对应定理 1.1，验证实际列表的筛选计数、剩余预算、条件性总损失估计，以及在 A+m=2qr 分支由该估计得到整数上取整下界。多项式模、残余张量、几何选点及上界构造仍依靠书面论证。
- [check_adaptive.py](check_adaptive.py) · [预期输出](adaptive-expected.txt)：在有限域上对 23 个受约束的多项式模直接解线性方程，复算 2,548 项种子秩界、10,720 项子集维数上界和 277 项不可删除样本损失界。另对三组补点问题枚举并检查全部 139 个最优选择。

```sh
python3 -I -B check_adaptive.py
```

加上 `--negative-fixture` 应退出 1 并报告 `rank-drop loss 3, not zero`。The 22 formal declarations verify numerical implications with explicit hypotheses. The finite replay does not prove the general theorem. AI 生成，独立 AI 复核，未经人类同行评审。

## 复验 · Reproduction

在 Linux x86-64 使用 CPython 3.12.16 和 [Lean 4.37.1 官方发行包](https://github.com/leanprover/lean4/releases/tag/v4.37.1)。将发行包的 bin 目录放在 PATH 首位，需要 lean、leanchecker、leanexport、nanoda_bin。只依赖 Std。核对 [SHA256SUMS](SHA256SUMS) 后在本目录运行；验证程序不是运行不可信代码的沙箱。

```sh
python3 -I -B verify.py
```

正常应退出 0，并与 [expected.txt](expected.txt) 一致。单独运行负例 `python3 -I -B verify.py --negative-fixture` 应退出 1，拒绝 0 = 1。详见 [声明及版本清单](manifest.json) 和 [验证程序](verify.py)。

Linux x86-64; use the official Lean 4.37.1 tools above and Python 3.12.16. Run offline from this directory. The runner checks file pins, compiles with warnings as errors, audits the named declarations, replays them and verifies their exports with the Lean kernel and Nanoda. Only propext, Classical.choice and Quot.sound are allowed. The separate negative control must fail. AI-assisted; not human peer-reviewed. This does not certify the mathematical hypotheses outside the named formal proofs.

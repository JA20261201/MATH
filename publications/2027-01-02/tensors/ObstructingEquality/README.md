# 用集合交集排除指定求值模型的局部取等

[英文手稿 · 4 页](ObstructingEquality.pdf) · [TeX](ObstructingEquality.tex) · [前稿：互不重叠的样本约束](https://github.com/JA20261201/MATH/tree/a4ac3b183c462652971b941b5f86af85feac9752/publications/2027-01-02/tensors/DisjointSamples)

前稿用不同的样本约束不同的输入位置。这一篇进一步问：**如果能自由挑选分给各位置的样本，能不能迫使多个位置同时无法取等？** 答案是能。由此得到一整个余数类的最优长度，特别是 b≤3 时不再有未定的标签数。

## 结论

设 a、b 为正整数，n≥2。仍在前稿的指定拉格朗日求值模型中：前 a 个输入位置的标量行固定，后 r=ab 个位置取值于根基，各局部因子满足 J 的 r+1 次幂为零、J/J² 维数至多 b。目标点与样本点须两两不同，域中须有足够的点。记 μ 为实现 n 个对角标签所需的最少样本数，K=a(n−1)+1。当 n≥b，写 n=bq+c，0≤c<b，令

$$
 U=K+a(n-b)+\left\lceil\frac{ac(b-c)}{n}\right\rceil.
$$

- 当 n=bq+1 且 b,q≥2 时，μ=U，对任意 a 成立。例如 a=4、b=3、n=7，前稿只能给出 42 至 43，本稿确定为 43。
- 合并前稿，b≤3 时：n≤b 取 K；b<n<2b 取 ⌈nK/b⌉ 和 U 的较小者；n≥2b 取 U。
- 更一般地，若 a,q≥2、1≤c<b，且能用 m<2qr 个样本实现，令 A=2qr−m，则 nK+(bq+1)A≤brq(q+1)。当 c>1 时这条不等式未必给出最优下界。

## 为什么能排除取等

一个输入位置拿到 2q−1 个样本时，如果局部估计取等，任意 q 个样本的子空间之和都必须恰好由 bq 条坐标轴张成。在足够大、合起来张成全空间的样本池里，固定 q−2 个样本作锚点。若任意选择都满足上述要求，就会得到太多两两交集大小相同的集合，违反经典的非均匀 Fisher 不等式。实数只用于这些集合的指示向量，不限制原域的特征。

**English scope.** In the prescribed Lagrange model, the rotating bound is sharp for n=bq+1 with b,q≥2. Together with previous results this determines all lengths for b≤3. A disjoint allocation of forbidden subsets forces simultaneous losses via the classical nonuniform Fisher argument. No unrestricted subrank formula or priority claim is made.

## 验证范围

- [Fisher.lean](Fisher.lean)：15 项声明。从集合大小和两两交集计数推出指示向量的整数线性关系只能为零。未形式化由独立性得出的维数上界。
- [Slack.lean](Slack.lean)：4 项声明。给定总损失不等式，验证自然数减法、余数为 1 时的整理；另从前稿下界和参数关系推出 qA≤K。未形式化多项式模估计、贪心选取和整个最优性定理。
- [check_obstructions.py](check_obstructions.py) · [预期输出](obstructions-expected.txt)：有限域行化简检查 120 个多项式模，16 个零损失例对应 104 次子集检查。5,005 个坐标样本池中有 2,965 个张成全空间，180 个固定种子的随机样本池中有 148 个张成全空间；所有张成的池都找到违背局部取等要求的子集。另核对 2,016 组整数参数。

```sh
python3 -I -B check_obstructions.py
```

加上 `--negative-fixture` 应退出 1，报告 `rank-drop frame has loss 4, not zero`。The 19 formal declarations cover integer indicator independence and selected arithmetic implications. Finite replays do not replace general proofs. AI 生成，独立 AI 复核，未经人类同行评审。

## 复验 · Reproduction

在 Linux x86-64 使用 CPython 3.12.16 和 [Lean 4.37.1 官方发行包](https://github.com/leanprover/lean4/releases/tag/v4.37.1)。将发行包的 bin 目录放在 PATH 首位，需要 lean、leanchecker、leanexport、nanoda_bin。只依赖 Std。核对 [SHA256SUMS](SHA256SUMS) 后在本目录运行；验证程序不是运行不可信代码的沙箱。

```sh
python3 -I -B verify.py
```

正常应退出 0，并与 [expected.txt](expected.txt) 一致。单独运行负例 `python3 -I -B verify.py --negative-fixture` 应退出 1，拒绝 0 = 1。详见 [声明及版本清单](manifest.json) 和 [验证程序](verify.py)。

Linux x86-64; use the official Lean 4.37.1 tools above and Python 3.12.16. Run offline from this directory. The runner checks file pins, compiles with warnings as errors, audits the named declarations, replays them and verifies their exports with the Lean kernel and Nanoda. Only propext, Classical.choice and Quot.sound are allowed. The separate negative control must fail. AI-assisted; not human peer-reviewed. This does not certify the mathematical hypotheses outside the named formal proofs.

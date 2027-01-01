# 两份截断自由词乘法的普通子秩可加性

[英文手稿 · 4 页](ScalarOwners.pdf) · [TeX](ScalarOwners.tex) · [前稿：线性缺口](https://github.com/JA20261201/MATH/tree/d4561b3e420a0ace864fb01fc84be56755b969a6/publications/2027-01-02/tensors/MovingUnits) · [单份结论](https://hexagonmath.org/2612.13386v1)

对任意域、每个 b ≥ 3 和 a ≥ 1，取 b 个字母，保留长度不超过 ab 的词。记 U 为这个自由结合代数的有序 (b+1)a 输入乘法张量。**两份一起用，普通子秩仍然恰好是 2b。** 前稿需要 b > a+2，这里不再限制 a。这里的“两份”指直和，不是张量平方。

一般结论：设 m,b ≥ 2，且 (m−1)b ≥ 3。对 m 个分裂局部代数的直积，若每个根基 J 满足 J 的 ab+1 次幂为零、J/J² 维数至多 b，则同样输入数下普通子秩至多 m(b+1)−2。**没有证明任意份数都可加**，没有覆盖 b=m=2。份数较多时，前稿的线性界仍可能更强。

证明的关键是一次只改变一个输入位置。若每次都必须有一个分量获得足够多的非零标量，而可用的标量总数又不足以让两个分量交接，这个分量就始终不变。由此找出任何选法都无法避开的标量位置，再用有序移位和例外计数排除只差一个维度的情形。

**English scope.** For truncated free words with b ≥ 3, ordinary subrank is additive for two copies over any field, uniformly in a. For products of split local factors under the stated radical bounds and b,m ≥ 2 with (m−1)b ≥ 3, the deficit from m(b+1) is at least two. No general many-copy additivity or priority claim is made.

## 验证覆盖

- [Concentration.lean](Concentration.lean)：5 项指定声明。给定选择图连通、每次编辑的变化范围、标量总量上限、每次至少有一个大分量，以及各自达到强制数的选择，证明固定分量及其强制数下界。
- [Deficit.lean](Deficit.lean)：4 项指定声明。对 a ≥ 2，从文中例外预算和移动计数等假设推出矛盾，含两个参数分支。
- [check_owners.py](check_owners.py) · [预期输出](owners-expected.txt)：标准库穷举 1,934 个二元域矩阵与标签组合、2,440 次稀疏避列、12,011 个双分量支撑判据案例和 558,589 个有限路径案例。路径测试限制了长度、集合数量及零列数，不是一般性证明。

Lean 没有形式化从一般代数到计数假设的全部过程、实际的非交换移位、满组维数论证、零列排除或 a=1 与前稿的衔接。AI 生成，经过独立 AI 核查，未经人类同行评审。

```sh
python3 -I -B check_owners.py
```

负例 `python3 -I -B check_owners.py --negative-fixture` 应退出 1，出现 `negative fixture rejected: 2a-1 support`。它说明把抽象支撑上界放宽为 2a−1 后，固定分量的结论可能失效，并非张量定理的反例。The finite checks and nine Lean declarations are partial. The general tensor argument remains a written proof.

## 复验 · Reproduction

在 Linux x86-64 使用 CPython 3.12.16 和 [Lean 4.37.1 官方发行包](https://github.com/leanprover/lean4/releases/tag/v4.37.1)。将发行包的 bin 目录放在 PATH 首位，需要 lean、leanchecker、leanexport、nanoda_bin。只依赖 Std。核对 [SHA256SUMS](SHA256SUMS) 后在本目录运行；验证程序不是运行不可信代码的沙箱。

```sh
python3 -I -B verify.py
```

正常应退出 0，并与 [expected.txt](expected.txt) 一致。单独运行负例 `python3 -I -B verify.py --negative-fixture` 应退出 1，拒绝 0 = 1。详见 [声明及版本清单](manifest.json) 和 [验证程序](verify.py)。

Linux x86-64; use the official Lean 4.37.1 tools above and Python 3.12.16. Run offline from this directory. The runner checks file pins, compiles with warnings as errors, audits the named declarations, replays them and verifies their exports with the Lean kernel and Nanoda. Only propext, Classical.choice and Quot.sound are allowed. The separate negative control must fail. AI-assisted; not human peer-reviewed. This does not certify the mathematical hypotheses outside the named formal proofs.

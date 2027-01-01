# 有序乘法的统一缺口

[英文手稿 · 4 页](UniformDeficit.pdf) · [TeX](UniformDeficit.tex) · [前稿：固定参数下的线性缺口](https://github.com/JA20261201/MATH/tree/d4561b3e420a0ace864fb01fc84be56755b969a6/publications/2027-01-02/tensors/MovingUnits) · [前稿：两份可加性](https://github.com/JA20261201/MATH/tree/0e951480d6379cd551da498ea52e513d55dad671/publications/2027-01-02/tensors/ScalarOwners)

**输入数量和分量数量同时增加时，平均每份仍至少有 1/6 的缺口。** 这个数是普通子秩的绝对差值下界，不是百分比，也未证明最优。

设 a、b、m 为正整数，任意域上取 m 个分裂局部结合代数的直积，每个根基 J 满足 J 的 ab+1 次幂为零，J/J² 维数至多 b。对 (b+1)a 输入的有序乘法，令 d=m(b+1)−普通子秩。则

$$
m\le 6d,\qquad
m\le \left(1+\frac{1}{b+1}+\frac{2a}{a-3}\right)d\quad(a\ge 6).
$$

对截断至长度 ab 的自由词代数，b≥3 时每份几何边界子秩是 b+1。因此即使 a 随直和份数 m 变化，普通子秩除以 m 也不能逼近这一基准。这里不是张量幂，也不是任意份数的可加性证明。

前稿的界在固定 b、不断增大 a 时会趋弱。这次先压缩相关性过高的标量列，再用 Rado 独立代表定理同时安排多个分量在哪些位置取零。同一处秩损失无需对每个标签重复计费。a≤5 的分支直接使用前稿。

**English scope.** The ordinary subrank deficit for ordered multiplication of split local products is at least m/6, uniformly in the slot scale and tangent bound. The proof uses dense-column contraction and simultaneous cancellation via independent representatives. The direct-sum comparison uses the earlier geometric result for truncated free words. No general additivity or priority claim.

## 验证覆盖

- [Quotas.lean](Quotas.lean)：8 项声明。给定秩损失和密度假设，证明半秩界、列表求和、单分量和多分量的配额不等式及两种预留位置计数。
- [Budget.lean](Budget.lean)：4 项声明。从明确的秩和例外预算、已给定的分量计数及前稿数值界推出统一界 m≤6d 等算术结论。
- [check_quotas.py](check_quotas.py) · [预期输出](quotas-expected.txt)：标准库穷举 5,050 组小型二元域列向量，检查收缩次序、商空间和 673,798 次多分量半秩界。用独立的动态规划检验 8,344 个配额案例（含固定种子样本），其中 654 个适用单分量简化条件。

这 12 项 Lean 声明不是一般张量定理的端到端形式化。Rado 定理的应用、代数到秩条件的推导、满组的移位及其合并计数依赖书面证明。有限检验不能替代一般证明。AI 生成并经独立 AI 复核，未经人类同行评审。

```sh
python3 -I -B check_quotas.py
```

负例 `python3 -I -B check_quotas.py --negative-fixture` 应退出 1，出现 `negative fixture rejected: singleton quotas alone`，说明去掉秩条件后单独检查每个分量并不充分。The twelve Lean declarations and the finite tests are partial; neither is a formal proof of the full tensor argument.

## 复验 · Reproduction

在 Linux x86-64 使用 CPython 3.12.16 和 [Lean 4.37.1 官方发行包](https://github.com/leanprover/lean4/releases/tag/v4.37.1)。将发行包的 bin 目录放在 PATH 首位，需要 lean、leanchecker、leanexport、nanoda_bin。只依赖 Std。核对 [SHA256SUMS](SHA256SUMS) 后在本目录运行；验证程序不是运行不可信代码的沙箱。

```sh
python3 -I -B verify.py
```

正常应退出 0，并与 [expected.txt](expected.txt) 一致。单独运行负例 `python3 -I -B verify.py --negative-fixture` 应退出 1，拒绝 0 = 1。详见 [声明及版本清单](manifest.json) 和 [验证程序](verify.py)。

Linux x86-64; use the official Lean 4.37.1 tools above and Python 3.12.16. Run offline from this directory. The runner checks file pins, compiles with warnings as errors, audits the named declarations, replays them and verifies their exports with the Lean kernel and Nanoda. Only propext, Classical.choice and Quot.sound are allowed. The separate negative control must fail. AI-assisted; not human peer-reviewed. This does not certify the mathematical hypotheses outside the named formal proofs.

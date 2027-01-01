# 给定标量表时，对角限制何时存在？

[英文手稿 · 4 页](ScalarPatterns.pdf) · [TeX](ScalarPatterns.tex) · [前稿：统一缺口](https://github.com/JA20261201/MATH/tree/cd17230a40fa1e225ede38d8c96fa644b24ed966/publications/2027-01-02/tensors/UniformDeficit)

答案是一个**容量匹配判据**。设有 m 个分量，每个分量有 b 个名额。每个标签指定 a 个输入位置；一个分量只有在这 a 个位置都读到该标签时，才有资格接收它。对任意一批标签，至少要有足够多的合格分量，总名额不能少于标签数。

例如 b=2 时，如果三个标签都只能交给同一分量，即使整个系统还有很多空位，也不可能实现这张表。反过来，只要所有子集都通过检查，就能在截断自由词代数上保留表中每个指定权重并实现对角限制。

## 精确范围

- 任意域；a、b、m 均为正整数。考虑 (b+1)a 输入的有序乘法。标量表的每个单元要么为零，要么是单个标签坐标的非零倍数。每个标签只允许在指定的 a 个位置出现。不同标签的位置可重叠，分量可只读到某个标签的部分位置。
- 对满足 J 的 ab+1 次幂为零、J/J² 维数至多 b 的分裂局部结合代数，判据是必要条件。对 b 字母、截断至长度 ab 的自由结合代数，判据还充分。这个模型内 m 份的最大宽度恰为 mb。
- **没有证明一般普通子秩可加性。** 同一标量混合多个标签，或一个标签跨越多于 a 个位置，均不在此分类中。Hall 匹配定理是经典工具，这里要证明的是给定代数问题为何受这个条件约束。

必要性证明每轮删去一个分量和 b 个标签。若某位置的一阶映射秩不够，删去标签后，该位置在剩余输入上的一阶像为零。若处处满秩，就能把整个有序根基类列表转移到另一组测试上。全过程同时限制输入坐标并投影输出，无需假设各分量在所有混合输入上都消失。

**English scope.** For prescribed single-coordinate scalar rows with an allowed set of a slots per label, arbitrary partial overlaps are allowed. Capacitated Hall is necessary for the specified split local factors and sufficient for truncated free words. This classifies the prescribed patterns, not unrestricted subrank. Neither priority nor human peer review is claimed.

## 验证覆盖

- [Leaf.lean](Leaf.lean)：3 项声明，从关联计数恒等式和度数界推出可删除分量的存在，检查删除后仍超出容量。
- [Extraction.lean](Extraction.lean)：4 项声明，证明在给定单位置符号规则下，按顺序相乘得到指定长度纯词当且仅当所有输入均为目标标签。符号模型不含域上的权重归一化。
- [check_patterns.py](check_patterns.py) · [预期输出](patterns-expected.txt)：标准库穷举四种小规模下的 6,820 张无权表，其中 5,112 张含部分出现。对照子集判据与独立的分配枚举，全部 648 张可行表均通过二元域上实际截断非交换乘法的基输入测试。另检查 128 个固定种子的带权构造，覆盖 F₂、F₃、F₅、F₇。

未把 Hall 定理的应用、一阶空间秩论证、整列转移和完整归纳在 Lean 中端到端验证。程序没有对不可匹配表穷尽一切可能的代数实现；一般必要性由书面证明给出。AI 生成并经独立 AI 复核，未经人类同行评审。

```sh
python3 -I -B check_patterns.py
```

负例 `python3 -I -B check_patterns.py --negative-fixture` 故意使用错误归一化，应退出 1 并输出 `FAIL: diagonal identity failed at input (0, 0), output 0`。The seven Lean declarations and the finite replay cover selected steps, not the entire proof.

## 复验 · Reproduction

在 Linux x86-64 使用 CPython 3.12.16 和 [Lean 4.37.1 官方发行包](https://github.com/leanprover/lean4/releases/tag/v4.37.1)。将发行包的 bin 目录放在 PATH 首位，需要 lean、leanchecker、leanexport、nanoda_bin。只依赖 Std。核对 [SHA256SUMS](SHA256SUMS) 后在本目录运行；验证程序不是运行不可信代码的沙箱。

```sh
python3 -I -B verify.py
```

正常应退出 0，并与 [expected.txt](expected.txt) 一致。单独运行负例 `python3 -I -B verify.py --negative-fixture` 应退出 1，拒绝 0 = 1。详见 [声明及版本清单](manifest.json) 和 [验证程序](verify.py)。

Linux x86-64; use the official Lean 4.37.1 tools above and Python 3.12.16. Run offline from this directory. The runner checks file pins, compiles with warnings as errors, audits the named declarations, replays them and verifies their exports with the Lean kernel and Nanoda. Only propext, Classical.choice and Quot.sound are allowed. The separate negative control must fail. AI-assisted; not human peer-reviewed. This does not certify the mathematical hypotheses outside the named formal proofs.

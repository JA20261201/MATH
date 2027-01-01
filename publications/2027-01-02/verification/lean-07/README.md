# 任意多个相同因子的有序词乘法：几何下界

[Lean 源文件](ProductWords.lean) · [论文](https://hexagonmath.org/2612.13386v1) · [原版源包](https://hexagonmath.org/src/2612.13386v1) · [单因子证明](https://github.com/JA20261201/MATH/tree/caa106afe71103a35d86411738452bf1548b466b/publications/2027-01-02/verification/lean-06)

**入口：`MultiMap.direct_sum_lower`（第 3324 行）。** 设 b ≥ 3、a ≥ 1、q = b+1。每个分量都是 b 个字母的自由结合代数，长度超过 ba 的词一律截为零。取 m ≥ 1 个相同分量的直积。对任意无限域，qa 个输入的有序乘法张量的一般矩阵限制，在消失多项式定义的闭包中包含宽度 mq 的单位对角张量。

本版落实了论文 `thm:free` 的多因子几何边界子秩**下界**。核心不是把单因子结论乘以 m，而是证明限制矩阵合法，且将单因子闭包中的点同时复制到各块不会丢失闭包性质。

## 核查路线

1. 前 3083 行与第六批 `WordClosure.lean` 字节相同。它处理种子表、扩张、伸长、截断词乘法、所有合法源词上的逐槽矩阵求和及单因子闭包。
2. `ProductCell` 将每个目标标签拆为分量和分量内编号。全部 qa 个输入都带独立分量标号，输出亦然。`term` 固定源分量做一次完整的词基收缩，`actual` 对每个源分量恰求和一次。这是直积乘法的坐标式：不同分量的源基向量相乘为零。一般矩阵的源、目标分量可不同，矩阵行可随输入位置变化。
3. 只有在构造见证时才施加分块限制。`gated_contract` 证明只要有一个分量不匹配，整项就是零；`term_gate` 核实所有标签都被读取；`actual_lift` 证明同一组矩阵复制到各块给出精确的分块嵌入。
4. `pull_value` 将任意多项式中的每个坐标替换为原坐标或零，证明代入前后取值相同。`lift_closure` 因而适用于单因子闭包中的任意点，无需另假设曲线选择或多组参数的相容性。`lift_delta` 核对嵌入后的对角张量。

全文件 3340 行，指定声明 138 项（沿用 123 项，新增 15 项）。底层使用 Lean.Grind.Field 与 InfinitePoints；有限基域的几何含义是在无限的代数闭包上使用定理，未在此构造代数闭包。没有证明上界、普通子秩、异质分量结论或整篇论文；没有更改平台记录。

**English scope.** For every infinite field, b ≥ 3, a ≥ 1 and m identical factors, the width-m(b+1) diagonal belongs to the vanishing-polynomial closure of the full coordinate restriction image of the ordered multiplication tensor with (b+1)a inputs and truncation degree ba. Arbitrary input and output matrices are allowed to mix components. The block witness and the polynomial pullback are proved. This is the product lower bound in coordinates, not the equality, ordinary subrank, a claim about heterogeneous factors, or a construction of algebraic closures.

## 复验 · Reproduction

在 Linux x86-64 使用 CPython 3.12.16 和 [Lean 4.37.1 官方发行包](https://github.com/leanprover/lean4/releases/tag/v4.37.1)。将发行包的 bin 目录放在 PATH 首位，需要 lean、leanchecker、leanexport、nanoda_bin。只依赖 Std。核对 [SHA256SUMS](SHA256SUMS) 后在本目录运行；验证程序不是运行不可信代码的沙箱。

```sh
python3 -I -B verify.py
```

正常应退出 0，并与 [expected.txt](expected.txt) 一致。单独运行负例 `python3 -I -B verify.py --negative-fixture` 应退出 1，拒绝 0 = 1。详见 [声明及版本清单](manifest.json) 和 [验证程序](verify.py)。

Linux x86-64; use the official Lean 4.37.1 tools above and Python 3.12.16. Run offline from this directory. The runner checks file pins, compiles with warnings as errors, audits the named declarations, replays them and verifies their exports with the Lean kernel and Nanoda. Only propext, Classical.choice and Quot.sound are allowed. The separate negative control must fail. AI-assisted; not human peer-reviewed. This does not certify the mathematical hypotheses outside the named formal proofs.

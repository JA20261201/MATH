# 用分支树计算反身模包含的余长度

**Normalized colengths of reflexive inclusions on stable blowup trees** · [论文 PDF](ReflexiveColengthTrees.pdf) · [TeX](ReflexiveColengthTrees.tex)

给定一个反身模包含，同时记录两种数据：取正规化之前的商长度，以及正规化后每条分支上分别剩下多少长度。论文证明，在极大理想逐层稳定的条件下，整组可实现数据恰由树上每个节点的两类基本操作相加得到。允许改变秩，不是固定秩的分类。

在每条分支的参数阶数都为一时，最小成本还能反推出哪些叶子原本属于同一个分支簇，但不能恢复重复出现的层数。相关背景见[前一篇识别定理](https://github.com/JA20261201/MATH/blob/4e0faf2fdf4d672421894b0fa1c34613a00da02d/publications/2027-01-01/geometry/RecognizingCommonJets.pdf)。

AI 辅助研究稿，已做独立 AI 数学检查，未经人类同行评议。以下两条验算途径彼此独立，**均不声称形式化了全文**。

## Lean：任意有限深度的数值归纳

| 证明对象 | 复核范围 |
| --- | --- |
| [TreeElimination.lean](TreeElimination.lean) · 定理 1.1、式 (2) | 以非负差额编码 n−f，验证正负两种成本修正，再由固定树上的局部约化、见证与直和规律，推出可实现数据等于全部生成元的加法闭包。另构造满足这些规律的数值模型。 |
| [TreeCosts.lean](TreeCosts.lean) · 定理 4.1 | 在任意有限深度及非空有限分支数下证明贪心方案可行且成本最小，加入非负中性成本不能改进结果，并验证整个根簇的严格次可加性。 |

Lean 的条件定理并未构造实际局部环和格，也未证明其分解、赋值公式及全局下降。叶子情形用 DVR 的长度公式产生数值证书，证书中的计数不必等于两端自由模的真实秩。没有形式化非簇方向的全部重建论证或第 5 节的检测界。

从本目录运行，需 Python 3.10+ 及 [Lean 4.37.1](https://github.com/leanprover/lean4/releases/tag/v4.37.1) 官方 Linux 发行包。将同一发行包的 bin 目录放在 PATH 首位，须能找到 lean、leanchecker、leanexport 和 nanoda_bin。

```sh
python3 -I -B verify.py
```

[清单](manifest.json) 固定论文源码和 Lean 声明版本；[预期输出](expected.txt) 列出两个模块的 24 项声明，含辅助引理。Lean 内核与 Nanoda 分别核对导出内容，仅允许 propext、Classical.choice、Quot.sound。单独运行 `python3 -I -B verify.py --negative-fixture` 应以状态码 1 拒绝 0 = 1。

## Python：直接枚举有限窗口中的秩一格

无需 Lean，Python 标准库即可运行。实测 CPython 3.12.16。

```sh
python3 -I -B check_lattices.py
```

[代码](check_lattices.py)在二元域上枚举三个分裂模型中固定截断窗口内的子模。通过 Laurent 窗口中的两次对偶运算检验反身性，再计算嵌套对的实际商长度和分支长度。

| 模型 | 子模 | 反身模 | 嵌套反身对 |
| --- | ---: | ---: | ---: |
| 三叶、深度不同 | 93 | 43 | 382 |
| 四叶、两个簇 | 951 | 173 | 3,517 |
| 三叶、三层 | 346 | 144 | 2,736 |

共 6,635 对，其中观测到的每一项都落在预测半群内，并为各模型的每种生成元找到了见证。**这里允许用直和构造更高秩的见证**；不应把有限窗口内没有观察到某项解释为一般情形下不存在。[预期输出](expected-lattices.txt) 记录逐项结果。单独运行 `python3 -I -B check_lattices.py --negative-fixture` 插入一个故意不合法的长度向量，预期返回 1。

## Scope

AI-assisted manuscript, not human peer-reviewed. The Lean checker verifies numerical elimination under explicit local hypotheses, a model of those laws, and greedy optimality for order-one profiles. It does not instantiate the entire commutative algebra argument. The Python runner independently checks rank-one inclusion data in three bounded split models in characteristic two. These checks are not a proof of arbitrary-rank realization in characteristic zero. The [file hashes](SHA256SUMS) pin this release; they do not certify its mathematics.

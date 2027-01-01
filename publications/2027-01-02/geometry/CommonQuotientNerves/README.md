# 共用一个商线丛时，哪些条件能一起满足？

[英文论文 · PDF](CommonQuotientNerves.pdf) · [TeX](CommonQuotientNerves.tex) · [前篇：固定平凡商时的秩成本](https://github.com/JA20261201/MATH/blob/fb98f7f685e5447a3f9daa329db235f3228b86b6/publications/2027-01-02/geometry/RankCostAtANode/RankCostAtANode.pdf)

三组条件能两两满足，三组放在一起却不行。这里能做到更强：固定一条节点曲线、一条去掉原点的椭圆参数曲线和一个秩一端点，即使所有例外点集都互不相交，**任意向下封闭、包含空集的有限相容模式**都能出现。局部却可以同时满足全部条件。

关键在于：每次选择一组条件后，可以为这组挑一个商线丛，但组内所有条件必须共用它。如果事先指定同一个商线丛，能单独实现的条件就可以直接并用。

- **定理 1.1**：一般构造与局部、整体的差异。把固定端改为两份直和后，所有条件可用平凡商线丛实现。
- **定理 4.1**：在所有点类上存在同一严格正线性泛函的条件下，所需最小有理张成维数恰好是凸集表示维数加一。此处每个单标签均可行。
- **定理 5.1**：若每个标签至少有一侧不超过 k 个例外点，只需检查至多 k+1 个标签的组合；一般不能再减。

**Common quotient lines at a node.** A subfamily may choose its line bundle, but every member must use that same bundle. Strict positive combinations of divisor classes turn this into an intersection problem. This is a research manuscript with independent AI checks, not human peer review.

## 验证边界 · Scope

[FacetCones.lean](FacetCones.lean) 对应第 3 节：为每个实际顶点选定一个关联极大面。证明未缩放的严格正整数组合恰为支撑在关联极大面上、且坐标和为正的整数向量。任意顶点列表有共同向量，当且仅当它们同属一个极大面。14 项指定声明。

[SimplexWitness.lean](SimplexWitness.lean) 对应定理 5.1 的锐性：对所有 k≥1，零和格中全部 k+1 组生成元没有共同严格正整数见证；删任一组后，显式给出其余各组的共同见证。9 项指定声明。

这些核验不含节点几何、Picard 群实现、凸维数定理或一般上界证明。The Lean modules check integer cone arithmetic before rescaling, not the geometric realization, general Helly upper bound or dimension comparison.

```sh
python3 -I -B check_cones.py
```

[Python 有限复算](check_cones.py) · [预期输出](cones-expected.txt)：穷举 1 到 5 个顶点、各单顶点均为面的 7,020 个标号复形，共检查 222,514 个子集及 410,552 次按分组缩放的显式正系数见证。非面以支撑集排除，不把有限搜索当作无界排除。另运行 `python3 -I -B check_cones.py --negative-fixture` 应退出 1，拒绝把两个孤立顶点误判为一条边。This finite test uses free integer lattices, not elliptic-curve arithmetic.

## 复验 · Reproduction

在 Linux x86-64 使用 CPython 3.12.16 和 [Lean 4.37.1 官方发行包](https://github.com/leanprover/lean4/releases/tag/v4.37.1)。将发行包的 bin 目录放在 PATH 首位，需要 lean、leanchecker、leanexport、nanoda_bin。只依赖 Std。核对 [SHA256SUMS](SHA256SUMS) 后在本目录运行；验证程序不是运行不可信代码的沙箱。

```sh
python3 -I -B verify.py
```

正常应退出 0，并与 [expected.txt](expected.txt) 一致。单独运行负例 `python3 -I -B verify.py --negative-fixture` 应退出 1，拒绝 0 = 1。详见 [声明及版本清单](manifest.json) 和 [验证程序](verify.py)。

Linux x86-64; use the official Lean 4.37.1 tools above and Python 3.12.16. Run offline from this directory. The runner checks file pins, compiles with warnings as errors, audits the named declarations, replays them and verifies their exports with the Lean kernel and Nanoda. Only propext, Classical.choice and Quot.sound are allowed. The separate negative control must fail. AI-assisted; not human peer-reviewed. This does not certify the mathematical hypotheses outside the named formal proofs.

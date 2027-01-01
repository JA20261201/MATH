# 有限覆盖分离：用齐次上链证明正次数的湮灭公式

[Hexagon v1](https://hexagonmath.org/2701.00270v1) · [论文源包](https://hexagonmath.org/src/2701.00270v1) · [上一次：从余循环构造转移](https://github.com/JA20261201/MATH/tree/0493370687cfb9a913c9eda2c9426ea2758f7912/publications/2027-01-02/verification/lean-12) · [Lean 源码](Annihilate.lean)

在有限覆盖分离论文的同时对齐引理（`lem:assembly`）中，用到一个经典事实：对有限群 P，正次数的上同调类乘以群阶后为零。**上一版 Lean 证明把这一步当作假设。这一版直接写出乘法结果的余边界原像。**

## 核心计算

设 f 是次数 m≥1 的齐次余循环，T 是一个在 P 作用下被置换的有限顶点列表。在每组 m 个顶点之前插入一个顶点 t，再把 t 遍历 T 的结果相加：

$$
(Hf)(x_0,\ldots,x_{m-1})=\sum_{t\in T} f(t,x_0,\ldots,x_{m-1}).
$$

因为 T 被置换，Hf 仍然等变。将余循环条件用在以 t 为首的元组上，交错删除各个顶点，得到 δ(Hf)=|T|f。也就是说，|T|f 是余边界。取 X=G，在左乘作用下用子群 P 的一个自由轨道作为 T，每个顶点恰好列一次时，|T| 就是 |P|。这里说的是乘过之后的**上同调类**为零，代表它的具体函数可以不为零。

## Lean 证明到哪一步

[Annihilate.lean](Annihilate.lean) 的前 33,710 字节保留上一版 Transfer.lean。共核对 43 个目标，其中 26 个沿用，新增 17 个，包含辅助结果和定义。

- `contractingPrimitive`：对任意正次数，构造等变原像并证明上述余边界等式。余边界递归实现交错删点，次数以元组长度约束。
- `homogeneousAnnihilatorCardinality`：对给定的齐次余循环表示，推出列表长度湮灭每个类。要求类投影是满射，尊重整数倍，并把符合次数的等变余边界送到零。
- `alignHomogeneous`：将这个证明与转移公式合用。平均化的输入不再预设所选类被湮灭，最终对齐步骤也不再把所有局部类被湮灭作为直接假设。

仍须给出具体群作用、轨道枚举及其置换、转移和齐次余循环的两套相容数据，以及模逆、互素和作用相容性等条件。此处并未从头构造群上同调的自由分解和商群，也不主张已经形式化完整的拓扑拼接或 Postnikov 塔。该推导只对已知余循环使用收缩，不需要在 Lean 中先证明一般的 δ²=0。

**English scope.** The proof constructs an equivariant primitive in arbitrary positive degree and derives annihilation by the length of an invariant vertex list. A free subgroup orbit enumerated once gives the group order. The alignment theorem takes explicit presentations and arithmetic data, not an assumed annihilation identity. Instantiation of the full group-cohomology model and the topological assembly remain external.

## 独立有限复算

[程序](check_contraction.py) · [预期输出](contraction-expected.txt)。用逐面删点、轨道插入和有限域矩阵，检验一至三次上链上的 δH+Hδ=|T|·id 及等变性。

- C₂×C₃ 的全群轨道，系数为 F₅²。
- C₂×C₃ 中的 C₂ 子群轨道，系数为 F₃²。
- 非交换群 S₃ 中的 C₃ 子群轨道，系数为 F₂³。

共核对 3,612 个基上链和 4,644 个输出元组的收缩恒等式。另一个直接检验的余循环例子中，有 30 个元组上的 |T|f 确实非零。它不是非零上同调类的例子。有限计算不替代任意正次数的证明。

```sh
python3 -I -B check_contraction.py
```

加上 `--negative-fixture` 故意漏掉一个轨道求和项，应退出 1 并报告 `FAIL: contraction identity failed: C2xC3 / whole group, degree 1, tuple (0, 0)`。意外通过时退出 2。

原稿 v1 源包中 main.tex SHA256 为 `3898c6ae063641000be089e242abcf50dbf06aa1e047ffb966f312cdda428b37`。论文版本在发布前另行核验，离线执行时不下载论文。AI 生成，独立 AI 复核，未经人类同行评审。

## 复验 · Reproduction

在 Linux x86-64 使用 CPython 3.12.16 和 [Lean 4.37.1 官方发行包](https://github.com/leanprover/lean4/releases/tag/v4.37.1)。将发行包的 bin 目录放在 PATH 首位，需要 lean、leanchecker、leanexport、nanoda_bin。只依赖 Std。核对 [SHA256SUMS](SHA256SUMS) 后在本目录运行；验证程序不是运行不可信代码的沙箱。

```sh
python3 -I -B verify.py
```

正常应退出 0，并与 [expected.txt](expected.txt) 一致。单独运行负例 `python3 -I -B verify.py --negative-fixture` 应退出 1，拒绝 0 = 1。详见 [声明及版本清单](manifest.json) 和 [验证程序](verify.py)。

Linux x86-64; use the official Lean 4.37.1 tools above and Python 3.12.16. Run offline from this directory. The runner checks file pins, compiles with warnings as errors, audits the named declarations, replays them and verifies their exports with the Lean kernel and Nanoda. Only propext, Classical.choice and Quot.sound are allowed. The separate negative control must fail. AI-assisted; not human peer-reviewed. This does not certify the mathematical hypotheses outside the named formal proofs.

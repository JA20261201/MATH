# 有限覆盖分离：从余循环构造商群

[Hexagon 原稿 v1](https://hexagonmath.org/2701.00270v1) · [原稿源包](https://hexagonmath.org/src/2701.00270v1) · [上一版：正次数的湮灭公式](https://github.com/JA20261201/MATH/tree/f98d2e107a73df1f94d12a2d9b96dc0d67bda817/publications/2027-01-02/verification/lean-13) · [本次 Lean 证明](Classes.lean)

**上一版证明了如何把一个余循环乘以轨道长度后写成余边界，但需要预先给出“余循环映到上同调类”的投影。这一版直接构造商群，证明了投影的性质。** 所对应的是有限覆盖论文中同时对齐引理（`lem:assembly`）的一个代数步骤。

## 证明了什么

取正整数 m。把一个 m 次齐次上链看成 m+1 个顶点的函数，余边界算子 δ 交错删除顶点。先证明 δ²=0，所以每个余边界都是余循环。若两个等变余循环 f、g 的差能写成 δh，其中 h 是 m−1 次等变上链，就把它们看作同一类。

[Classes.lean](Classes.lean) 用 Lean 的商类型实现这个关系。它只在正确长度的元组上判断等式，不让其他长度上的任意取值影响上同调类。文件保留上一版的 49,455 字节前缀，共核对 69 项声明，其中新增 26 项，包含定义及辅助结果。

- `deltaSquared`、`boundaryCocycle`：反复取余边界得到零；等变上链的余边界是等变余循环。
- `classSetoid`、`cohomologyModule`：证明关系的自反性、对称性与传递性，以及商上的加法、整数倍运算和整数模公理。
- `projectionSurj`、`classZeroIff`：自然投影是满射，映到零的余循环恰好是余边界。
- `actualPresentation`、`quotientKilled`：用构造出的投影接回上一版收缩证明。只要一列顶点在作用下被置换，它的长度就湮灭这个正次数商群。取有限子群的一个自由轨道且每个顶点恰列一次，就得到群阶。

这里不需要把类投影、满射性、整数倍相容性或余边界映到零直接当作新定理的假设。仍然需要给定顶点变换、系数上的整数线性映射和列表置换条件。只有在选定合适的群作用和模型后才能解释为相应群上同调；本版没有把这个商自动接入全部转移数据，也未形式化几何实现或 Postnikov 塔。结论限定正次数，不主张零次也成立。

**English scope.** The file constructs the quotient of homogeneous equivariant cocycles by coboundaries, proves the exact kernel characterization and instantiates the preceding annihilation proof for positive degrees. The projection laws are derived, not assumed. The group-model comparison, full integration with transfer and the topological assembly remain external. This is a verification step, not a new general cohomology theorem.

## 有限复算

[程序](check_classes.py) · [预期输出](classes-expected.txt)。程序直接建立齐次等变上链的矩阵，计算核与像，把余边界的基扩为余循环的基，再从坐标构造商投影，不预设投影结果。

8 个循环群系数模分别计算一、二、三次上同调，共 24 个商空间。12 个维数为 1，另外 12 个为零。特别是 C₂ 在 F₃ 上取平凡作用时，一至三次都为零；换成 F₂ 上的平凡作用后，三个次数都出现非零的类。**被群阶湮灭不等于这个群本身必定为零。**

程序还核对 1,501 项投影与代表元条件，分别检查 9,198 个微分平方矩阵项和 9,198 个收缩矩阵项。有限算例只用于复算，不替代一般证明。

```sh
python3 -I -B check_classes.py
```

加上 `--negative-fixture` 故意破坏投影，必须退出 1 并输出 `FAIL: projection of a boundary is nonzero`。意外通过退出 2。

原稿 v1 源包 main.tex 的 SHA256 为 `3898c6ae063641000be089e242abcf50dbf06aa1e047ffb966f312cdda428b37`。发布前另行核对原稿；离线验证器不下载论文。AI 生成并经独立 AI 复核，未经人类同行评审。

## 复验 · Reproduction

在 Linux x86-64 使用 CPython 3.12.16 和 [Lean 4.37.1 官方发行包](https://github.com/leanprover/lean4/releases/tag/v4.37.1)。将发行包的 bin 目录放在 PATH 首位，需要 lean、leanchecker、leanexport、nanoda_bin。只依赖 Std。核对 [SHA256SUMS](SHA256SUMS) 后在本目录运行；验证程序不是运行不可信代码的沙箱。

```sh
python3 -I -B verify.py
```

正常应退出 0，并与 [expected.txt](expected.txt) 一致。单独运行负例 `python3 -I -B verify.py --negative-fixture` 应退出 1，拒绝 0 = 1。详见 [声明及版本清单](manifest.json) 和 [验证程序](verify.py)。

Linux x86-64; use the official Lean 4.37.1 tools above and Python 3.12.16. Run offline from this directory. The runner checks file pins, compiles with warnings as errors, audits the named declarations, replays them and verifies their exports with the Lean kernel and Nanoda. Only propext, Classical.choice and Quot.sound are allowed. The separate negative control must fail. AI-assisted; not human peer-reviewed. This does not certify the mathematical hypotheses outside the named formal proofs.

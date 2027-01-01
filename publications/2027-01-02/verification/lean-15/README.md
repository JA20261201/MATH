# 在齐次上同调商群上直接构造限制与转移

[Hexagon 原稿 v1](https://hexagonmath.org/2701.00270v1) · [原稿源包](https://hexagonmath.org/src/2701.00270v1) · [上一版：余循环商群](https://github.com/JA20261201/MATH/tree/1b3cc8ef8213cb757b0e0c4db11d02c7285a32d5/publications/2027-01-02/verification/lean-14) · [Lean 证明](OnClasses.lean)

**在局部类上，先转移再限制一般不等于乘以指数。** 它等于对补群作用求和；只有在不变类上，才能直接把每一项都换成原来的类。下面的特征 2 例子展示了混淆这两件事会怎样算错。

本次补验对应有限覆盖分离论文的同时对齐引理（`lem:assembly`）。早先的转移证明需要提供抽象的余循环表示。本版直接在两个商群上定义映射，不再把抽象表示作为这两条复合公式的前提。

## 两张映射

以 G=P×Q 为应用背景，在同一个顶点集上使用齐次上链。局部模型要求 P 等变，整体模型同时要求 P 和 Q 等变。这里讨论正次数。

- 限制 res：忘掉 Q 等变条件。
- 转移 cor：在每个顶点上先作用 q 的逆，再对函数值作用 q，得到平移后的上链。对 q 遍历 Q 求和后，这个上链同时满足两种等变性。
- 若局部代表相差一个余边界，相应原像的平移之和就给出整体余边界的原像。因此转移确实定义在类上，不依赖于代表的选择。

[OnClasses.lean](OnClasses.lean) 完整保留前版的 63,496 字节前缀。共检查 106 个目标，新增 37 个，包括映射定义、辅助引理和以下公式。

- `OnClasses.resCorNorm`：对任意局部类 x，res(cor(x)) 是所有平移类之和。
- `OnClasses.resCorFixed`：如果 x 在每次平移下不变，那么上式等于求和列表的长度乘以 x。只需类不变，不要求选定的代表逐点不变。
- `OnClasses.corResIndex`：对任意整体类 y，cor(res(y)) 等于列表长度乘以 y。证明只使用指定次数上的等式。

输入是顶点变换和系数上的整数线性映射，两组作用彼此交换，Q 侧给出复合、逆变换和有限列表的置换条件。在群的应用中，列表须恰好枚举 Q，其长度才等于指数。此处没有完成与标准群上同调模型的比较，也没有把不同素数处的所有具体商群统一接入原稿的拓扑拼接。

**English scope.** Restriction and the sum of translates descend to the actual local and simultaneous equivariance quotients on the same vertices. The two composites are proved without a separate class-presentation assumption. The local composite is the norm, not generally scalar multiplication. Identification with the intended group-cohomology model and the full topological assembly are not formalized here.

## 一个能识别错误公式的例子

在 C₂×C₂ 上取 F₂² 系数，第一因子作用平凡，第二因子交换两个坐标。指数 2 在 F₂ 里为零，但在程序选取的局部商空间基下，平移求和的矩阵为

$$
\begin{pmatrix}1&1\\1&1\end{pmatrix}.
$$

这个矩阵把 (1,0) 送到 (1,1)，却把不变向量 (1,1) 送到零。它不是零矩阵。此例检验的是转移恒等式，不满足不同素数的互素条件，不是原稿 Sylow 拼接定理的反例。

[复算程序](check_on_classes.py) · [预期输出](transfer-expected.txt)。以上例子检查一至三次；另对 C₃×C₂ 在 F₃² 上的符号作用检查一、二次。五组比较中局部上同调均为二维，整体上同调均为一维。共检查 819 项余循环与余边界条件、1,222,752 个链映射矩阵项。有限计算不替代一般证明。

```sh
python3 -I -B check_on_classes.py
```

加上 `--negative-fixture` 强制把局部范数误换成指数标量，应退出 1 并输出 `FAIL: res cor is not the actual quotient norm`。意外通过退出 2。

原稿 v1 源包中 main.tex 的 SHA256 为 `3898c6ae063641000be089e242abcf50dbf06aa1e047ffb966f312cdda428b37`。原稿对应关系另行核验，离线验证器不下载论文。AI 生成，独立 AI 复核，未经人类同行评审。

## 复验 · Reproduction

在 Linux x86-64 使用 CPython 3.12.16 和 [Lean 4.37.1 官方发行包](https://github.com/leanprover/lean4/releases/tag/v4.37.1)。将发行包的 bin 目录放在 PATH 首位，需要 lean、leanchecker、leanexport、nanoda_bin。只依赖 Std。核对 [SHA256SUMS](SHA256SUMS) 后在本目录运行；验证程序不是运行不可信代码的沙箱。

```sh
python3 -I -B verify.py
```

正常应退出 0，并与 [expected.txt](expected.txt) 一致。单独运行负例 `python3 -I -B verify.py --negative-fixture` 应退出 1，拒绝 0 = 1。详见 [声明及版本清单](manifest.json) 和 [验证程序](verify.py)。

Linux x86-64; use the official Lean 4.37.1 tools above and Python 3.12.16. Run offline from this directory. The runner checks file pins, compiles with warnings as errors, audits the named declarations, replays them and verifies their exports with the Lean kernel and Nanoda. Only propext, Classical.choice and Quot.sound are allowed. The separate negative control must fail. AI-assisted; not human peer-reviewed. This does not certify the mathematical hypotheses outside the named formal proofs.

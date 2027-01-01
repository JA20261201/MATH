# 第四批 Lean 证明 · Four December preprints

6 个模块，共 69 个指定声明，含辅助引理和定义，不等于 69 个主定理。本包对照四份 Hexagon v1 源包里的 main.tex。每项的 `tex_sha256` 固定 TeX 文件本身，`label` 是定位相关段落的入口，**不表示该标签下的整个定理已经形式化**。以下分别说明输入和结论。配合[第一批](https://github.com/JA20261201/MATH/tree/aa6a4f3580fa3a324c8080349536319aaabd2b9a/publications/2027-01-01/verification/lean-01)、[第二批](https://github.com/JA20261201/MATH/tree/5ed11258b6df6971ba31b007198a11686caf774c/publications/2027-01-02/verification/lean-02)和[第三批](https://github.com/JA20261201/MATH/tree/7d6c84effb04002c47594ceca4a6e35715659044/publications/2027-01-02/verification/lean-03)，十篇预印本均有可运行的局部 Lean 证明。没有改变任何平台上的提交或认证状态。

## [有限指标转移](https://hexagonmath.org/2612.13377v1) · §§2–4

[CoarseTransfer.lean](CoarseTransfer.lean) 从群运算、作用和代表元出发，推导陪集边的余循环恒等式、数组群运算和投影条件的保持。对于逐边投影相同的两列元素，`cycle_gauge_iff` 证明：回路乘积在核内共轭，当且仅当能沿整段依次选取核内的换元并回到起点。

`transport_mul_local` 只要求映射在指定的乘法封闭子集内保乘法，证明了两组传送边的乘积仍在其中，且传送保持乘法。原文中由粗扩张数据构造该映射、判定各边确实落在定义域是外部输入。余不变量上的推出、粗纤维对应、幂操作和转移主定理尚未完整形式化。

## [秩二实现障碍](https://hexagonmath.org/2612.13379v1) · §§2、4、5

[RankTwo.lean](RankTwo.lean) 给出正则模交叉映射和二余循环的显式原像。对平面上只在对角线取非零值的函数，证明每条过原点的直线上可加、整体不可加。由此得到非零修正、中心乘法的结合性与直线上的幂不变性。最后从乘 p 单射、商映射能分离元素及逐层幂零条件，推出满足指定可除性的缺陷为零。没有形式化逆极限紧致性、所有开子群相容性或完整的不可实现性证明。

## [四阶张量稳定性](https://hexagonmath.org/2612.13382v1) · prop:additive、lem:loss

[MixedStability.lean](MixedStability.lean) 证明公共补空间中的两组向量何时能合并为无关族。第一组本身无关，即使其像为零，也要计入全部维数。第二组的像无关，两组像的张成空间交为零。结合维数输入，得到两个可带负号的余量之和不超过接收容量。另从保留维数与配对秩约束推导秩扰动的三倍损失及路径累计界。实际张量中的向量构造、像的分离、秩输入、坐标删除界与两条主稳定性结论未完整形式化。

## [乘法张量与有序词](https://hexagonmath.org/2612.13386v1) · §4

- [四标签起点](WordSeed.lean) · §4.1：从字母表和有符号权重出发，核对 16 个有效日程及成本，并对全部 1,024 个输入与输出标签组合证明：被选中时指数非负，指数为零当且仅当在对应对角线上。
- [扩充字母表](AlphabetStep.lean) · §4.2：由严格成本表、旧单位权重和前缀成本构造新表，逐类证明非对角成本仍然更高。从四标签原始成本表归纳到任意多次扩充。单位权重和前缀成本是参数，命题本身不构造单词。
- [分块拉伸](OrderedWords.lean) · §4.3：对任意长度的权重列表证明拉伸成本恒等式和归一化后的非负性。当基础成本只有一个最低位置时，总成本差为零迫使所有单位位置都集中在该块。

三个模块分别检查不同环节。尚未在 Lean 内把实际单词、所有扩充后的输入映射与抽象成本表逐项连接，也没有形式化 Laurent 退化、几何闭包与完整子秩定理。

## Scope

These are selected proofs, not end-to-end certificates. They cover array and loop algebra, regular coboundaries and the rank-two modification, an independence argument and signed capacity accounting, and ordered-word cost calculations. The geometric, categorical and topological bridges described above remain outside the checks. Refer to the exact statements in each Lean file, not just the manuscript labels.

## 复验 · Reproduction

在 Linux x86-64 使用 CPython 3.12.16 和 [Lean 4.37.1 官方发行包](https://github.com/leanprover/lean4/releases/tag/v4.37.1)。将发行包的 bin 目录放在 PATH 首位，需要 lean、leanchecker、leanexport、nanoda_bin。只依赖 Std。核对 [SHA256SUMS](SHA256SUMS) 后在本目录运行；验证程序不是运行不可信代码的沙箱。

```sh
python3 -I -B verify.py
```

正常应退出 0，并与 [expected.txt](expected.txt) 一致。单独运行负例 `python3 -I -B verify.py --negative-fixture` 应退出 1，拒绝 0 = 1。详见 [声明及版本清单](manifest.json) 和 [验证程序](verify.py)。

Linux x86-64; use the official Lean 4.37.1 tools above and Python 3.12.16. Run offline from this directory. The runner checks file pins, compiles with warnings as errors, audits the named declarations, replays them and verifies their exports with the Lean kernel and Nanoda. Only propext, Classical.choice and Quot.sound are allowed. The separate negative control must fail. AI-assisted; not human peer-reviewed. This does not certify the mathematical hypotheses outside the named formal proofs.

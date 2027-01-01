# 用棱柱同伦比较两个齐次上链模型

[Hexagon 原稿 v1](https://hexagonmath.org/2701.00270v1) · [原稿源包](https://hexagonmath.org/src/2701.00270v1) · [上一次：商群上的限制与转移](https://github.com/JA20261201/MATH/tree/009bd8a93501dee377a71f334f49863a08262417/publications/2027-01-02/verification/lean-15) · [Lean 证明](Prism.lean)

上一版把局部与整体上链放在同一个顶点集上，以便直接构造转移。现在检验一个问题：**就局部的正次数上同调而言，把顶点集从 P 换成 P×Q，会不会改变结果？** 在这里的齐次等变模型下不会。投影和任意固定第二坐标的截面诱导互逆的拉回。

## 为什么截面的选择不影响上同调

设 F、G 是从 X 到 Y 的两个等变顶点映射。对一个上链，逐个改变顶点的映射方式：在过渡位置 i 同时放入 F 和 G 给出的顶点，前面的顶点用 F，后面的顶点用 G。将这些项按正负交替相加，得到棱柱算子 Pr。它满足

$$
\delta\,\mathrm{Pr}+\mathrm{Pr}\,\delta=G^*-F^*.
$$

若 f 是余循环，δf=0，于是两次拉回之差等于 δ(Pr f)。**它们可能是不同的函数，但只相差一个余边界，因而代表同一个类。**

例如 P 只作用于 Y×Q 的第一坐标，取投影 π 和截面 i(y)=(y,q₀)。π∘i 是恒等映射；i∘π 通常不是，因为它会把第二坐标改成 q₀。但后者和恒等映射都是等变映射，所以它们在这个模型的正次数上同调上诱导相同的拉回。

## Lean 覆盖范围

[Prism.lean](Prism.lean) 保留上一版的 81,842 字节前缀。共核对 130 项声明，新增 24 项，含定义和辅助引理。

- `Prism.prismIdentity`、`Prism.prismEquiv`：直接证明棱柱恒等式和相应次数的等变性。
- `Prism.pullRel`、`Prism.pullSame`：证明拉回保持余边界等价关系，并由显式同伦推出两张诱导映射相等。
- `Prism.inverseComparison`、`Prism.productComparison`：证明两个方向的等变映射在上同调上给出互逆映射，并实例化投影和截面。这里使用所有顶点元组组成的齐次模型，不能把结论推广成任意拓扑空间中的两个等变映射都诱导相同的上同调映射。

本批对应有限覆盖论文的同时对齐引理（`lem:assembly`）所用模型比较。尚未把补群作用与转移经过这个同构逐项对应，也未形式化标准自由分解的识别或 Postnikov 塔。

**English scope.** For the full homogeneous tuple model, two equivariant vertex maps give the same pullback in positive degrees by an explicit prism identity. Projection and insertion yield inverse comparison maps when the action is on the first factor. Compatibility with the complementary action and transfer under this comparison, the resolution identification and the topological assembly remain outside this certificate.

## 有限复算

[程序](check_prism.py) · [预期输出](prism-expected.txt)。对 C₂ 和 C₃ 的非平凡系数作用分别选取两个截面。程序在 0 至 2 次核对 545,280 个链映射矩阵项与 66,370 个棱柱恒等式矩阵项。对一、二次的 4 组非零上同调比较，投影拉回与截面拉回互逆，两种截面给出的上同调映射一致。程序还检验到 18 对上链映射并不相同。

```sh
python3 -I -B check_prism.py
```

加上 `--negative-fixture` 故意漏掉一个棱柱项，应退出 1 并输出 `FAIL: prism identity failed in degree 1`。意外通过退出 2。有限算例不替代一般证明。

原稿 v1 源包中 main.tex 的 SHA256 为 `3898c6ae063641000be089e242abcf50dbf06aa1e047ffb966f312cdda428b37`。原稿对应关系另行核验，离线验证器不下载论文。AI 生成并经独立 AI 复核，未经人类同行评审。

## 复验 · Reproduction

在 Linux x86-64 使用 CPython 3.12.16 和 [Lean 4.37.1 官方发行包](https://github.com/leanprover/lean4/releases/tag/v4.37.1)。将发行包的 bin 目录放在 PATH 首位，需要 lean、leanchecker、leanexport、nanoda_bin。只依赖 Std。核对 [SHA256SUMS](SHA256SUMS) 后在本目录运行；验证程序不是运行不可信代码的沙箱。

```sh
python3 -I -B verify.py
```

正常应退出 0，并与 [expected.txt](expected.txt) 一致。单独运行负例 `python3 -I -B verify.py --negative-fixture` 应退出 1，拒绝 0 = 1。详见 [声明及版本清单](manifest.json) 和 [验证程序](verify.py)。

Linux x86-64; use the official Lean 4.37.1 tools above and Python 3.12.16. Run offline from this directory. The runner checks file pins, compiles with warnings as errors, audits the named declarations, replays them and verifies their exports with the Lean kernel and Nanoda. Only propext, Classical.choice and Quot.sound are allowed. The separate negative control must fail. AI-assisted; not human peer-reviewed. This does not certify the mathematical hypotheses outside the named formal proofs.

# 固定一个循环群的作用，有多少个不变类不能提升？

[英文手稿 · 4 页](FixedAction.pdf) · [TeX](FixedAction.tex) · [问题起点：互素提升与四维反例](https://github.com/JA20261201/MATH/tree/b85b0661633f5d970d5f956e3133d054c5d1d8e5/publications/2027-01-02/verification/lean-17)

此前的验证中，同样是两个二阶循环群的直积，改变系数模之后，有时所有不变类都能提升，有时却不行。这篇手稿追问：**如果第二个因子的作用已经固定，只允许改变第一个因子，能出现哪些大小的提升障碍？**

## 定理 1.1

取特征 p 的域，P 和 Q 分别是阶为 r、s 的非平凡循环 p 群。它们在同一有限维空间 M 上交换作用，生成元的作用分别为 I+N、I+T。把整体的一阶上同调类限制到 P，得到的类一定在 Q 作用下不变。记 D 为不变类空间的维数减去限制像的维数。它数的是缺少多少个独立方向，而不是集合里有多少个元素。

固定 T，令 f 为 T 的长度恰好为 s 的 Jordan 块数，即 T 的 s−1 次幂的秩。

- 除 r=s=2 外，D 恰能取 **0 到 f** 的每个整数。
- 两个因子都是二阶时，D 恰能取 **0 到 ⌊f/2⌋** 的每个整数。也就是说，一个独立障碍至少需要两个满长块。

例如固定六个长度为 2 的块。若第一个因子也是二阶，缺陷最大是 3；把第一个因子改成四阶，保留第二个因子的作用不变，缺陷最大就变为 6。这里不要求作用忠实。

## 为什么两个二阶因子特殊

取缺陷的一组基，选代表使 Tuᵢ=Nvᵢ。一般情形下，每个障碍都要求一条完整的 T 链，且不同障碍对应的链联合线性无关。当两个因子都是二阶时，还有 Nuᵢ=0。利用这个约束，可以证明每个障碍同时需要 uᵢ 与 vᵢ 发出的两条独立链。

若两个因子都是二阶，且空间维数正好等于缺陷的四倍，这些链就占满全空间，迫使整个模分解成同一种四维块的直和。在其余情形，命题 4.1 给出满维取等的矩阵刻画。固定生成元，不对群自同构再取商。

**English scope.** For a fixed action of the second cyclic p-group in characteristic p, the restriction defect in degree one ranges over every integer from zero to the number of full Jordan blocks, except that two involutions require a pair of full blocks per defect. The manuscript includes an exact loss formula and full-dimension rigidity. It does not treat arbitrary groups or higher degrees.

标准的限制、转移与交叉同态计算及 Klein 四元群模都有前例。文末列出相关文献；本文不主张已经确认首创。AI 生成，独立 AI 复核，未经人类同行评审。

## 验证到哪一步

- [Chains.lean](Chains.lean)：26 个检查目标。对应引理 3.1。`Chains.finiteMatrix` 处理一般链，`Chains.finiteSquares` 处理二阶特殊情形。从模掉 N(ker T^(s−1)) 后的独立性及相应算子条件出发，证明任意有限系数关系只能平凡成立。没有在 Lean 中构造本文的余核同构，也未形式化全部维数和分类结论。
- [check_defect.py](check_defect.py) · [预期输出](defect-expected.txt)：1,029 组有限检查，包括 669 组小规模平方零算子与阶数的穷举、300 组固定种子的样本和七种固定 T 的取值构造。部分例子另以完整的交叉同态方程矩阵核对，共 27,112 个矩阵项。有限检验不能代替一般证明。
- 公式中的分母是 TK 与 NL 的交集，不可直接写作 NL，其中 K=ker N^(r−1)、L=ker T^(s−1)。取 T=0、N 非零就能看出 NL 不一定包含在分子中。

## 复验 · Reproduction

Linux x86-64，CPython 3.12.16，[Lean 4.37.1 官方发行包](https://github.com/leanprover/lean4/releases/tag/v4.37.1)。把发行包 bin 放在 PATH 首位，需 lean、leanchecker、leanexport 和 nanoda_bin。仅依赖 Std 和 Python 标准库。在本目录运行：

```sh
sha256sum -c SHA256SUMS
python3 -I -B verify.py
python3 -I -B check_defect.py
```

正常退出 0。[Lean 预期输出](expected.txt) · [声明与版本](manifest.json) · [验证器](verify.py) · [校验值](SHA256SUMS)。两个脚本分别加 `--negative-fixture`，应退出 1。Lean 拒绝 0=1；Python 故意用错误分母，应输出 `FAIL: actual cokernel dimension differs from intersection formula`。

The Lean runner checks file pins, compiles with warnings as errors, audits the stated targets and replays their exports with the Lean kernel and Nanoda. Only propext, Classical.choice and Quot.sound are allowed. It is not a sandbox for untrusted programs. No end-to-end formalization or human peer review is claimed.

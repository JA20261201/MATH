# 一个不能提升的类，能持续多少次？
## How long can a restriction defect survive? Sharp block costs for two cyclic groups

[8 页手稿](BlockCost.pdf) · [TeX](BlockCost.tex) · [前篇：一次上同调](https://hexagonmath.org/2701.01340v1) · [前篇：Klein 四元群](https://hexagonmath.org/2701.01335v1) · [校验值](SHA256SUMS)

有两组作用，先只看第一组。局部上同调类在第二组作用下不变，却未必来自两个作用合在一起的整体类。我们把缺失的维数称为**限制缺陷**。

前篇问一次上同调能缺多少维。这篇把第 1、3、5、… 次放在一起：**哪些整列缺陷可能出现，至少要多少个满长 Jordan 块？** 例如 (2,0,0,…) 与 (2,2,0,…) 起初都缺两维，后者需要的满长块正好是前者的两倍。这里比较的是各次的维数，不是默认不同次数的类已逐个对应。

### 怎么读主结果

两个循环群的阶 r、s 都是同一素数 p 的幂，至少为 2；系数域特征为 p。固定限制方向为第一因子。第二因子的生成元写成 1+T，满长块指 T 的大小为 s 的 Jordan 块。

- **定理 1.1**：所有非负、不增的整数序列都能实现。设最终稳定值为 d，把每一项超出 d 的部分全部相加得到 L。最少满长块数为：s>2 时 d+L；s=2<r 时 d+2L；r=s=2 时 2d+2L。
- **定理 6.1**：当 r=2 时，给出所有正次数（含偶数）合在一起的精确判据。Klein 情形也能从前篇的分类公式推出，本稿另给出不依赖分类的满长块证明。
- **命题 7.1**：若短块有 h 个，奇数次缺陷的总降幅至多为 2h；除 Klein 情形外，即使每个短块都只有一个格子，上界也能达到。因此完全没有短块时，奇数次缺陷必须恒定。
- **命题 5.1**：若两个增广算子的混合乘积 NT=0，非 Klein 情形还能同时达到每一列的 Jordan 块数下界及最小总维数。

Minimizing full blocks allows extra shorter blocks and a variable ambient dimension. It does not settle arbitrary prescribed T outside the Klein case. The joint even and odd problem for r>2 is not claimed. Classical singular-chain methods, periodic resolutions and the earlier Klein computation are credited in the manuscript.

### 验证边界 · What is verified

| 文件 | 实际证明 | 未由该文件推出 |
| --- | --- | --- |
| [Edge.lean](Edge.lean) | 引理 2.1：从交替方程到商空间的显式同构，核与代表无关性、对后续商的满射、阶段稳定后的递推 | 张量分解与上同调的识别、有限维必然稳定。输入四个算子及所需的加法、标量、交换和复合为零的关系。 |
| [Strings.lean](Strings.lean) | 引理 3.1：允许不同长度的有限关系链，在首项按过滤独立的假设下，证明所有保留项模指定子空间独立；含 Klein 的奇数层版本 | 选取适配基和把独立性转成数值下界。 |
| [Short.lean](Short.lean) | 命题 7.1：全满长时终点落入初始歧义空间，进而各层都落入其中；一般情形的见证对、纤维差与商映射所需恒等式 | 一般 2h 维数估计的最后计数、达到等号的构造。 |

102 个 Lean 声明含定义，不是 102 个独立定理。各模块使用各自的显式代数接口。一般最优性、混合乘积为零的列长论证和构造仍包含书面证明，不是整篇形式化。

- [check.py](check.py) 用带符号的周期张量复形直接解余循环方程，核对相邻微分复合为零，再把限制像与线性关系递推比较。奇数次组 1,469 个模实例、5,930 次比较；r=2 全次数组 476 个实例、3,864 次比较。两组可能重叠，次数均为有限抽查。
- [short.py](short.py) 复用同目录的 check.py 计算例程，直接核对 10 个达到短块上界的构造，另在只含满长块的例子中检验恒定性（12 对小矩阵，另有 745 对固定 T 的检验）。输出中固定 T 的 h 表示所枚举的满长块个数，与论文的短块符号不同。

AI-generated, independently AI-checked, not human peer-reviewed. These finite tests and partial Lean proofs are not a manuscript-wide certificate.

### 复验 · Reproduce

Linux x86-64，CPython 3.12.16 标准库。[Lean 4.37.1 官方发行版](https://github.com/leanprover/lean4/releases/tag/v4.37.1) 的 bin 放在 PATH 首位，需 lean、leanchecker、leanexport 和 nanoda_bin。只导入 Std，无需 Mathlib。在本目录执行：

```sh
sha256sum -c SHA256SUMS
python3 -I -B verify.py > lean.log && diff -u expected.txt lean.log
python3 -I -B check.py > tensor.log && diff -u tensor-expected.txt tensor.log
python3 -I -B short.py > short.log && diff -u short-expected.txt short.log
```

[版本](lean-toolchain) · [定理清单](manifest.json) · [验证器](verify.py) · [Lean 输出](expected.txt) · [周期复形输出](tensor-expected.txt) · [短块输出](short-expected.txt)

The manifest pins declarations and labels to this TeX version. Verify the packet hashes separately. The runner checks strict compilation, axiom lists, module and export replay and Nanoda. Only propext, Classical.choice and Quot.sound are permitted. Use the reviewed packet; the verifier is not a sandbox. Both mathematical controls reproduce their outputs under -O.

下列负对照分别执行，均应按标明的原因退出 1。后两项分别故意遗漏末端方程、删去单点短块上的 N 箭头。

```sh
python3 -I -B verify.py --negative-fixture
# EXPECTED REJECTION: Lean rejected the false theorem
python3 -I -B check.py --negative-control
# FAIL: tensor vs relation: [0, 1, 1, 1] != [1, 1, 1, 1] at p=3, r=3, s=3, n=3
python3 -I -B short.py --negative-control
# FAIL: short example odd profile [2, 2, 2, 2, 2, 2] != [2, 0, 0, 0, 0, 0] at p=3,r=3,s=3
```

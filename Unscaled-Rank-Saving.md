# 无需放大目标的降秩构造

**JA20261201 与 GPT · 独立研究预印本 · 2026-12-23 · 未经同行评审**

[首页](README.md) · [Lean 主定理](lean/Unscaled.lean) · [精确复算](check_unscaled.py) · [核验范围](FORMAL-VERIFICATION.md#rank-saving-law)

三比特和四比特异或表能否直接从 8 项降到 7 项、从 16 项降到 15 项？在输入对称、整数修正和二进制网格的原模型中，答案是**可以**。此前的 45 和 1,576,575 是[特定加权插值公式](Weighted-Walsh-Interpolation.md)要求的最小正整数倍数。这里用整数输入向量承载高次项，最后只对每个乘积项的输出向量取整。目标表仍由 0 和 1 组成。

更一般地，对每个 $`r\ge3`$，所有满足维数条件的有理对角型目标都可以取 $`L=1`$，并且高度和误差同时达到已知下界的量级。新构造每组用到约 $`3q/r`$ 位小数。无缩放时，能否普遍达到 $`2q/r+O(1)`$ 位仍待解决。

## 1. 原坐标中的结论

令 $`D=l(r+1)`$，$`m=lr`$，$`l\ge1`$，$`Q=2^q`$。设

```math
T=\sum_{\alpha=1}^{D} d_\alpha v_\alpha^{\otimes3},
\qquad d_\alpha\in\mathbb Q\setminus\{0\},
```

其中 $`v_\alpha`$ 是有理基。允许 $`T`$ 本身含分母。目标和维数随 $`q`$ 固定。要求实张量 $`A`$ 的前两轴对称，且

```math
A=T+QB+E,\qquad B,\ QA\in\mathbb Z^{D\times D\times D}.
```

记 $`H=\max(1,\max_{xyz}|B_{xyz}|)`$，$`\varepsilon=\|E\|_F/\|T\|_F`$，$`p_{\min}(A)`$ 为使 $`2^pA`$ 逐项为整数的最小非负整数。文中秩和边界秩均在复数域上计算。

**定理 1（无缩放）**　设 $`r\ge3`$。原目标的秩和边界秩均为 $`D`$。存在与 $`q`$ 无关的 $`C\ge1`$，使每个 $`q\ge6`$ 都有至多 $`m`$ 个乘积项的实际分解，满足

```math
H\le C Q^{1/r},\qquad
\varepsilon\le C Q^{-1/r},\qquad
p_{\min}(A)\le p_*=\min(q,3\lceil q/r\rceil).
```

在这两项预算下，充分大的 $`q`$ 时不能再省一项。构造的秩和边界秩都恰为 $`m`$。对任何固定且充分大的预算常数，在这些预算内取所有可行分解的最小值，有

```math
\min H=\Theta(Q^{1/r}),\qquad
\min\varepsilon=\Theta(Q^{-1/r}),\qquad
2q/r-O(1)\le\min p_{\min}(A)\le p_*.
```

下界也适用于输入对称且复边界秩至多 $`m`$ 的竞争者。它们直接来自[原文第 2、3 节](Rank-Saving-Law.md)的未缩放下界。以下证明上界。`Saving.NoScale.unscaled` 把构造、下界和最终的秩写在同一条 Lean 命题中。

**异或推论**　取 $`D=2^d`$，$`r+1\mid D`$，$`r\ge3`$。Walsh 正交性给出

```math
T(x,y,z)=[x\oplus y=z]
=\frac1D\sum_{\alpha}\chi_\alpha(x)\chi_\alpha(y)\chi_\alpha(z),
\qquad \chi_\alpha(x)=(-1)^{\alpha\cdot x}.
```

因此定理 1 适用于所有兼容的异或分块，包括 $`(D,m)=(8,7),(16,15)`$。Lean 入口为 `unscaledXor`、`xorSeven`、`xorFifteen`。

## 2. 让大修正先成为整数

可先把每个基向量变成整数向量。把向量乘 $`a`$ 时，将相应系数除以 $`a^3`$，该项的张量值完全不变。分成 $`l`$ 块。每块选一个中心方向 $`j`$，其余方向记为 $`g_i`$。该块的目标为

```math
T_b=d_*j^{\otimes3}+\sum_{i=0}^{r-1}d_i g_i^{\otimes3}.
```

取 $`b_i=i`$，$`\lambda_i=\prod_{h\ne i}(b_i-b_h)^{-1}`$，$`w_i=d_*\lambda_i`$。选固定正整数 $`K_i`$ 使 $`K_iw_i`$ 为整数。可为所有项选一个公分母，Lean 采用这种选法。令

```math
\begin{aligned}
f_i&=K_i g_i,\qquad a_i=d_i/K_i^3,\\
S_i(t)&=\sum_{h=0}^{r+1} b_i^h t^{r+1-h},\\
X_i&=(t-b_i)f_i+j,\qquad Y_i=a_i f_i+w_i S_i(t)j.
\end{aligned}
```

记 $`U(t)=\sum_i X_i\otimes X_i\otimes Y_i`$。插值给出 $`\sum_i w_i b_i^h=0`$ 对 $`0\le h<r-1`$ 成立，在 $`h=r-1`$ 时为 $`d_*`$。再用 $`(t-b_i)S_i(t)=t^{r+2}-b_i^{r+2}`$，得到

```math
U(t)=L_0+tL_1+t^2T_b+t^{r+2}(H_0+tH_1). \tag{1}
```

具体地，输出沿 $`g_i`$ 的部分次数至多为 2，其二次系数为 $`d_i g_i^{\otimes3}`$。输出沿 $`j`$ 且有输入沿 $`f_i`$ 的部分由上面的乘法恒等式分为低次和高次。最后 $`j^{\otimes3}`$ 的二次系数正好是 $`d_*`$，更高次由矩条件消去。两个高次系数为

```math
\begin{aligned}
H_0&=\sum_i w_i(j\otimes f_i+f_i\otimes j-b_i f_i\otimes f_i)\otimes j,\\
H_1&=\sum_i w_i f_i\otimes f_i\otimes j.
\end{aligned}
```

每项都含有一个 $`K_iw_i`$ 因子，所以 $`H_0,H_1`$ 在原坐标逐项为整数。低次系数只需有界。将各块求和，沿用相同的系数记号，把式 (1) 中的 $`T_b`$ 换成 $`T`$。这一步见 [UniformBlocks.lean](lean/UniformBlocks.lean) 和 [NoScaleBase.lean](lean/NoScaleBase.lean)。

## 3. 只舍入输出向量

令 $`k=\lceil q/r\rceil`$，$`t=2^k`$，$`R=2^{p_*-2k}`$。由 $`q\ge6`$ 和 $`r\ge3`$ 得 $`q\ge2k`$ 且 $`q\ge3k-2`$，所以 $`R`$ 是正整数且 $`t\le4R`$。同时 $`t^r/Q`$ 是不超过 $`2^{r-1}`$ 的正整数。

对每个输出坐标取 $`\widehat Y_i=\lfloor RY_i\rfloor/R`$，包括其中很大的中心分量。定义

```math
A=t^{-2}\sum_i X_i\otimes X_i\otimes\widehat Y_i,\qquad
B=(t^r/Q)(H_0+tH_1).
```

式中求和遍历所有块。前两因子逐项为整数且完全相同，故 $`2^{p_*}A=Rt^2 A`$ 逐项为整数，$`p_*\le q`$ 又给出 $`QA`$ 的整性。乘积项数仍为 $`m`$，而 $`B`$ 保持不动。由式 (1) 得

```math
E=t^{-2}(L_0+tL_1+Z),\qquad
Z=\sum_i X_i\otimes X_i\otimes(\widehat Y_i-Y_i).
```

取固定 $`C_X`$ 使每个输入坐标的绝对值至多为 $`C_X t`$。用最大坐标范数有

```math
\|Z\|_\infty\le m C_X^2t^2/R\le4m C_X^2 t.
```

所以 $`\|B\|_\infty=O(t)`$，$`\|E\|_\infty=O(1/t)`$。由 $`Q^{1/r}\le t<2Q^{1/r}`$、维数固定和 $`\|T\|_F>0`$，得到定理 1。关键在于舍入误差只乘了两个大小为 $`O(t)`$ 的输入，输出本身的大小没有进入误差界。

原加权模板要求精确输出以及固定的高低次分拆。现在低次误差中多了 $`Z`$，因此原模板的必要性定理仍成立。对 $`r=2`$，可用位数 $`q`$ 不能保证 $`R`$ 随 $`t`$ 增长，这个证明不覆盖该情形。

## 4. 把七项和十五项构造用在具体精度上

定理 1 的 $`q\ge6`$ 只保证公式合法和带常数的估计。为给出小于 1 的具体相对误差，下面另选参数。代价是较大的高度常数和固定的附加位数。

**命题 2（充分门槛）**　下表两组参数给出原异或表的分解。对表中起点及以后的每个整数 $`q`$，构造自身的秩和边界秩恰为 $`r`$，相对误差小于 $`1/2`$。不主张起点最早，也不主张在此有限误差预算下其他构造不能再降秩。

| 维数 $`D`$ | $`r`$ | $`q`$ 起点 | $`M`$ | $`c`$ | $`\|E\|_\infty`$ |
| ---: | ---: | ---: | ---: | ---: | ---: |
| 8 | 7 | 24 | 30 | 14 | $`<1/6`$ |
| 16 | 15 | 43 | 30030 | 39 | $`<1/9`$ |

令 $`h=(r-1)/2`$，取节点 $`b_i=i-h`$，$`0\le i<r`$。沿用 $`k=\lceil q/r\rceil`$，令 $`s=M2^k`$，$`p=\min(q,3k+c)`$，$`P=2^p`$。这里 $`M`$ 只改变多项式的求值点。取 $`j`$ 为全 1 向量，$`g_i`$ 为第 $`i+1`$ 个非平凡 Walsh 特征，令

```math
\begin{aligned}
X_i&=(s-b_i)g_i+j,\qquad
Y_i=\frac{g_i+\lambda_i S_i(s)j}{Ds^2},\\
W_i&=\frac{\lfloor PY_i\rfloor}{P},\qquad
A=\sum_i X_i\otimes X_i\otimes W_i,\\
B&=\frac{s^r}{DQ}\sum_i\lambda_i
\big((s-b_i)g_i\otimes g_i+j\otimes g_i+g_i\otimes j\big)\otimes j .
\end{aligned}
```

输出 $`Y_i`$ 已含 $`s^{-2}`$。逐项有 $`M^r\lambda_i/D\in\mathbb Z`$，可用 $`\lambda_i=(-1)^{r-1-i}/(i!(r-1-i)!)`$ 直接核对。故 $`B`$ 为整数，且 $`H=O(Q^{1/r})`$。由 $`P\mid Q`$ 知 $`QA`$ 为整数。

沿用式 (1)，此处令 $`f_i=g_i`$，所有对角系数为 $`1/D`$，在 $`s`$ 处求值。对 $`L_0,L_1`$ 的每个坐标取绝对值，可分别用以下两个数控制。

```math
\begin{aligned}
C_0&=\frac1D\sum_i(1+|b_i|)^2(1+|\lambda_i|\,|b_i|^{r+1}),\\
C_1&=\frac1D\sum_i(2+2|b_i|+|\lambda_i|(|b_i|^r+|b_i|^{r+2})).
\end{aligned}
```

将每个输出舍入到 $`1/P`$ 的网格后，

```math
\|E\|_\infty\le \frac{C_0}{s^2}+\frac{C_1}{s}
  +\frac{r(s+h+1)^2}{P}. \tag{2}
```

七项时 $`C_0<49,C_1<14,k\ge4,p-2k\ge16`$。十五项时 $`C_0<6624,C_1<812,k\ge3,p-2k\ge37`$。将末项写成 $`r(M+(h+1)/2^k)^2/2^{p-2k}`$，代入各自下限得到表中上界。因 $`\|T\|_F=D`$，故 $`\varepsilon\le\sqrt D\,\|E\|_\infty<1/2`$。式 (2) 还给出 $`\varepsilon=O(Q^{-1/r})`$。

**秩证书**　由 $`P>Ds^2`$，每个 $`Y_i`$ 在 $`g_i=1,-1`$ 两类坐标上的差 $`2/(Ds^2)`$ 大于一个网格步长。故 $`W_i`$ 不为零，可选 $`z_i`$ 使 $`W_i(z_i)\ne0`$。以 $`g_i,g_j`$ 收缩两个输入并取输出坐标 $`z_i`$，得到对角矩阵，对角元为 $`D^2(s-b_i)^2W_i(z_i)`$。每个秩一张量在这个线性映射下给出秩至多一的矩阵。行列式连续，故边界秩至少为 $`r`$。实际分解给出反向不等式。

**精确复算**　[程序](check_unscaled.py)用整数除法独立计算舍入后的数组、整数修正以及低次系数加舍入余数，并逐坐标比较。再模 1,000,000,007 检查整数展开秩。下表取两个起点，最后一列为实际高度，四比特数值取近似。

| $`(D,q)`$ | 网格位数 $`p`$ | 展开秩 | 最大误差 | 相对误差 | $`H`$ |
| --- | ---: | ---: | ---: | ---: | ---: |
| $`(8,24)`$ | 24 | 7 | $`<1/16`$ | $`<1/8`$ | 1,870,128,000,000 |
| $`(16,43)`$ | 43 | 15 | $`<1/16`$ | $`<1/16`$ | $`1.6441\times10^{65}`$ |

高度度量的是 $`B`$，实际大修正还要乘 $`Q`$。这些参数适于检验存在性。作为对照，直接用第 2 节的非负节点和 $`K_i=D\,i!(r-1-i)!`$，四比特在 $`q=1500`$ 时最大误差仍在 $`[32,64)`$，在 $`q=1650`$ 时才观察到低于 $`1/16`$ 的样本。两组参数的常数、网格和修正高度不同。

## 5. 这类舍入能否少用一部分小数位

**命题 3（固定投影的位数下界）**　令 $`t=2^k`$，考虑具有下式的单个 Walsh 块。允许两输入的系数不同。

```math
Dt^2 A=\sum_i (a_i g_i+j)\otimes(b'_i g_i+j)\otimes(y_i g_i+u_i j).
```

若某一项满足 $`|y_i-1/K^2|\le C/t`$，其中 $`K`$ 是有大于 1 的奇因子的固定正整数，$`C>0`$ 固定，则 $`p_{\min}(A)\ge3k-O(1)`$。

**证明**　若 $`2^pA`$ 整数，用 $`j,j,g_i`$ 收缩便知 $`2^{p+2d}y_i/t^2`$ 是整数。记 $`e=\max(0,p+2d-2k)`$，则 $`2^e y_i`$ 是整数。由于 $`K^2`$ 不能整除 $`2^e`$，有

```math
\frac{1}{K^2 2^e}\le |y_i-1/K^2|\le C/t.
```

所以当 $`t>K^2 C`$ 时，$`2^{3k}\le K^2 C\,2^{p+2d}`$。这给出所述下界。

第 4 节中 $`W_i`$ 只取两个值 $`W_i^+,W_i^-`$，对应 $`g_i=\pm1`$。于是 $`y_i=Dt^2(W_i^+-W_i^-)/2`$，与 $`1/M^2`$ 的差至多为 $`Dt^2/P=O(1/t)`$。两组 $`M`$ 均有奇因子，故这两族构造自身的最少位数为 $`3q/r+O(1)`$。结论依赖投影及其极限，**不能据此给任意未缩放分解加上同一个位数下界**。

## 6. 复验与边界

- **定理 1 全链条**由 [Unscaled.lean](lean/Unscaled.lean) 连同 [NoScaleCore.lean](lean/NoScaleCore.lean)、[NoScaleBase.lean](lean/NoScaleBase.lean)、[UniformBlocks.lean](lean/UniformBlocks.lean) 及原下界模块证明。`matched` 给出所有精度的构造，`tight` 给出充分大精度下的精确秩。
- **命题 2** 的节点整性、系数上界数值及假定系数和输入界后的舍入误差由 [CenteredBounds.lean](lean/CenteredBounds.lean) 核验，通用秩证书见 [RankCertificate.lean](lean/RankCertificate.lean)。将这些引理逐一应用到具体 Walsh 公式的衔接由上文给出，未合成单条 Lean 定理。
- **命题 3** 的投影和位数不等式见 [GridPenalty.lean](lean/GridPenalty.lean) 的 `Saving.Template.Walsh.walshGridPenalty`。对第 4 节两组参数的代入在文中完成。
- 在仓库根目录执行 `python3 -I check_unscaled.py` 可复算 25 组、54,016 个坐标。Lean 复验见[统一说明](FORMAL-VERIFICATION.md#rank-saving-law)。数值样本不承担全称结论的证明。

**仍待解决**　一般无缩放目标能否同时达到高度、误差和 $`2q/r+O(1)`$ 位？$`r=2`$ 时能否对任意有理对角型目标去除固定缩放？原两比特异或的 $`4/\sqrt Q`$ 严格误差问题也没有由此解决。

**来源与分工**　沿用[降秩比例论文](Rank-Saving-Law.md)的双重误差模型、分块恒等式和下界。JA20261201 提出研究目标，GPT 完成推导、编程和起草。不主张首创。

# 三阶正交拉丁方的四阶张量：在每一档精度下从九项压到七项

> 这是早期的七项构造。本文证明给出的张量恰需七项。[后续精确秩论文](OLS3-Exact-Rank.md)另给出各档精度通用的六项构造，并证明 q ≥ 3 时六项最优。

**研究笔记 · JA20261201 与 GPT · 2026-12-21**  
**已证明的是七项构造，以及对这一个构造的最优性；尚未证明所有合格构造都至少需要七项。** 未经同行评审，未做 Lean 形式化，无优先权声明。

## 1. 原问题
用模 3 的坐标 $`i,j,k,l`$，取两张正交拉丁方 $`k=i+j`$ 和 $`l=i+2j`$。它们合起来是一张四阶表 $`T`$：在上述九个位置为 1，其余位置为 0。由于任意两个坐标都确定原来的 $`i,j`$，三种“两轴对两轴”展开全是 $`9\times9`$ 置换矩阵。因此精确复 CP 秩至少为 9，按九个非零格逐项写出又至多为 9。

给定 $`Q=2^q`$，$`q\ge1`$，求所有

```math
QA \text{ 逐项为整数},\quad A=T+QB+E,\quad B \text{ 逐项为整数},\quad \|E\|_F\le 3/Q
```

的 $`A`$ 中最小复 CP 秩 $`m(q)`$。整除误差 $`B`$ 无高度限制。秩一项是一个四向量外积，必须是**同一个** $`A`$ 满足所有展开。这里 $`\|T\|_F=3`$。

**结论。** 每个 $`q\ge1`$ 都有一个显式有理七项解。这个特定解的复 CP 秩也恰为 7。对所有 $`q\ge3`$，一般的最优值满足 $`5\le m(q)\le7`$。

## 2. 七项构造
先把第四坐标换成 $`-l`$（置换不改变原问题）。记第一坐标为 $`i`$ 的三阶切片为 $`T_i`$，它的三个非零格是 $`(j,j+i,j-i)`$。设

```math
A_0=T_0,\quad V=T_1+QT_2,\quad A_1=V,\quad A_2=V/Q .
```

于是 $`QA`$ 是整数。高切片多出来的部分是 $`QT_2`$，属于允许的整数倍修正；低切片剩余误差是 $`T_1/Q`$，故 $`\|QE\|_F^2=3\le9`$。令 $`u=e_1+e_2/Q`$，则

```math
A=(e_0-u)\otimes T_0+u\otimes (T_0+T_1+QT_2).
```

第一部分恰可用三项。对第二部分，把第三、第四坐标分别再平移 $`-2,+2`$，使 $`T_2`$ 变为三阶对角张量，且保持索引和为零。$`T_0+T_1+T_2`$ 在所有索引和为零的三元组上等于 1。因此待分解的对称张量在三相等处为 $`Q`$，在全异处为 1，其余为 0。相应三次式是

```math
Q(x^3+y^3+z^3)+6xyz.
```

设 $`s=x+y+z`$，$`t=-1/(Q+2)`$。直接展开得到

```math
(1+2t)(x^3+y^3+z^3)-6txyz
 =\sum_{a\in\{x,y,z\}} (a+ts)^3-(t+3t^2+3t^3)s^3 .
```

两边乘以 $`Q+2`$，即得到所需三次式的四立方分解。一个有理系数乘一次线性形式的立方就是一项有理三重外积（系数分配到其中一轴即可）；对称张量与其对角三次式在特征零中一一对应。逆置换回原坐标即可得到所述七项。此证明对所有 $`q`$ 一次成立。

## 3. 为什么这个解本身不能再少一项
仍取第四索引变号后的坐标，用 $`s=e_0,t=e_1+e_2/Q`$ 作第一轴有效空间的基。将第 1、2 轴界定为输入，第 3、4 轴为输出。展开的输出像为

```math
V=\langle E_{jj},G_j: j=0,1,2\rangle,\qquad G_j=E_{j+1,j-1}+Q E_{j-1,j+1}.
```

六个矩阵的支撑互不相交，分别对应的输入向量是 $`s\otimes e_j`$、$`t\otimes e_j`$。故此展开的矩阵秩恰等于 6。可以限制第一轴到二维有效空间：投影回该空间不增加分解长度。

$`V`$ 中的非零秩一矩阵只有两型：(i) 单一对角格；(ii) 支撑在某一条边（删去某个 $`j`$ 的主 $`2\times2`$ 块），块内的四个格均非零。事实上 $`V`$ 的异位非零格总是成对出现；对 $`ab^t`$，这迫使两侧向量的支撑相同。若三个坐标都出现，则沿有向三角形轮乘异位元素之比一方面等于 1，另一方面等于 $`Q^3`$ 或其倒数，不可能。

假设有六项分解。由于展开秩已是六，这些项的六个输出矩阵是 $`V`$ 的基，六个输入向量也线性独立。记输入为 $`L_r=(a_rs+b_rt)\otimes w_r`$。按三条边给第二型分组，每组大小 $`n_j\ge1`$；其余有 $`m`$ 个单点型。比较第 $`j`$ 组覆盖的异位格，得到 $`\sum_{r\in j}c_r L_r=t\otimes e_j`$，所有 $`c_r\ne0`$。因此 $`W_j=\langle a_rw_r:r\in j\rangle`$ 的维数至多 $`n_j-1`$；单点组每项对应空间 $`\langle a_rw_r\rangle`$ 至多一维。所有这些空间合起来生成三维（六个输入是基），而维数上界之和为 $`\sum_j(n_j-1)+m=3`$，所以各组均达到上界且为直和。

若某个 $`n_j\ge2`$，则该组所有 $`a_r\ne0`$：否则取一个 $`a_r=0`$ 就给出一条只涉及一个指标的关系，和上述所有系数非零的关系线性独立。故所有 $`w_r`$ 均落在 $`W_j`$，取边关系的 $`t`$ 分量即有 $`e_j\in W_j`$。但 $`E_{jj}`$ 的目标 $`s`$ 分量也是 $`e_j`$，而第 $`j`$ 组没有任何 $`jj`$ 格，故 $`e_j`$ 在其余各组之和，违背直和。于是三组各仅一项，它们的输入分别正比 $`t\otimes e_j`$。另外三项只可能是一格一个对角格，且格 $`kk`$ 的单点项输入的 $`s,t`$ 分量均沿 $`e_k`$（由目标 $`s`$ 分量确定）。对于任意 $`k`$，另外两条边在 $`kk`$ 格投下两个非零的 $`t`$ 分量，分别沿两个不同的 $`e_j`$、$`j\ne k`$，无法由该单点抵消。而目标 $`t`$ 分量为零。矛盾，故该构造恰为七项。

## 4. 所有合格近似的下界
在任意一种两轴对两轴展开内，仍记张量为对应矩阵，$`P`$ 为 $`T`$ 的置换矩阵。设 $`X=QA`$、$`D=QE`$；则 $`D`$ 为整数且 $`\|D\|_F^2\le9`$，$`X=D+QP+Q^2B`$。若 $`\mathrm{rank}_{CP} A\le4`$，则 $`X`$ 的每个五阶子式为零，$`D\equiv X\pmod Q`$，所以 $`D`$ 的每个五阶子式都是 $`Q`$ 的整数倍。但任意此种子式的绝对值至多 $`(9/5)^{5/2}<5`$（五个奇异值平方的和不超过 9）。若 $`Q\ge8`$，它们只能全为零，故 $`\mathrm{rank}D\le4`$。另一方面 $`P+QB`$ 模 2 仍是置换矩阵，实秩为 9；而 $`Q(P+QB)=X-D`$ 秩至多 8，矛盾。

## 5. 后续：三个展开共用的排除条件
假设某个固定 $`r`$ 在无界精度序列上可达。由于 $`D`$ 整数且平方和至多 9，可取子列使其不变。对三种展开各令 $`M=D P^{\mathsf T}`$。一个必要条件是同时满足

```math
\mathrm{rank}(M)-\mathrm{rank}(M^2)\ge9-r .
```

证明：令 $`d=\mathrm{rank}M`$，选固定有理可逆行、列变换把 $`M`$ 化为左上可逆块，其余为零。将对应展开写成 $`XP^t=M+QI+O_2(Q^2)`$，这里余项除以 $`Q^2`$ 后各项二进绝对值有界。消去左上块，下方 Schur 补除以 $`Q`$ 后在二进意义下趋向于 $`I`$ 诱导的 $`\ker M\longrightarrow\mathrm{coker}M`$。一次非零子式最终非零，因此 $`r`$ 至少为 $`d`$ 加上此映射的秩，即 $`9-\dim(\ker M\cap\mathrm{im} M)`$。结论来自 $`\dim(\ker M\cap\mathrm{im} M)=d-\mathrm{rank}(M^2)`$。这只是必要条件，不能当作充分性证书。

**未决。** 当 $`q\ge3`$ 时，是否存在**不同于本文构造**的五项或六项解？三个展开的约束不能各自选不同的残差。复算脚本逐格检查七项有理分解以及每个分组的展开秩；对有限精度的测试不是一般下界证明。

## 6. 复算与引用

运行 `python3 verify_ols3_seven_terms.py`，只需 Python 标准库。程序从原始拉丁方定义重新生成张量，用有理数验证七项分解在全部 81 个格子上逐项相等，并核对网格、残差能量和三种展开。在 $`q=1,2,3,4,7,16,60,120`$ 时结果一致：原表的三个展开秩均为 9，见证的三个展开秩均为 6；不过它本身需要 7 项，第 3 节解释了差别。没有用浮点拟合证明下界。一般 $`q`$ 的依据是第 2 节恒等式，而非测试外推。

**背景文献。** 拉丁方张量的三种置换展开是既有结构，不是本文发现；本文给出的是以上特定双重误差问题的显式七项近似及界。
1. S. A. Rather et al., [Thirty-six entangled officers of Euler: Quantum solution to a classically impossible problem](https://arxiv.org/abs/2104.05122), §I 及式 (1) 对正交拉丁方与四阶张量的说明。
2. OpenAI, [Arithmetic tensor geometry](https://github.com/openai/math/tree/main/preprints/Arithmetic-tensor-geometry-December-11-2026), 模型背景。本文的具体七项恒等式与下界在正文中独立证明，不以该仓库的其他猜想为前提。

**English title and abstract.** *A uniform seven-term rational approximation to the order-three orthogonal Latin-square tensor.* For the four-way incidence tensor of the pair $`i+j,i+2j`$ modulo three, the exact complex CP rank is nine. Under matched dyadic denominator and unbounded integral corrections, with relative Frobenius error at most one grid step, a uniform construction attains rank seven. We prove that this witness itself cannot have rank six, and that the minimum over all admissible arrays lies between five and seven for $`q\ge3`$. No global optimality or priority is claimed.

```bibtex
@misc{ja20261201_gpt_ols3_seven_2026,
  author = {JA20261201 and GPT},
  title = {A Uniform Seven-Term Rational Approximation to the Order-Three Orthogonal Latin-Square Tensor},
  year = {2026},
  note = {Independent research note; not peer reviewed}
}
```


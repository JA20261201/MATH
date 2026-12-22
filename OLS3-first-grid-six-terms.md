# 三阶正交拉丁方张量：最粗精度下的六项构造

> 这是第一档精度的早期构造。[后续精确秩论文](OLS3-Exact-Rank.md)已排除四项解，第一档的最少项数缩小到五或六。下文保留当时的证明和界限。

**JA20261201 与 GPT · 2026-12-21**  
独立研究笔记，未经同行评审；不主张优先权。

**结果。** 对《三阶正交拉丁方的四阶张量：在每一档精度下从九项压到七项》的同一问题，当 $`q=1`$、即 $`Q=2`$ 时，可以进一步压到**六项**。以下给出的有理张量恰好需要六项，且其三种平衡展开秩都只有 5。尚不能排除别的张量在这一档达到 4 或 5 项。本笔记不声称更高精度也能做到六项。

## 1. 问题和结果

用模 3 下的坐标 $`i,j,k,l`$，取 $`T_{ijkl}=1`$ 当且仅当 $`k=i+j,l=i+2j`$，其他格为零。令 $`m(q)`$ 为所有满足

```math
QA\text{ 逐项为整数},\qquad A=T+QB+E,\quad B\text{ 逐项为整数},\quad \|QE\|_F^2\le9,\qquad Q=2^q
```

的张量中最小的复 CP 秩。每项是一个四向量外积。原张量三个平衡展开均为 $`9\times9`$ 置换矩阵，故精确复 CP 秩为 9。这里证明 $`4\le m(1)\le6`$，并证明下面的见证本身秩恰为 6。

## 2. 六项有理构造

先把末轴坐标换成 $`l'=-l`$。第 $`i`$ 个三阶切片 $`T_i`$ 的三个非零格为 $`(j,j+i,j-i)`$。令 $`P_0=e_0\otimes e_0\otimes e_0`$，取

```math
A_0=T_0-P_0,\qquad V=T_1+2T_2+8P_0,\qquad A_1=V,\qquad A_2=V/2.
```

逐项比较三切片，整数修正 $`2B`$ 可取 $`(0,\ 2T_2+8P_0,\ 4P_0)`$，残差 $`E=(-P_0,0,T_1/2)`$。所以 $`2A`$ 逐项为整数，且 $`\|2E\|_F^2=4+3=7\le9`$。

令 $`u=e_1+e_2/2`$，重写为

```math
A=(e_0-u)\otimes A_0+u\otimes F,\qquad F=A_0+V.
```

第一部分有两项。对 $`F`$ 的三个轴分别施加

```math
\mathrm{diag}(1,2,2),\qquad \mathrm{diag}(1/2,1,1),\qquad \mathrm{diag}(1/2,1,1).
```

这是三个可逆有理变换。由非零格坐标直接算得：$`i=0`$ 型的权重 $`(8,1,1)`$ 变为 $`(2,2,2)`$，$`i=1`$ 型权重仍为 1，$`i=2`$ 型权重仍为 2。再将后两个轴的索引平移 $`-1,+1`$，使 $`i=1`$ 型落到三阶对角线上。此时 $`F`$ 对称：全相等格为 1，全异格为 2，其余为零。对应三次式为 $`x^3+y^3+z^3+12xyz`$。写 $`s=x+y+z`$，展开即有

```math
x^3+y^3+z^3+12xyz
=5\sum_{a\in\{x,y,z\}}\bigl(a-2s/5\bigr)^3+(14/25)s^3.
```

特征零下，对称张量由它的三次式唯一决定。因此右边给出四个有理外积。撤销索引平移和对角变换，得到 $`F`$ 的四项分解，进而得到 $`A`$ 的六项分解。

## 3. 这个见证为什么不能用五项

把前两轴作输入、后两轴作输出。记 $`E_{ab}`$ 为矩阵单位，且 $`G_j=E_{j+1,j-1}+2E_{j-1,j+1}`$。张量写成 $`e_0\otimes A_0+u\otimes V`$，故展开的像是

```math
W=\langle E_{11},E_{22},G_0+8E_{00},G_1,G_2\rangle
```

且维数为 5：五个输出向量支撑互不相交，输入向量也线性独立。

若一个非零秩一矩阵 $`ab^{\mathsf T}`$ 属于 $`W`$，它的异位支撑关于转置对称，所以 $`a,b`$ 有相同支撑。事实上，任取 $`i`$ 只在其中一个支撑，再取 $`j`$ 在另一个支撑，就会出现只有一个方向的异位非零格，矛盾。若支撑包含全部三个指标，循环乘三个有向异位比，在秩一式中结果为 1，在 $`W`$ 中则为 $`2^3`$ 或其倒数。这不可能。因此支撑最多有两个指标。

然而，若 $`G_0+8E_{00}`$ 的系数非零，则 $`(1,2),(2,1),(0,0)`$ 同时非零，需要三个指标。故 $`W`$ 中所有秩一矩阵都落在系数为零的真子空间，不能生成 $`W`$。若 $`A`$ 有五项 CP 分解，由于展开矩阵秩已为 5，五项输出的秩一矩阵必须恰好生成 $`W`$。矛盾。于是见证的复 CP 秩恰为六。

## 4. 全局下界与未决边界

$`Q=2`$ 时，取任意平衡展开并记 $`X=2A`$、$`D=2E`$，于是 $`D=X-2U`$，$`U=T+2B`$ 为整数矩阵且模 2 可逆。若 $`A`$ 的复 CP 秩至多 3，则 $`X`$ 的矩阵秩至多 3。在 $`D`$ 的任意六阶子式中，逐列展开 $`X-2U`$。非零项至多三列来自 $`X`$，故每项都被 $`2^3`$ 整除。另一方面，该子式的绝对值至多 $`(9/6)^3<8`$，因为它的六个奇异值平方和至多 $`\|D\|_F^2\le9`$。所以所有六阶子式为零，$`\mathrm{rank}D\le5`$。这与 $`2U=X-D`$ 的秩为 9 矛盾。故 $`m(1)\ge4`$。

结论仍有间隔：$`4\le m(1)\le6`$。第 3 节**仅**排除对本文见证的五项分解，不排除其他合格近似有四项或五项。

## 5. 复算及背景

运行 `python3 verify_ols3_first_grid_six_terms.py`；仅需要标准库。程序以精确有理数逐格核对六项分解、误差平方、三个展开秩及第 3 节的五个输出基矩阵。这些检查不是 Lean 形式化证明；全局下界和见证的严格下界由上文论证。

背景：[七项构造](OLS3-seven-terms.md)；[OpenAI, Arithmetic tensor geometry](https://github.com/openai/math/tree/main/preprints/Arithmetic-tensor-geometry-December-11-2026) 提供双重误差模型背景，不是本构造的前提。

**English title and abstract.** *A six-term rational approximation to the order-three orthogonal Latin-square tensor at the first dyadic grid.* At $`Q=2`$, a rational six-term witness satisfies the matched two-error conditions at squared scaled error 7. We prove that this witness has complex CP rank exactly six, although each balanced flattening has rank five. The optimal rank over all admissible tensors is bounded between four and six.

```bibtex
@misc{ja20261201_gpt_ols3_six_first_grid_2026,
  author = {JA20261201 and GPT},
  title = {A Six-Term Rational Approximation to the Order-Three Orthogonal Latin-Square Tensor at the First Dyadic Grid},
  year = {2026},
  note = {Independent research note; not peer reviewed}
}
```

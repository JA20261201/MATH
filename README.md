# 算术张量几何与双重误差下的张量秩

**共同作者　JA20261201 与 GPT**

## 最新结果 · 四阶正交拉丁方：3 位起最小秩为 6

**[论文与完整计算辅助证明](OLS3-Exact-Rank.md)** · [原始复算包](OLS3-Reproduction.zip) · [Lean 证书与独立核查](OLS3-Verification.zip) · [验收范围](FORMAL-VERIFICATION.md#ols3)

令 $Q=2^q$。同一固定整数网格与双重误差预算下，每个 $q\ge1$ 都有六项构造；每个 $q\ge3$ 的最小复 CP 秩恰为 **6**。$q=1,2$ 仍只知 **5 至 6**；第二档的四个残差候选轨道不是四个五项解。

六项构造及部分下界检查已通过 Lean 4.37.0。下界的上游枚举及其完备性推导仍不是端到端 Lean 证明。独立研究，未经同行评审。

## 历史记录 · 四阶拉丁方的早期阶段结果

- [第一档二进制精度的六项构造](OLS3-first-grid-six-terms.md) · [逐格复算](verify_ols3_first_grid_six_terms.py)。特定见证恰为秩 6，**全局最优还未确定**。
- [有限精度的展开下界与二阶反例](OLS3-finite-balanced-cut-criteria.md) · [复算共享系数的奇偶矛盾](verify_ols3_finite_balanced_cut_example.py)。从 $q=3$ 起的有限筛选条件不是充分条件。
- [三个展开同为秩 6 仍不够](OLS3-Residue-Class-Obstruction.md)。严格排除一个固定残差下的整类整数修正，不是一般下界。
- [六点 Pasch 交换：固定份数的双重误差分离](Pasch-Trade-Fixed-Power-Two-Error.md)。独立方向；份数趋于无穷时的结论未解决。

以上是独立研究笔记，未经同行评审，未做 Lean 形式化。

## 新研究 · 两张三阶正交拉丁方：从 9 项降到 7 项

**[定理与证明](OLS3-seven-terms.md)** · [精确复算脚本](verify_ols3_seven_terms.py) · 研究笔记，未经同行评审

原四阶张量的复 CP 秩是 9。双重误差下，每个 $q\ge1$ 都有显式有理七项构造，这个构造本身的秩恰为 7。对 $q\ge3$，所有合格近似的最小秩在 **5 到 7** 之间；本结果不排除另有五项或六项近似。

## S₃ · 二进制精度至少 16 位时，最小秩恰为 6

**[阅读完整证明](S3-Matched-Two-Error-Rank.md)** · [原渐近复算包](S3-Rank-Reproduction.zip) · [16 位门槛证明](S3-Precision-Threshold-16.md) · [门槛复算包](S3-Precision-Threshold-16-Reproduction.zip) · [Lean 构造证书](S3SixTerm.lean) · 计算辅助研究预印本，未经同行评审

普通复秩为 9。令 $Q=2^q$，约束近似张量逐项落在 $1/Q$ 网格，允许扣去 $Q$ 的任意整数倍修正，剩余相对 Frobenius 误差不超过 $1/Q$。显式构造在每个 $q\ge1$ 都只用 6 项；新附录给出了明确的充分门槛：**每个 $q\ge16$，最小秩恰为 6**，未证明 16 最低。Lean 核验了六项构造的逐系数恒等式和误差项计数；下界及门槛仍是计算辅助证明，未做 Lean 形式化。

## 圆锥曲线 · 三项够不够，为什么取决于两个平方数？

*Conics and two-error tensor rank* · v1.1 · **独立研究，未经同行评审**

**[阅读新版论文（PDF）](Conics-and-Two-Error-Rank-v1.1.pdf)** · [新版 LaTeX 源码](Conics-and-Two-Error-Rank-v1.1.tex) · [三篇论文的 Lean 证明包](MATH-Lean-proofs.zip) · [形式化范围与复验说明](FORMAL-VERIFICATION.md) · [原 v1.0（PDF）](Conics-and-Two-Error-Rank.pdf)

固定一张整数张量 $T_d=(e_{01}+d e_{23},e_{02}+e_{13},e_{03}-e_{12})$，其中 $d$ 为正整数，令 $Q=2^q$。每个近似值须落在二进制网格上。每个位置允许扣去 $Q$ 的任意整数倍，整张表剩下的相对 Frobenius 误差不超过 $1/Q$。

当 $Q>(2d^2+10)^2/2$ 时，最少乘积项数恰为：$d$ 是两个整数的平方和时为 **3**，否则为 **4**。新版把旧版的充分门槛降低；没有声称它是最优门槛。三项、四项的结论也适用于实数、复数和复边界秩。

对满足非退化条件的一般交替张量，做适当的整数倍缩放后，判据变成对应圆锥曲线是否有有理点。这个更一般的结论是对固定缩放、足够大精度而言，并不声称缩放总可以取 1。

原版的[数值复算脚本](check_conics.py)仍可单独使用。形式化覆盖范围与尚未解决的问题见[复验说明](FORMAL-VERIFICATION.md)。不主张首创。

## 异或张量降秩时，精度和修正量如何取舍？

*Height, error and fractional precision for XOR tensors* · 2026 年 12 月 21 日 · 研究草稿，未经同行评审

**[阅读论文（PDF，11 页，含中文导读）](XOR-Height-Tradeoff.pdf)** · [下载 LaTeX 源码、Python 验证脚本与复算说明（ZIP）](XOR-Height-Tradeoff-source.zip)

两比特异或表精确表示需要 4 个乘积项。若只用 3 项，每个位置可以先扣去 $Q=2^q$ 的整数倍，再计算整张表的相对误差。如果限制这些倍数的大小，相对误差能降到什么量级？

固定比特数 $n\ge 2$，令 $D=2^n$。设近似表 $A$ 交换两个输入后保持不变，$QA$ 逐项为整数。记整数倍数的最大绝对值为 $H$（最低取 1），扣除修正后的相对 Frobenius 误差为 $\varepsilon$。当 $H\le 10Q^{1/3}$ 且 $q\to\infty$ 时，稿中给出以下结果。

- **秩**　若要求误差趋于零，秩最多可降低 25%。文中的构造恰好把秩从 $D$ 降到 $3D/4$。
- **误差**　把秩限制在 $3D/4$ 以内，最小相对误差为 $\Theta_n(Q^{-1/3})$。显式构造和下界证明给出相同的量级。
- **精度**　在上述秩限制下再要求 $\varepsilon\le 2Q^{-1/3}$，使 $2^p A$ 逐项为整数所需的最少二进制小数位数为 $p_{\min}=2q/3+O_n(1)$。

**仍待解决的问题**　前一篇手稿把误差上限收紧到 $\varepsilon\le 4/\sqrt Q$，转而求满足该要求的最小 $H$。在两比特、输入对称、秩至多为 3 的情形下，新稿对充分大的 $q$ 给出 $cQ^{3/8}\le H_{\min}\le Q/8$，其中 $c>0$ 与 $q$ 无关。最优增长指数仍未确定。

## 前序研究

> **[异或张量降秩需要多大的整数修正？](Height-Rigidity.pdf)** · 2026 年 12 月 21 日 · 研究草稿，未经同行评审
>
> 上一篇异或张量手稿把两比特异或表的秩从 4 降到了 3。这篇研究降秩所需的整数修正有多大。令 $Q=2^q$，把整数乘数的最大绝对值记为 $H$（最低取 1）。在 $QA$ 为整数张量、扣除修正后的相对误差不超过 $4/\sqrt Q$ 时，稿中推导出 $H=\Omega(Q^{1/6})$。若近似张量的前两个输入对称，下界提高到 $\Omega(Q^{1/3})$。最优增长指数仍待确定。
>
> [中文导读与英文证明（PDF）](Height-Rigidity.pdf) · [LaTeX 源码、验证脚本与复算说明（ZIP）](Height-Rigidity-source.zip)

> **后续研究 · [双重误差下异或张量的秩可以降低四分之一](XOR-Tensor-Rank-at-Equal-Precision.md)**
>
> 这篇续稿回答了本文第 5 节的问题。当 $b=q$ 且 $q\ge 7$ 时，对至少两位的异或表，所有切片可以共用一套分解，所需的秩比精确表示低 25%。
>
> **续稿 v1.1** 将两比特情形的误差预算上限从 $1/12$ 提高到 $5/32$（15.625%）。当 $q\ge 8$ 且 $\eta_q\le\varepsilon\le 5/32$ 时，最小秩恰好为 3。这里 $\eta_q$ 是构造实际达到的相对误差，定义见续稿定理 1。
>
> [中文导读与英文全文（PDF）](XOR-Tensor-Rank-at-Equal-Precision.pdf) · [验证脚本（Python）](verify_xor_rank.py) · [Lean 定理 1 的验证范围](FORMAL-VERIFICATION.md#xor)

## 双重误差下拉丁方张量的秩稳定性

**Independent research note · 21 December 2026 · Version 1.0**

**Contributions.** The submitting author proposed investigating applications of arithmetic tensor geometry to conjectures and alternative proofs. ChatGPT selected the tensor problem, developed the argument and drafted the text. This independent draft has not undergone peer review. See [the Lean proof coverage](FORMAL-VERIFICATION.md#latin-square) for Theorem 1 and Corollary 3. No priority claim is made.

## Abstract

A Latin square of order $D$ defines a tensor with $D$ permutation matrices as its slices. We study approximants with denominator dividing $2^b$ under two simultaneous errors, one small in relative Frobenius norm and one entrywise divisible by $2^q$. If the first error tends to zero and $b/q$ tends to zero, every such approximant has complex tensor rank at least $(1-o(1))D$. The proof compares divisibility and size for a single nonzero minor. For tensor powers of a finite abelian group table the bound is asymptotically sharp, including the leading factor. A two-dimensional example illustrates why the denominator matters.

## 1. The model

The two-error problem in OpenAI's *Arithmetic tensor geometry* [1] motivates the following question. How much rank can one save by permitting a small real perturbation together with an arbitrarily large multiple of a prescribed power of two?

Let $L$ be a Latin square of order $D$. Each symbol occurs once in each row and column. Set

$$
T_{ijk}=\mathbf 1_{\{L(i,j)=k\}},\qquad 1\le i,j,k\le D.
$$

Each slice with fixed $k$ is a permutation matrix, so $\lVert T\rVert_F=D$. Here the Frobenius norm is the square root of the sum of squared absolute entries. Write $R(A)$ for complex tensor rank, the least number of products $u\otimes v\otimes w$ summing to $A$.

For integers $q\ge1$, $b\ge0$ and a real number $0\le\varepsilon<1$, call $A$ admissible if, entrywise,

$$
A\in 2^{-b}\mathbb Z^{D\times D\times D},\qquad
A=T+E+2^q B,\qquad B\in\mathbb Z^{D\times D\times D},
\qquad \lVert E\rVert_F\le\varepsilon D.
$$

There is no size restriction on $B$. Only the entries of the final array $A$ face the denominator restriction. Its rank decomposition may use arbitrary complex coefficients.

## 2. Main result

**Theorem 1.** Every admissible $A$ satisfies

$$
\frac{R(A)}{D}\ \ge\,
\frac{q(1-\varepsilon^2)-(\varepsilon+\varepsilon^2/2)/\ln 2}{q+b}.
$$

In particular, along any sequence with $D\to\infty$, $\varepsilon\to0$ and $b/q\to0$, one has $R(A)\ge(1-o(1))D$. The assertion is uniform over the Latin squares. The finite bound may be vacuous for large errors.

The distinction between a leading factor and an exponent matters here. For $D=d^n$, the weaker bound $d^{n-o(n)}$ would allow a loss by a factor of $n$. Theorem 1 rules out even a fixed positive fractional saving relative to $D$ in the stated limit.

### 2.1. A matrix estimate

**Lemma 2.** Suppose $M=I_D+F+2^q C$, with $2^b M$ and $C$ integral and $\lVert F\rVert_F\le\varepsilon\sqrt D$. Then $r=\mathrm{rank}_{\mathbb C}M$ satisfies the bound in Theorem 1 with $r$ in place of $R(A)$.

**Proof.** Write $N=M-2^q C=I_D+F$ and $s=\mathrm{rank}\,N$. On the kernel of $N$, the operator $F$ acts as minus the identity. Extending an orthonormal basis of this kernel to the whole space gives

$$
D-s\le\lVert F\rVert_F^2\le\varepsilon^2D.
$$

Thus $s>0$. Choose any nonsingular $s\times s$ submatrix $U$ of $N$.

**Divisibility.** Expand $\det U$ multilinearly in the columns of the corresponding submatrices of $M$ and $-2^q C$. A term using $j>r$ columns from $M$ vanishes by linear dependence. Each remaining term belongs to $2^{q(s-j)-bj}\mathbb Z$, since each column from $M$ has denominator dividing $2^b$. These additive subgroups are nested, so

$$
0\ne\det U\in 2^{qs-(q+b)r}\mathbb Z,\qquad
|\det U|\ge 2^{qs-(q+b)r}.
$$

This holds even when the exponent is negative.

**Size.** The arithmetic–geometric mean inequality for the squared singular values of $U$ gives

$$
|\det U|\le
\left(\frac{\lVert U\rVert_F}{\sqrt s}\right)^s
\le\left((1+\varepsilon)\sqrt{D/s}\right)^s.
$$

Using $\ln(1+x)\le x$ and $s\ln(D/s)\le D-s$ yields

$$
\ln|\det U|
\le s\varepsilon+\frac{D-s}{2}
\le D(\varepsilon+\varepsilon^2/2).
$$

Combining both estimates and substituting $s\ge(1-\varepsilon^2)D$ proves the lemma. $\square$

### 2.2. Passing to a slice

**Proof of Theorem 1.** Write $E_k$ for the slice of $E$ at index $k$. Since

$$
\sum_{k=1}^D\lVert E_k\rVert_F^2\le\varepsilon^2D^2,
$$

some $k$ has $\lVert E_k\rVert_F\le\varepsilon\sqrt D$. Select this slice after seeing the error. A column permutation turns $T_k$ into $I_D$ and preserves both the norm and the arithmetic constraints. Lemma 2 now applies to the permuted slice of $A$. Each simple tensor contributes a matrix of rank at most one to that slice, so $R(A)\ge\mathrm{rank}\,A_k$. $\square$

## 3. Sharpness for finite abelian groups

**Corollary 3.** Let $G$ be a finite abelian group of order $d\ge2$, written additively, and let $T_G(x,y,z)=\mathbf 1_{\{x+y=z\}}$. Fix sequences $\varepsilon_n\to0$ and $b_n/q_n\to0$ as in Section 1. Let $m_n$ be the minimum admissible rank for $T_G^{\otimes n}$, grouping corresponding legs. Then

$$
\lim_{n\to\infty}\frac{m_n}{d^n}=1,\qquad
\lim_{n\to\infty}m_n^{1/n}=d.
$$

**Proof.** The grouped tensor is the table of $H=G^n$, a Latin square of order $D=d^n$. Theorem 1 supplies the lower bound. For the upper bound, character orthogonality gives

$$
T_H(x,y,z)=\frac1D\sum_{\chi\in\widehat H}
\chi(x)\chi(y)\overline{\chi(z)}.
$$

There are $D$ simple tensors in this sum. The table itself is integral and admissible with both errors zero. Hence $m_n\le D$, proving both limits. $\square$

For a nonabelian group, the same lower bound holds because its table is Latin. The character expansion into $D$ one-dimensional terms is specific to the abelian case. Group tensor rank is studied more generally in [2].

## 4. A boundary example

Take $q=b\ge1$. The matrix

```math
M=\begin{pmatrix}1&2^q\\2^{-q}&1\end{pmatrix}
=I_2+2^q\begin{pmatrix}0&1\\0&0\end{pmatrix}
+\begin{pmatrix}0&0\\2^{-q}&0\end{pmatrix}
```

has determinant zero and rank one. Repeating this block along the diagonal gives rank $D/2$ for every even $D$, with relative Frobenius error $2^{-q}/\sqrt2$ after removing the integral multiple of $2^q$. As $q\to\infty$, the matrix bound tends to $1/2$ as a fraction of $D$, exactly the ratio attained here. This shows why a denominator hypothesis matters in Lemma 2. The example makes no claim about simultaneous low tensor rank across all Latin square slices.

## 5. Scope and open question

The original geometric motivation is to view a permutation slice as a shared index between two points. The determinant argument gives a self-contained proof for this special case and requires no unverified result from [1]. It does not address the full multi-point theorem, establish Strassen's asymptotic rank conjecture or determine the matrix multiplication exponent.

**Question.** For the addition table of $(\mathbb Z/2\mathbb Z)^n$, can admissible tensors have rank at most $(1-c)2^n$ for a fixed $c>0$ when $b_n=q_n\to\infty$ and $\varepsilon_n\to0$? A matrix construction alone leaves a compatibility issue. All slices must arise from the same short tensor decomposition.

## References

1. OpenAI. [*Arithmetic tensor geometry*](https://github.com/openai/math/tree/main/preprints/Arithmetic-tensor-geometry-December-11-2026). Preprint, 11 December 2026. The two-error model in the abstract motivated Section 1.
2. Boris Alexeev, Michael Forbes and Jacob Tsimerman. [*Tensor Rank: Some Lower and Upper Bounds*](https://arxiv.org/abs/1102.0072). arXiv:1102.0072, 2011.



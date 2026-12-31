# The exceptional ternary precision: a real five-term witness and a one-cut lower bound

**Research note. Not peer reviewed.** No large search is needed to accept either half of this theorem.

Let \(T_{abcd}=[c=a+b,\ d=a+2b\;(\bmod 3)]\) for \(a,b,c,d\in\{0,1,2\}\). An admissible integer tensor is \(X=R+3T+9B\), where R,B are arbitrary integer tensors, except \(\sum R_i^2\le9\). The minimum ordinary real or complex CP rank and the minimum real or complex border CP rank are all **5**. The two claims below are stronger than a witness-specific rank computation.

## A literal five-term construction

Put \(g(t)=t^3-3t+1\), \(m=(2,2,1,0)\), and \(e_m=e_2\otimes e_2\otimes e_1\otimes e_0\). Write \(v_1 v_2 v_3 v_4\) for an ordered outer product, not a symmetric power. Use these four constant and four polynomial vectors (entries follow original labels 0,1,2):

| slot | constant uᵢ | polynomial vᵢ(t) |
|---|---|---|
| 1 | (1,7,−3) | (1, 2+8t−t², −3+6t−3t²) |
| 2 | (1,0,12) | (1, 1+t−t², 12t+3t²) |
| 3 | (1,−3,1) | (1, 3−3t−3t², −1+t+t²) |
| 4 | (6,1,1) | (6−6t+3t², 1, t) |

Then
\[
  X=3e_m+u_1u_2u_3u_4-\sum_{g(\rho)=0}
  \frac{v_1(\rho)v_2(\rho)v_3(\rho)v_4(\rho)}{3\rho^2-3}.
\]
Each of the intervals (−2,−1), (0,1), (1,2) brackets a root. They are distinct and simple, so the formula is a sum of five **real** simple tensors.

The formula is integer-valued, not a floating-point fit. For any integer polynomial w, the coefficient of t² in its degree-<3 remainder modulo the monic g is \(\sum_{g(\rho)=0}w(\rho)/g'(\rho)\), by Lagrange interpolation (the leading coefficient of each Lagrange basis polynomial is 1/g′(ρ)). Thus each cell is 3[e=m] plus the rational-product entry minus an integral remainder coefficient.

Number the cells by p=27a+9b+3c+d. In their given order, the nine nonzero entries of the residual are
\[
(1,2,10,11,17,28,29,34,37)\longmapsto(1,1,1,-1,-1,-1,-1,-1,1).
\]
Entrywise calculation gives \(X_p-R_p-3T_p\in9\mathbb Z\) at all 81 positions, with \(\max_p|B_p|=288\) and \(\sum R_p^2=9\). For example p=75 has T=1,R=0, rational product 648, cubic remainder coefficient −1944, hence X=3+648+1944=2595=3+9·288. The full exact table is `Q3-certificate-81.csv`. Running `python3 -B verify_q3.py` independently recomputes and checks every row; it uses integer polynomial arithmetic only (and rational Gaussian elimination for the optional three rank-five cuts).

**Equivalent quartic discovery representation.** In A=ℤ[t]/((t−1)g), let λ(c₀+c₁t+c₂t²+c₃t³)=c₀+c₁+c₃. On the two sorted labels other than mᵢ put 1 and Uᵢ; on label mᵢ put 3Aᵢ. The four pairs have the following ascending coefficient lists:

| i | Uᵢ | Aᵢ |
|---|---|---|
|1|(4,2,−1,2)|(0,−1,−1,1)|
|2|(2,−2,−1,1)|(1,1,1,1)|
|3|(−1,1,1,0)|(1,−1,−1,0)|
|4|(0,1,0,0)|(1,1,1,−1)|

Apply λ entrywise to the product and add 3eₘ. The factor at t=1 is exactly u; the remainder modulo g equals v. Indeed λ(w)=w(1)−[t²](w mod g), as checking 1,t,t²,t³ shows. Thus this is precisely the same tensor as the displayed five-term sum. The quartic has discriminant 81 and reduces modulo three to (t−1)(t+1)³. Its useful threefold collision in the residue field does **not** make the cubic inseparable over the reals.

## A universal lower bound from one cut

Relabel the two row coordinates and two column coordinates of a balanced flattening by their unique codewords, ordering the target as I₉. In this chart an admissible flattening is \(Y=M+3I+9C\), where M is the cut of R. Suppose that its rational rank were at most four. As I+3C has determinant 1 modulo 3, it is invertible over ℚ, hence rank M≥5. Because \(Y\equiv M\pmod3\), every 5-minor of M is a multiple of three. Take any nonzero 5-minor. Its squared determinant is at least nine. If the 25 cells in that minor used energy at most eight, the positive integer squared row norms n₁,…,n₅ would have sum at most eight and product at most eight. For instance n≤2^(n−1) for every positive integer n gives \(\prod n_i\le2^{8-5}\). Hadamard's inequality contradicts the squared determinant bound.

The chosen minor therefore uses all nine energy units: M is supported inside a 5-by-5 block S×D, where S and D are subsets of the same nine labels, and that block is invertible. Let Λ=ker(Y:ℚ⁹→ℚ⁹)∩ℤ⁹; its rank is at least five. It is saturated (if 3z is a kernel vector then z is) and its reduction modulo 3 has the same dimension as its rank. For v∈Λ, \(Mv=-3(I+3C)v\), whence \(v\bmod3\) lies both in ker(M mod 3) and in the coordinate span of S: divide that equality by 3 and inspect the rows outside S. The latter span has dimension five, so it lies entirely in ker(M mod 3). Because |S|=|D|=5 and there are nine labels, a column in S∩D of the invertible block consists entirely of multiples of three. It is nonzero, so one entry of absolute value ≥3 exhausts the energy on its own, leaving rank ≤1. Contradiction.

Thus every admissible Y has rank at least five. Flattening rank is bounded by ordinary CP rank, and its determinantal lower bound holds on the complex and real rank-four closures as well. This proves the claimed minimum. The same lower argument works if 3 is replaced by any positive multiple of 3 in the matched two-term model.

## Verification boundaries and significance

The finite Lean 4.37.1 module `OLS3TernaryCubic.lean` checks all 81 arithmetic witness identities, E=9, target weight and puncture, upper and attained lift size 288, signs at three root brackets, and the finite row-norm inequality used above. Eight named declarations were compiler-checked with warnings as errors, and independently kernel-replayed. This does not formalize the interpolation theorem, real factor decomposition, general one-cut lower argument, or the unrelated Q≥4 census. Separately, a companion-matrix implementation using the quartic representation reproduced every residual, the lift bound and three rational cut ranks of five. Computational discovery used a broader exact support search; its completeness is **not** a premise in this short proof.

Together with the separately frozen notes for Q=2 and Q≥4, this gives the full matched, E=9 classification for every integer Q≥2: **5 at Q=2 or 3, and 6 at every Q≥4**, simultaneously for ordinary and complex border CP rank. The corresponding upper witnesses in fact work over the reals. The Q=3 exception cannot be inferred from monotonicity or by reducing odd moduli modulo two. The new claim here is the explicit ternary cubic witness and its exact threshold relative to the earlier matched OLS3 project; no worldwide priority or human peer-review claim is made.

**中文摘要。** 固定 3×3×3×3 正交阵张量，模数 3、整数残差平方和预算 9 时，最小普通张量秩和最小边界秩都恰为 5。五项分解全部可取实数：一个坐标项、一个整数向量外积和三个来自实三次方程的共轭项。按多项式整数余式可核对全部 81 格，不用浮点数。下界不靠枚举：任一 9×9 矩阵割若秩≤4，某个非零的五阶子式被 3 整除；它必须吃掉全部残差能量，但其五行五列必重叠，又迫使其中一列被 3 整除，从而矛盾。该证明和另包的 Q≥4 结果合起来，得到全整数模数的分段答案；有限 Lean 子证书不等同于整个定理的形式化或同行评审。

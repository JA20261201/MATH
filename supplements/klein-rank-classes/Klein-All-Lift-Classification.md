# Classifying the minimum genuine ranks of all 49,152 optimal Klein residuals

**Independent follow-up and audit · 30 December 2026, Beijing.** This is a written argument. The optimal residual parametrization and the two example projections originate in the other reviewer's *Klein-Extremizers.md*. The result here optimizes over **every integer correction for each prescribed residual**. The general argument is independent of the finite checker. No Lean verification or external priority claim is made.

## 1. Statement

For the Klein group $G=C_2^2$, write $T_{xyz}=[x+y+z=0]$ in the labeled group basis. Fix an integer $Q\ge64$, write $X=QA=D+QT+Q^2B$ with $D,B$ integral. Among all $D$ allowing three unfolding ranks at most 3, the minimum $\|D\|_F^2$ is 64 by *Klein-Modulus-64.md*. For each of the 49,152 distinct minimizing $D$'s, minimize either ordinary complex rank or complex border rank of $X$ over all integral $B$. The two minima coincide, and the counts are

| Minimum ordinary and border rank | Number of labeled $D$ | Fraction |
|---:|---:|---:|
| 4 | 16,896 | $11/32$ |
| 5 | 32,256 | $21/32$ |

The same counts hold if one requires the three unfolding ranks to be at most 3 also in this second minimization. The lower bounds below hold for every $B$ and the witnesses meet the extra unfolding requirement. The projections and rank upper bounds work at every integer $Q\ge2$. Only the classification of the full error ball and the universal lower bounds use $Q\ge64$. The argument for the split between 4 and 5 works independently at $Q\ge251$ using the other reviewer's original residual classification without the improved modulus argument.

## 2. Parametrization and normalized core

Let $c_1,c_2,c_3,u$ be a permutation of the four canonical sign characters (each valued $+1$ at the identity), and let $\varepsilon_i=\pm1$. Juxtaposition below denotes an outer product. Every optimal residual has the form
\[
 D=\tfrac12(\varepsilon_1 u c_1 c_1+
          \varepsilon_2 c_2 u c_2+\varepsilon_3 c_3 c_3 u)+R.
\]
The free term $2R$ is a sign in every group coordinate, with allowed character pairs $(c_2,c_3),(c_1,c_3),(c_1,c_2)$ respectively. To recall why, the three double lifts force the three displayed Fourier terms. Equality in the orthogonal energy bound forces the other 64 entries to be half-signs and excludes $u,c_i$ in slot $i$ of $R$. Write $b_i$ for the first allowed character in slot $i$ and $\eta_i$ for the product of its two allowed characters. Then
\[
 2R(x,y,z)=b_1(x)b_2(y)b_3(z)\,
       f(\eta_1(x),\eta_2(y),\eta_3(z))
\]
for an arbitrary Boolean sign table $f$ on three signs. Conversely each such $R$ has all the required integrality, support, norm and lift properties. Also $\ker D_i=\mathbb Q c_i$: testing against $u$ in either other slot kills the two other $c_j$ coordinates of a putative kernel vector, and $D_i u=2\varepsilon_i c_i^{\otimes2}$. Thus the labeled axes, signs and truth table are recovered uniquely. There are $24\cdot8\cdot256=49,152$ possibilities.

Let $H$ be the coordinate hyperplane $v(0)=0$. Write $S=D+QT$. For each $i$, $\alpha_i=(u-c_i)/(2\varepsilon_i)$ is integral, $D_i\alpha_i=T_i c_i$, and $z_i=c_i-Q\alpha_i$ has $z_i(0)=1$. The projection $P_i v=v-z_i v(0)$ is integral and fixes $H$ pointwise. Since $S_i z_i=-Q^2T_i\alpha_i$,
\[
 X=Y(P_1-,P_2-,P_3-),\qquad Y\equiv S|_{H^3}\pmod{Q^2}
 \tag{1}
\]
is an admissible lift for **any** integer core $Y$ with this congruence. Indeed the projections change $S$ by a multiple of $Q^2$ by telescoping. Conversely every unrestricted lift restricts to just such a core. Restriction cannot increase either kind of tensor rank, and (1) has both tensor ranks and all unfolding ranks equal to those of its core, by restriction back to $H$. Thus exact minimization for a fixed $D$ reduces to this $3^3$ congruence class. This also shows why checking one particular projection would be insufficient.

Use the following bases of covectors on $H$, with indices $1,2,3$:
\[
 A=(u,c_2,c_3),\quad B'=(c_1,u,c_3),\quad C'=(c_1,c_2,u).
\]
Call the matrices with these columns $U_A,U_B,U_C$. Each has determinant of magnitude 4 by the Walsh cofactor formula. Its inverse is half-integral: two-by-two cofactors are 0 or $\pm2$. For a physical core $Y$ set
\[
 Y^*=4(U_A^{-1}\otimes U_B^{-1}\otimes U_C^{-1})Y.
\]
For integer $Y$ this is half-integral. Denote basis-coordinate atoms by $ijk$. Let $m=0,\ldots,7$ index the three bits in order of increasing powers $1,2,4$. Put
\[
 F_m=\sum_{\sigma\in\{\pm1\}^3} f(\sigma)
              \prod_{i:\,m_i=1}\sigma_i .
\]
The eight free positions in increasing bit order are
\[
       p_m=(211,311,231,331,212,312,232,332)_m .
\]
Hence
\[
 D^*=\sum_i d_i\,iii+\sum_m(F_m/4)p_m,\qquad d_i=2\varepsilon_i,
\]
\[
 T^*=123-\sum_{j=1}^3 (j11+2j2+33j).
\]
For the latter identity use $4T=\sum_\chi\chi^{\otimes3}$ and that the four restricted characters sum to zero on $H$. The two positions with no repeated indices in $4R$ are $231$ and $312$, with coefficients $a=F_2/4$ and $b=F_5/4$.

## 3. A single degree-nine test for every lift

For first-mode slices $Y_1,Y_2,Y_3$ define
\[
 K(Y)=\begin{pmatrix}0&Y_3&-Y_2\\-Y_3&0&Y_1\\Y_2&-Y_1&0\end{pmatrix},
       \qquad \Omega(Y)=\det K(Y).
\]
Each simple tensor contributes matrix rank at most two, so border rank $\le4$ implies $\Omega=0$. Under independent invertible changes $A_0,B_0,C_0$ the polynomial is multiplied by $(\det A_0\det B_0\det C_0)^3$. This follows for the last two slots by block multiplication, and for the first from the skew-matrix identity $[A_0 x]_\times=(\det A_0)A_0^{-\mathsf T}[x]_\times A_0^{-1}$ applied to simple tensors. Consequently $\Omega(Y^*)=\pm\Omega(Y)$ since $4^9=(4^3)^3$. In particular all coefficients of $\Omega((D+zT+z^2B)|_{H^3})$ are integers in the physical basis, even when a normalized core has denominators.

A triangular change of bases with determinant 1 absorbs the six repeated free terms of $D^*$ into the three diagonal terms. Namely replace $A_1$ by $A_1+\lambda_{12}A_2+\lambda_{13}A_3$ where $\lambda_{12}=F_0/(4d_1),\ \lambda_{13}=F_1/(4d_1)$, and similarly replace $B'_2$ by $B'_2+\lambda_{21}B'_1+\lambda_{23}B'_3$ using $F_4,F_6$ divided by $4d_2$, and $C'_3$ by $C'_3+\lambda_{31}C'_1+\lambda_{32}C'_2$ using $F_3,F_7$ divided by $4d_3$. The resulting coordinates of $D^*$ are
\[
 D_0=\sum d_i\,iii+a\,231+b\,312.
\]
In these new coordinates the perturbation $T_0$ still has $(T_0)_{123}=1$. The only contribution to $(T_0)_{312}$ is the original $123$ term, so
\[
                 (T_0)_{312}=-\lambda_{13}\lambda_{21}\lambda_{32}. \tag{2}
\]
The remaining terms of $T^*$ keep two equal fixed indices and cannot contribute.

For clarity, index a row of $K$ by (block, row within block) and a column likewise. For the diagonal tensor the six positions off the three diagonal pairs are matched by a signed permutation carrying each $d_i$ twice, of determinant magnitude $(d_1d_2d_3)^2$. The $231$ term adds the arrow from column $(1,1)$ to row $(3,3)$ and a second off-diagonal entry. The $312$ term adds the arrow from column $(2,2)$ to row $(1,1)$ and a second off-diagonal entry. On the six matched pairs the two extra entries do not change that determinant: they join row $(1,3)$ to column $(3,1)$ and row $(2,1)$ to column $(1,2)$, forming a path after identifying the matched positions, not a cycle. Thus $K(D_0)$ has rank $6+[a\ne0]+[b\ne0]$.

**Both $a,b$ nonzero.** The only unmatched row and column are $(2,2)$ and $(3,3)$. The coefficient of $z$ in the physical determinant for $D+zT+z^2B$ therefore has magnitude
\[
                   |(d_1d_2d_3)^2ab|=4|F_2 F_5|.
\]
The two Walsh sums are $X+Y,X-Y$ where $X,Y$ are sums of four signs on the two halves where the ratio of the Walsh characters is $+1,-1$. Thus $|F_2|+|F_5|\le8$, and $4|F_2F_5|\le64$. For $Q\ge65$ divisibility of this nonzero coefficient by $Q$ is impossible.

At $Q=64$ only $|F_2|=|F_5|=4$ needs attention. Then all $F_m$ are divisible by 4, since any two Walsh sums differ by twice a sum of four signs. The matrices $D^*,T^*$ are integral. Modulo 2 the first slice of $D^*$ is zero, so $K(D^*)$ has rank at most 6. Thus the coefficient of $z^2$ in $\Omega(D^*+zT^*)$ is even by expansion in columns. The other contribution to order two is the derivative at $D^*$ in direction $B^*$, equal up to sign to $64(B^*)_{123}$ by the same unmatched coordinate (the coefficient of $123$ is invariant under the triangular change). This is even because $B^*$ is half-integral. At $z=64$ the first-order term divided by $64^2$ is odd, and every later term divided by $64^2$ is even. This excludes the last boundary case.

**Exactly one nonzero cycle.** By permuting the slots and relabeling the three occupied characters together, assume $a\ne0,b=0$. A slot transposition interchanges the orientations. The two unmatched rows are $(1,1),(2,2)$ and the two unmatched columns are $(2,2),(3,3)$. Thus the determinant has zero constant and linear coefficients in every direction. The coefficient at order two is independent of $B$ and, up to sign, is
\[
   a(d_1d_2d_3)^2\det
   \begin{pmatrix}
      (T_0)_{312} & -(T_0)_{213}\\
      0 & (T_0)_{123}
   \end{pmatrix}
    =-a(d_1d_2d_3)^2\lambda_{13}\lambda_{21}\lambda_{32}. \tag{3}
\]
In particular this is a genuine all-lifts obstruction when all three indicated shifts are nonzero.

## 4. The Boolean cases and the exact upper bounds

For any normalized projected core $D^*+QT^*$, all terms except $123$ consist of the three diagonal terms, the six repeated free positions and the two cycles. One rank-one tensor supported on the Cartesian box $\{2,3\}\times\{1,3\}\times\{1,2\}$ can realize the two prescribed opposite corners $a,b$. For $a,b\ne0$, for instance use $(a A_2+b A_3)(B'_1+B'_3)(C'_1+C'_2)$. If just one is nonzero use its coordinate atom. Subtract that product. The remaining six box entries merge with the three diagonal terms into three simple tensors, since each pair of repeated entries shares two fixed labels. The separate $123$ term then gives at most **five** terms. This argument works also if a diagonal coefficient is zero. If $a=b=0$ skip the extra product, giving **four**. These are upper bounds over the rationals.

When $a\ne0,\ b=0$, all $F_m$ are divisible by 4 by the difference argument above. Parseval gives $\sum_m F_m^2=64$. Either there is just one nonzero value $\pm8$ at index 2, or four nonzero values $\pm4$. The latter four indices form an affine plane in $\mathbb F_2^3$. Indeed the inverse Walsh formula makes the sum of four signed characters equal to $\pm2$ pointwise. Their product is therefore identically $-1$, meaning the bitwise xor of the indices is zero and the coefficient signs have product $-1$. Conversely these two conditions suffice. The four planes containing 2 and excluding 5 are
\[
 \{1,2,4,7\},\quad
 \{0,2,4,6\},\quad
 \{0,1,2,3\},\quad
 \{2,3,6,7\}.
\]
The first has exactly the three shifts in (3). In that case the second coefficient has magnitude $1\cdot64/8=8$, nonzero and too small to be divisible by $Q\ge64$ after division by $Q^2$. This gives exact minimum **five**.

Each other plane consists entirely of terms with one fixed slot. The second plane fixes the first slot to label 2, the third fixes the third slot to label 1, and the fourth fixes the second slot to label 3. Thus, after a cyclic permutation and relabeling, we can assume all of $R$ has first-slot label 2. The monomial $231$ also meets this condition. We next give an integer lift of rank at most four, including for even $Q$ where pushing a rational normal form through congruences could fail.

## 5. The rank-one slice construction for the remaining planes

Let $d=2\varepsilon_1-Q$ and $m=\gcd(2,Q)$. In the physical first-mode core take the contraction
\[
       v=\frac2m\,U_A^{-\mathsf T}(Q,0,d)^{\mathsf T}.
\]
This vector is primitive integral. Indeed the first and third columns of $2U_A^{-\mathsf T}$ are sign vectors on two of the three coordinates, with distinct supports. They have a private coordinate each. Thus $v$ has entries including $\pm Q/m$ and $\pm d/m$, which are relatively prime, and the other entry is their signed sum. To see the support assertion, each column is orthogonal to the other two restricted Walsh characters, and the pairwise character ratios are distinct nontrivial sign characters. Equivalently the full sum of the four restricted characters is zero and orthogonality in the four-coordinate space gives the dual column $(\chi-c_1)|_H/4$ for the chosen character $\chi$.

The slice $S_v$ of $S|_{H^3}$ annihilates the entire free term $R$ because its first-slot label is 2. The first diagonal term cancels against its shifted part by $dQ-Qd=0$. In the original restricted sign covectors the remaining matrix is
\[
       S_v=\frac{1}{2m}
          \left[d\,c_3(2\varepsilon_3 u+Q c_3)^{\mathsf T}
                         +Q^2 u u^{\mathsf T}\right]. \tag{4}
\]
All entries are integral and every entry is a unit modulo $Q$. At an odd prime dividing $Q$ this follows immediately from (4). At 2 write $Q=2v_0$ to get
\[
 S_v=(\varepsilon_1-v_0)c_3(\varepsilon_3 u+v_0 c_3)^{\mathsf T}
                         +v_0^2 u u^{\mathsf T}.
\]
If $v_0$ is even, exactly the first summand has odd entries; if $v_0$ is odd, exactly the second does. Every two-minor of (4) is a multiple of $Q^2$: the two rank-one summands give the coefficient $d Q^2/(4m^2)$ times a left two-minor of $(c_3,u)$ and a right two-minor of $(2\varepsilon_3 u+Q c_3,u)$. These determinants are divisible by 2 and $2Q$, respectively. Finally $m^2\mid d Q$ for both parities.

Choose any unit pivot and lift the outer product of its column and row times its modular inverse modulo $Q^2$. This gives an actual integral rank-one matrix congruent to $S_v$ modulo $Q^2$. Extend $v$ to an integral unimodular frame of the three-dimensional core. The other two slice matrices $L_1,L_2$ can be changed arbitrarily within their congruence classes. For example choose
\[
    N_1=L_1+Q^2 j I_3,\qquad
    N_2=L_2+Q^2 j\operatorname{diag}(1,2,3).
\]
For sufficiently large integer $j$, $N_1$ is invertible and $N_2N_1^{-1}$ has three distinct eigenvalues, by its limit as $j\to\infty$. For a finite deterministic choice, the product of $\det N_1$ and the discriminant of $\det(N_2-zN_1)$ as a cubic in $z$ is a nonzero polynomial in $j$ of degree at most 15. Try $j=0,\ldots,15$ in order. The simultaneous left-right diagonalization of this pair over $\mathbb C$ gives three simple tensors for the two slices. Together with the rank-one slice this yields four. Unimodularity returns an integer core in the correct congruence class, and (1) gives the full tensor.

## 6. Exact counts and a consequence

For both cycles nonzero there are $256-(6^2+8^2+2^2)=152$ truth tables: the two independent sums of four signs have absolute-value multiplicities $6,8,2$ for $0,2,4$, and both cycles are nonzero exactly when their absolute values differ. Both cycles vanish for $6^2=36$ tables. Exactly one is nonzero for 68 tables. Of these, $2\cdot8=16$ have the exceptional affine plane of (3), and the other 52 admit §5. The total requiring at least five is $(152+16)\cdot24\cdot8=32,256$. The remaining $(36+52)\cdot24\cdot8=16,896$ attain four, which is also a universal lower bound for this budget by the independent commutator in *Klein-Modulus-64.md*.

In particular the residual with $R=-c_2c_3c_1/2$ highlighted in the other reviewer's example has a projected witness of border rank five, but **its minimum over all integer corrections is four** at $Q\ge64$. It belongs to the monomial case of §5. By contrast one may choose $f(\sigma)$ to be the majority sign of the three bits $\sigma_1,\sigma_2,\sigma_3$; its four nonzero Walsh coefficients occupy $\{1,2,4,7\}$ with absolute value four. The resulting residual forces genuine rank at least five for *every* integer correction by (3). This distinction is intrinsic to the constrained congruence class and is stronger than measuring the rank of a single projection.


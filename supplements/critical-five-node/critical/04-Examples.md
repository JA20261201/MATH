# A genuine dyadic rank-three family without pairwise commutation

The common contraction, the inverse orbit of the original cyclic vector and actual rank attainment do **not** imply pairwise commutation. The following family has one active limiting coordinate. It uses $QA$ integral, with a coarser precision requirement than the critical mesh $P\asymp t^2$.

## 1. Parameters and tensor entries

Use indices $0,1,2,3$. Put $u=2^k$ for $k\ge2$, $t=u^2$, $Q=u^6=t^3$ and
$$
 a=2(u^2+u+1),\quad b=2(u^2-u+1),\quad c=-u^2,
 \qquad (n_1,n_2,n_3)=(a,b,c).
$$
Then
$$
 ab+bc+ca=4,\quad abc=-4u^2(u^4+u^2+1).
$$
Take $T=-e_0^{\otimes3}+\sum_{i=1}^3e_i^{\otimes3}$ and $B_u=M_u\otimes e_0$, where
$$
 M_u=\begin{pmatrix}
 0&1&1&1\\1&a&0&0\\1&0&b&0\\1&0&0&c
 \end{pmatrix}.
$$
The determinant is $-4$, and the correction has height $O(t)$. The three off-diagonal unfolding rows are the last three rows of $M_u$. Their primitive normal
$$
 v_u=(abc,-bc,-ac,-ab)^T/4
$$
is integral because $u$ is even. It is primitive directly from $M_u v_u=-e_0$, which also verifies the common contraction. We have $v_u/Q\to-e_0$.

With $X_i=n_i e_i+e_0$, define
$$
 QA_u=\sum_{i=1}^3 X_i^{\otimes2}\otimes
 \left(\left\lfloor Q^2/n_i\right\rfloor e_0+
       \left\lfloor Q/n_i^2\right\rfloor e_i\right).
$$
The floors include the negative value $Q^2/c$. Thus $QA_u$ is an integer tensor. Replacing floors by their arguments changes each entry of $A_u$ by $O(t^2/Q)=O(1/t)$. Before flooring, the $i$-th private output is $(e_i+e_0/n_i)^{\otimes2}$, and the central output is $Q M_u$ plus
$$
 Q\sum_i 1/n_i\ e_0^{\otimes2}=
 -\frac{u^4}{u^4+u^2+1}\ e_0^{\otimes2}
 =(-1+O(1/t)) e_0^{\otimes2}.
$$
All error bounds follow. Rows $(i,i)$ and columns $i$ of the output unfolding for $i=1,2,3$ give an invertible diagonal minor because $Q/n_i^2\ge1$ for $u\ge4$. The explicit decomposition proves real and complex rank and border rank all exactly three. The input kernel is actually $v_u$, since each $X_i^T v_u=0$. Reflecting coordinate $0$ in all slots converts the target to the all-positive diagonal and preserves the conclusions.

## 2. No infinite commuting extraction

For a base parameter $w$ the relative matrices are $C_{w,u}=M_w^{-1}M_u$, with $C_{w,u}v_u=v_w$. Their denominators divide four. For any parameters $u,v,w$, matrix multiplication gives
$$
 \big(M_u(4M_w^{-1})M_v-M_v(4M_w^{-1})M_u\big)_{1,2}
 =8w^2(u-w)(v-w)(v-u).
$$
For instance the $(1,2)$ entry of $4M_w^{-1}$ is $-c(w)=w^2$. Expand both matrices about $M_w$ and only the product of the two diagonal differences contributes to the antisymmetrization. This proves the formula. For three distinct positive parameters the entry is nonzero. Multiplying on the left by $M_w^{-1}$ proves noncommutation of the two relative matrices. The argument applies to any base chosen on any infinite subsequence. Even choosing an arbitrary invertible external reference would not help, since a commuting family remains commuting after rebasing at one of its members.

The [Lean source](../CriticalArrow.lean) verifies the two parameter identities, both scaled inverse identities, the common contraction and the parameterized noncommutation certificate by integer arithmetic. The rank and asymptotic reasoning are written. These matrices still have the fixed-vector cyclicity guaranteed by Cycle 17. The example disproves a proposed strengthening of the conclusion there.

**Exact grid distinction.** For this displayed choice of floors, $p_{\min}(A_u)=6k-1$ for all sufficiently large $k$. Indeed let $A=u^2+u+1$ and $B=u^2-u+1$ in this paragraph only. Both divide $u^{12}-1$ and are odd. Thus the two central coefficients before multiplying by $X_i^{\otimes2}$ in $QA_u$ are
$$
 \frac{(u^{12}-1)/A-1}{2},\qquad
 \frac{(u^{12}-1)/B-1}{2}.
$$
For $4\mid u$ these are both odd by reduction modulo four. The third is $-u^{10}$. Their sum is even, and every other central entry is even by $2\mid n_i$. The $(0,1,0)$ entry is divisible by two but not four since $a=2A$. For the private outputs the unfloored scalars $Q/a^2$ and $Q/b^2$ are respectively $u^2/4\mp u/2+1/4+O(1/u)$, so both floors are even for large $k$. The third scalar is $u^2$. Therefore the common power of two dividing $QA_u$ is precisely two. This family satisfies the original $QA$ condition but is outside the critical $P\asymp u^4$ mesh.

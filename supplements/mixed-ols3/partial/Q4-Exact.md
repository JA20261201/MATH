# Exact energy nine at precision four

Let $T_{ijk\ell}=[k=i+j,\ \ell=2i+j]$ on $\mathbb F_3^4$ and $X=dT+R+dQB$ with $R,B$ integral. Let $F_3$ (respectively $F_3^b$) be the minimum of $\sum R^2$ subject to ordinary complex CP rank (respectively complex border CP rank) of $X$ at most six. No integrality of CP factors is imposed in either minimum.

**Theorem.** At $Q=4$, for every $d\ge2$ with $v_2(d)=1$,
$$
F_3^b(d,4)=F_3(d,4)=9 .
$$
This is a genuine global-rank result, not a bound on independent coordinate slices. In particular at $d=2$, the restricted minimum obtained by asking the three slice ranks along a chosen axis to sum to at most six is 12, strictly higher than 9. Neither version of the theorem assumes the decomposition is supported slice by slice.

**Lower bound.** The [partial-prime proof](Seven-Contacts-OLS3-Partial-Valuation.md) excludes energies at most seven. The [eight-energy exclusion](Eight-Contacts-At-Two.md) uses only congruences of $2T+R$ modulo eight and necessary conditions for complex border rank at most six. For $d=2u$ with $u$ odd, multiply by the sign $\epsilon\in\{1,-1\}$ satisfying $u\equiv\epsilon\pmod4$: $\epsilon X\equiv 2T+\epsilon R\pmod8$, with unchanged energy and rank. Hence the cost is at least nine for this whole $d$ family.

**Six-term upper certificate at $d=2$.** The following rows specify ordinary rank-one integral tensors: take the tensor product of the four triples in a row, then add the six resulting tensors.

| term | $i$ | $j$ | $k$ | $\ell$ |
|---:|---|---|---|---|
|1|(4,1,2)|(4,1,2)|(4,6,1)|(6,5,5)|
|2|(4,1,2)|(4,2,1)|(1,1,3)|(0,2,1)|
|3|(4,2,1)|(4,2,1)|(4,1,6)|(6,3,3)|
|4|(4,6,1)|(1,3,7)|(4,2,1)|(0,2,5)|
|5|(6,1,5)|(2,1,1)|(2,1,3)|(4,0,3)|
|6|(1,1,1)|(4,1,6)|(4,1,2)|(0,2,5)|

Index a cell by $27i+9j+3k+\ell$ starting at zero. Define $R$ by
$$
R_0=-2,\quad R_{14}=-1,\quad R_{43}=1,\quad
R_{47}=R_{62}=R_{76}=-1,
$$
with all other entries zero. Componentwise multiplication of these small integers gives $X\equiv 2T+R\pmod8$ in all 81 entries. Consequently $B=(X-2T-R)/8$ is integral and $\sum R^2=4+5=9$. For a particularly short lower check on the rank of **this witness**, the leading $6\times6$ minor of the ordinary lexicographic $01|23$ cut is $-15{,}590{,}227{,}968\ne0$. Its rank and border rank are therefore exactly six, whereas the optimization only requires at most six. The standard-library script [Q4-Exact-Witness.py](Q4-Exact-Witness.py) replays all 81 identities, the minor and the three cut ranks $(6,6,6)$.

**CRT construction at $d=2u$, $u$ odd.** Take the sign $\epsilon$ above. Modulo 8, multiply the first factor of each witness term by $\epsilon$: the resulting tensor is congruent to $dT+\epsilon R$ there. Modulo $u$, the target coefficient $d$ is zero and $\epsilon R$ is a sum of **six coordinate pure tensors** (one for each of its six nonzero cells), irrespective of the magnitude two in one coefficient. Match those six coordinate terms in any order to the six factors above. Lift every factor coordinate by the ordinary Chinese remainder theorem for the coprime moduli $8,u$. The six integral products obtained sum to a tensor congruent to $dT+\epsilon R$ modulo $8u=dQ$. Their residual energy remains nine. When $u=1$, use the original witness directly. The proof is uniform; the script tests the construction for 16 odd multipliers but does not use finite testing to justify the general case.

**Why this does not settle every $Q$ with $v_2(Q)=2$.** The lower bound nine survives any $4\mid Q$, but the upper construction above controls modulus $8u$ only. For a counterexample to blindly extending exactness, fix $d=2$ and $Q=4\cdot65537$, still with $v_2(Q)=2$. Suppose $E\le11$. Then each cut's $2I_9+G$ has rank at least seven: if its kernel contained three orthonormal vectors, $G$ would act as $-2I$ on their span and have squared Frobenius norm at least 12. A nonzero seven-minor consequently exists; each row of it has Euclidean norm $\le2+\sqrt{11}<6$. By Hadamard the minor has absolute value $<6^7<2Q$. Since an integral rank-six lift would force all seven-minors to vanish modulo $2Q$, this is impossible even on one cut. Deleting three target words gives an ordinary rank-six tensor at cost 12, so the minimum in this example is 12, **not** 9. This is an illustration, not a characterization of all odd factors of $Q$.

**中文。** 精度恰为 $Q=4$，且 $d$ 的二进制赋值为 1 时，最低代价恰为 9：已有排除证明给出下界，表中六个整数直积项在 $d=2$ 达到；对任意奇数倍 $d=2u$ 可逐因子用中国剩余定理提升。仅有 $v_2(Q)=2$ 不足以推出同样等号。完整定理是书面证明加有限证书，未经同行评审，未作端到端 Lean 形式化。

**Provenance of the witness.** It was found by reducing a sparse signed residual modulo two, searching six rank-one factorizations of that fixed binary tensor, and lifting the factors to modulus four and then eight. The particular search need not be repeated, or assumed complete, to use the certificate: the six rows above prove the upper bound by direct verification alone.

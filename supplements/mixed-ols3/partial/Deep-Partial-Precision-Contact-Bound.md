# One extra contact still does not suffice at deep partial prime precision

Research note, 2026-12-30 (UTC+8). Written proof and computer spot-checks are distinct: the full theorem below has **not** been checked in Lean. No priority claim. Repository baseline [8746506d](https://github.com/JA20261201/MATH/tree/8746506d010388153fc7d880f8e5310f402e0250). Prior inputs for comparison: [Cycle12 contact inequality](https://github.com/JA20261201/MATH/blob/8746506d010388153fc7d880f8e5310f402e0250/supplements/oa-cut-rigidity/Mixed-Precision-CRT-and-Contact-Inequality.md) and [F3≥7](https://github.com/JA20261201/MATH/blob/8746506d010388153fc7d880f8e5310f402e0250/supplements/oa-cut-rigidity/Partial-Valuation-Third-Loss-Seven.md). We prove the cut lemma here and do not import completeness of a support search.

## Theorem

Let $d,Q\ge2$ be integers. Suppose an integral coordinate tensor $T$ has a matrix flattening with an $n$-by-$n$ submatrix which, after independently ordering its row and column projections, is $I_n$. Suppose $1\le j\le n$, and for integral tensors $B,R$, the tensor $X=dT+R+dQB$ has ordinary complex CP rank or complex border CP rank at most $n-j$. Write $E=\sum_\alpha R_\alpha^2$. If a prime $p$ satisfies
\[
0<a=v_p(d)<b=v_p(Q),\qquad j(a+b)>na,
\]
then **$E\ge2j+2$**.

For ternary OLS3, $n=9,j=3$, this strengthens seven to eight for $b>2a$, for both ranks. In particular $F_3(2,8),F_3^{b}(2,8)\ge8$. The claim is a lower bound, not a construction or sharp value. The proof uses only one cut, so cannot claim an endpoint improvement at $b=2a$. For one-cut sharpness of the strict inequality, take one 3-by-3 shift chain with $d=2,Q=4$: adding $-8$ in its lower-left cell to $2I+G$, where $G_{12}=G_{23}=1$, drops rank to two at energy two; take three disjoint copies for $n=9,j=3$. This last example is only a matrix, not an OLS3 tensor witness.

## 1. Contact and interior rank bounds

Let $G$ be the residual on the selected square and $M=dN+G$ its corrected matrix, $N=I+QB'$. The cut has rank at most $n-j$: each CP summand gives a matrix of rank at most one and the determinantal set is closed, also for border rank. $\det N\equiv1\bmod p$, so $N^{-1}$ is integral over the local ring $\mathcal O=\mathbb Z_{(p)}$ and $N^{-1}-I\in Q M_n(\mathcal O)$. Work over its fraction field $\mathbb Q$ whenever rank is not marked otherwise.

Put $t=\sum_{i,k}|G_{ik}|$. Split a signed entry of magnitude $m$ into $m$ unit contacts $(i_\ell,k_\ell,\sigma_\ell)$ of the same sign. Define $U,V\in\mathbb Z^{n\times t}$ with columns $e_{i_\ell},e_{k_\ell}$ and $S=\operatorname{diag}(\sigma_\ell)$. Thus $G=USV^t$. Set
\[
K=dI_t+V^tN^{-1}US,\quad C=V^tUS,\quad H=K-C .
\]
The maps $x\mapsto V^tx$ and $y\mapsto -N^{-1}USy/d$ give inverse isomorphisms $\ker M\leftrightarrows\ker K$; substituting either kernel equation checks both composites. In particular $\mathrm{rank}(K)\le t-j$.

Let $O$ be the set of labels occurring both as a contact source and as a contact target, $h=|O|$. Reordering rows by target and columns by source in $C$ gives one rectangular rank-one block (all entries are signed units, constant down columns) per label in $O$ and zeros elsewhere. Hence $\mathrm{rank}(C)=\mathrm{rank}_{\mathbb F_p}(\bar C)=h$. As $\bar K=\bar C$, reduction of minors gives $h\le t-j$. Since $H=dI+O(p^b)$, the matrix $H/d$ is invertible over $\mathcal O$ with residue $I$. Thus $t=\mathrm{rank}(H)\le \mathrm{rank}(K)+h$, giving $h\ge j$ and $t\ge2j$. These statements hold even for repeated or negative contacts.

In fact,
\[
\mathrm{rank}_{\mathbb F_p}(\bar G_{O,O})\le h-j. \tag{1}
\]
Indeed set $L=-H^{-1}C$, $D=dH^{-1}\equiv I\bmod p$. Then $I-L=H^{-1}K$ has nullity at least $j$. Every fixed vector of $L$ belongs to $\operatorname{im} L$, whose dimension is $h$. Restricting $I-L$ to $\operatorname{im} L$ therefore has rank at most $h-j$, whence $\mathrm{rank}(L^2-L)\le h-j$. Left multiply by $dH$ to obtain exactly $CDC+dC$, an integral matrix over $\mathcal O$. Reduction of minors gives $\mathrm{rank}_{\mathbb F_p}(\bar C^2)\le h-j$. Direct multiplication shows
\[
(C^2)_{uv}=G_{k_u,i_v}\,\sigma_v .
\]
Choose a distinct row contact with target each element of $O$, and a distinct column contact with source each element of $O$. The resulting submatrix is $G_{O,O}$ up to ordered labels and column signs, proving (1).

## 2. At most one loop and no other directed cycles

Suppose $E\le2j+1$. Since $t\ge2j$ and $E\ge t$, $t\in\{2j,2j+1\}$. Every nonzero entry of $G$ is a signed unit: otherwise $E-t\ge u^2-u\ge2$ for an entry of magnitude $u\ge2$. We do not assume that every entry of $R$ lies in the selected square. Consequently the support of $\bar G$ is literally the support of $G$, including when $p=2$.

View each nonzero $G_{ik}$ as one arc $i\to k$. Every directed cycle is entirely inside $O$, because every vertex on a cycle has both an incoming and an outgoing arc. Now $j\le h\le t-j\le j+1$.

* If $h=j$, (1) says the inner matrix vanishes modulo $p$. Signed units cannot vanish, so it has no arcs at all.
* If $h=j+1$, then $t=2j+1$. The inner matrix is nonzero: if zero, the $h$ incoming and $h$ outgoing requirements of overlap vertices must be met by $2h=2j+2$ distinct exterior arcs. By (1) its residue has rank one. A nonzero rank-one matrix over a field has support precisely a rectangle $P\times J$, with nonempty $P,J\subset O$. Every row of $O\setminus P$ needs its own arc leaving $O$ and each column of $O\setminus J$ its own arc entering $O$. These two types of arcs and the inner arcs are pairwise disjoint. Thus
\[
t\ \ge |P||J|+(h-|P|)+(h-|J|)
  = 2j+1+(|P|-1)(|J|-1).
\]
So $|P|=1$ or $|J|=1$: all internal arcs share one source, or all share one target. They contain no directed cycle with two or more distinct vertices and at most one self-loop. No parity argument was used.

In either case the support after deleting any loop is a finite directed acyclic graph. Topologically ordering it makes $G$ triangular, with all diagonal entries zero except possibly one $\sigma\in\{\pm1\}$. Therefore $\det(dI+G)$ is $d^n$ or $d^{n-1}(d+\sigma)$. This determinant is nonzero since $d\ge2$, and its $p$-valuation is at most $na$.

## 3. Divisibility forced by a true low-rank lift

The matrices are integral, and $dI+G=M-dQB'$. Expand its determinant multilinearly in the columns. Any summand with fewer than $j$ columns from $-dQB'$ has more than $n-j$ columns of $M$, hence vanishes by linear dependence over $\mathbb Q$. All remaining summands are divisible by $(dQ)^j$. Thus
\[
v_p\big(\det(dI+G)\big)\ \ge j(a+b)>na,
\]
contradicting the previous paragraph. This finishes the theorem.

## Prior-work scope

This general cut proof is independent of Junho Yeo's [Theorem C and Proposition 3](https://hexagonmath.org/pdf/2612.05691v1) ([archive](https://doi.org/10.5281/zenodo.25507291)), but overlaps in its dyadic specialization. In Yeo's notation \(d=2^u\), \(M=2^v=Q\), \(A=G\), the integral squared residual is \(d^2 E_j^2\). His bound in the nonsingular case is \(j\lceil v/u\rceil\); the unconditional bound is \(\min(d^2,j\lceil v/u\rceil)\). In particular for \(n=9,j=3,d\ge4,v>2u\), the existing dyadic bound already gives at least nine, stronger than the lower bound eight here. Do not claim a new improvement in that range. In the shallower regime \(u<v\le2u\) single-cut length-two paths attain energy six; the [separate OLS3-specific proof](Seven-Contacts-OLS3-Partial-Valuation.md) instead uses a constraint shared across three cuts and a tensor border-rank pencil.

## Evidence scope

This note supplies a written general proof; its rank-restriction, integral reduction, support-count and determinant arguments are spelled out for independent auditing. The companion Python file tests a modular obstruction on small matrices (a sanity check, not a proof of the universally quantified result) and an endpoint matrix witness. The finite cases must not be described as exhaustive tensor enumeration. Separate Lean sublemmas, if provided, have exactly the scope named in the replay log.


# An elementary lower bound at the first reflection modulus

**Statement.** In the full reflection family of [FullOA.md](FullOA.md), let
$q=3^m$, $Q=1$, $r=q(q+1)/2$, and $s=q(q-1)/2$. For every integral array $L$,
$$
 s+1\le\underline R_{\mathbb C}(Z+2L)\le R_{\mathbb C}(Z+2L).
$$
There is an allowed lift of rank $r$, so both minima lie in $[s+1,r]$. For $q=3$ both minima are $4$; for $q=9$ the interval is $[37,45]$, not an equality assertion. At $Q\ge2$ use the stronger conclusions of the main note.

**Lemma (no decomposable vector after specialization).** Let an integral tensor be unfolded into a matrix with row space of the form $V\otimes W$ (we use *columns* as vectors of that space). Suppose reduction at a prime $p$ gives column image $S$ of dimension $s>0$, and $S$ contains no nonzero decomposable vector even over the algebraic closure of the residue field. Then its **complex** border CP rank exceeds $s$, provided that a CP product projects to a decomposable column direction in this unfolding.

Indeed rank at characteristic zero is at least $s$ by a minor nonzero modulo $p$. If it exceeds $s$ we are finished. If it equals $s$, the columns of this selected minor give a rational $s$-plane $H$ with a pivot invertible over $\mathbb Z_{(p)}$; in this chart $H$ specializes exactly to $S$. Border rank at most $s$ would allow complex limits of sums of $s$ products. Eventually the approximating matrix has rank exactly $s$ by continuity of the nonzero minor; its image thus contains each of the nonzero pair-product lines. Take a convergent subsequence of one such projective line in the compact Segre variety. The images converge to $H$ in its pivot chart; the limit is a decomposable line of $H$ over $\mathbb C$. Equations defining the Segre incidence in this rational plane have rational coefficients, so a projective solution exists in a number field, by choosing a nonempty affine chart and applying the weak Nullstellensatz over $\overline{\mathbb Q}$. At any prime above $p$ scale each of its two factor vectors separately to have integral entries and at least one unit in the local valuation ring. The product is then integral and nonzero on reduction. The defining chart equations for $H$ reduce to those for $S$, giving a nonzero decomposable vector in $S$ over the residual algebraic closure, a contradiction. This proves the lemma without assuming reduction of a whole CP decomposition.

For reflection, fix two ordinary slots. Reduction modulo 2 discards every fixed-word diagonal and turns every nonfixed two-word block into a line $E_{ij}+E_{ji}$, $i\ne j$; each unordered pair occurs (the remaining ordinary letter is $-i-j$, and the fourth-letter pair is $\pm(i-j)$). The column image is therefore the full space of symmetric zero-diagonal matrices, of dimension $s$ in characteristic 2. Any nonzero member has some off-diagonal entry $a\ne0$, whose principal two-by-two minor is $-a^2\ne0$ even after field extension. The lemma gives the lower bound. The positive-swap lift of the main note gives the upper bound.

For $q=3$, the congruence class contains
$$
 (e_1+e_2)\otimes\sum_{\{i,j,k\}=\{0,1,2\}}e_i\otimes e_j\otimes e_k,
$$
writing the fourth slot first: one deletes the even fixed words and replaces the negative nonfixed entries by positive ones. The ternary sum equals
$$
 \tfrac14\sum_{\epsilon,\eta\in\{\pm1\}}\epsilon\eta
       (e_0+\epsilon e_1+\eta e_2)^{\otimes3} .
$$
All coefficients are checked by parity of the number of 1s and 2s. This proves the matching four-product bound directly and agrees with the [earlier ternary result](https://github.com/JA20261201/MATH/blob/8746506d010388153fc7d880f8e5310f402e0250/Cycle20-Results.md). Written proof; not end-to-end Lean and not peer reviewed. No exact general first-modulus theorem or priority claim.

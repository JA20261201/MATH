# Schur surplus pays for zero-eigenvalue defects

**Scope.** An elementary refinement for the torsion order of a shifted integer matrix. All shifts below are arbitrary integers $`d\ge2`$. The proof is not itself an end-to-end Lean check, a solution of the full tensor-rank question, or a claim of bibliographic priority.

Let $`A`$ be an $`n\times n`$ integer matrix, $`C=dI+A`$, $`s=\dim\ker C,\ r=n-s,\ R=\|A\|_F^2-sd^2`$, and $`T=|\mathrm{Tor}\mathrm{coker}C|`$. Let $`\nu`$ and $`k_1`$ denote the algebraic and geometric multiplicities of zero in $`A`$, respectively. Define

```math
k=r-\nu,\quad \delta=\nu-k_1,\quad \Delta=R-k,\quad
 J=H(\ker C)H(\ker C^{\mathsf T}),\quad
 B=\log(d+1)-1/[2(d+1)].
```

A rational space's height $`H`$ is its primitive integer lattice covolume. The height of the zero space is one.

**Theorem.**

```math
TJ\le d^\nu (d+1)^R e^{-B\Delta},\qquad
 TJ\,d^\Delta\le d^\nu(d+1)^R.
```

Here $`\Delta`$ is a nonnegative integer, and if $`\Delta>0`$ the second inequality is strict. If $`\Delta=0`$, zero of $`A`$ is semisimple, i.e. $`\delta=0`$. Thus $`T\le d^{k_1}(d+1)^R`$ in any of the following situations, each sufficient on its own:
1. $`\log J+B\Delta\ge\delta\log d`$;
2. the integer test $`J^2 d^{2\Delta}\ge d^{2\delta}`$;
3. $`R\ge\mathrm{rank}A-s`$;
4. $`\delta\le1`$. Equivalently, at zero there are only blocks of size one, except possibly a *single block of size two*. An unlimited number of size-two blocks is not covered by (4) alone.

There is no hypothesis on diagonalizability at $`-d`$, nor that either kernel be coordinate. In each listed sufficient class, equality in $`T\le d^{k_1}(d+1)^R`$ occurs exactly for coordinate-diagonal $`A`$ with entries $`-d,0,1`$.

**Proof.** In a unitary basis starting with $`\ker C`$, Schur-triangularize the induced operator on its orthogonal complement, so the first $`s`$ columns of $`A`$ are $`-d`$ times unit vectors and the remaining columns have energies $`E_i=\|Ae_i\|^2`$. Put $`E_0=\sum_{\lambda_i=0}E_i,\ E_1=R-E_0`$, where $`\lambda_i=\langle e_i,Ae_i\rangle`$ are the remaining Schur diagonal entries. There are $`\nu`$ zero, $`k`$ nonzero. The monic integral polynomial $`\chi_A(t)/((t+d)^s t^\nu)`$ has nonzero integer constant term. AM–GM yields $`E_1\ge\sum_{\lambda_i\ne0}|\lambda_i|^2\ge k`$, including the empty case, so $`\Delta\ge0`$. If $`R=k`$, then $`E_0=0`$ and all nonzero columns attain $`E_i=|\lambda_i|^2`$, since this sum is already at least $`k`$. Hence all columns act diagonally in this unitary basis, and $`\delta=0`$.

Write $`v`$ for the product of the positive singular values of $`C`$. It is the volume of the remaining $`r`$ columns. A zero-diagonal column has squared norm for $`C`$ equal to $`d^2+E_i`$; the other columns have norm at most $`d+\sqrt{E_i}`$. Thus the log contribution from the first group is at most $`\nu\log d+E_0/(2d^2)`$, strictly below this if $`E_0>0`$, by $`\log(1+t)\le t`$. For the second group concavity of $`g(u)=\log(d+\sqrt{u})`$ gives the supporting line $`g(u)\le\log(d+1)+(u-1)/(2(d+1))`$ at $`u=1`$, strict except at 1. Summing it directly (also valid for $`k=0`$) and using $`d^2\ge d+1`$ gives by Hadamard

```math
\log v\le \nu\log d+k\log(d+1)+\Delta/[2(d+1)].
```

The inequality is strict whenever $`\Delta>0`$: otherwise all zero columns carry no energy and all positive-group column energies must equal 1. Since $`v=TJ`$ by the primitive-compound identity (below), this proves the first inequality. Finally $`\log(1+1/d)>1/(d+1)`$, by integration of $`1/x`$ on $`[d,d+1]`$. In particular $`B>\log d`$, giving the second inequality. Both $`R`$ and $`k`$ are integers. The third test is precisely $`\Delta\ge\delta`$, and $`\delta=1`$ forces $`\Delta\ge1`$ by the zero-surplus case. For equality under the first test one needs $`\Delta=0`$ by the strict log-volume bound, hence $`\nu=k_1`$. The equality assertion follows from [the established direct Schur classification](Direct-Schur-Torsion.md#equality). Explicitly, Hadamard and triangle equality force each nonzero remaining diagonal entry $`+1`$; $`J=1`$ forces a coordinate space for the shifted kernel, and the integral orthogonal projection on its complementary coordinates is coordinate-diagonal. Conversely the displayed diagonal class attains equality.

**Exact height used by the test.** The rank-one compound of $`C`$ factors as $`\pm T`$ times the outer product of the primitive Plücker vectors of the image and row space, so $`v=TJ`$. Consequently $`J^2=\sum_M M^2/T^2`$ where $`M`$ ranges over rank-$`r`$ minors (the sole zero-order minor is 1). The second test needs no transcendental or floating-point computation. See [the complete geometric identity](Two-Sided-Height-Transfer.md).

**Why this is an improvement, and the remaining target.** At every even $`d\ge4`$ consider $`A=-(d/2)\left(\begin{smallmatrix}1&1\\1&1\end{smallmatrix}\right)\oplus\left(\begin{smallmatrix}0&1\\0&0\end{smallmatrix}\right)`$. Here $`K=K'`$ is the line spanned by $`(1,1,0,0)`$, $`R=1,\ k=0,\ \delta=\Delta=1,\ k_1=2,\ J=2`$. The first direct sum component contributes torsion $`d/2`$ and the second $`d^2`$, giving $`T=d^3/2`$. Both orientations of the previous height bound incurred the factor $`2^{B-1}>1`$ above $`d^{k_1}(d+1)^R`$; the present certificate proves the latter bound with no factor. For all integer $`d\ge3`$, a second example is $`A=-\mathbf 1_d\mathbf 1_d^{\mathsf T}\oplus J_2(0)`$; now $`J=d,\ \delta=\Delta=1,\ k_1=d`$.

Moreover a true violation of the first-nullity bound would need $`\delta\ge2,\ \Delta<\delta`$ and $`\log J+B\Delta<\delta\log d`$, as well as evading the opposite-direction Cycle17 height bound. These are filters, not an assertion that a violation exists. In particular no general proof of $`\Delta\ge\delta`$, or of the unrestricted first-nullity bound for all shifts, is asserted.


### A coordinate-free congruence criterion, with no limit on the Jordan defect

Let $`P=P_K`$ be orthogonal projection onto $`K=\ker C`$, a rational matrix (for any integer basis matrix $`U`$ of $`K`$, $`P=U(U^{\mathsf T}U)^{-1}U^{\mathsf T}`$, with $`P=0`$ if $`s=0`$). Let $`L`$ be the least positive integer with $`LP`$ integral. Suppose $`d\equiv 0,1,`$ or $`-1\pmod L`$. Then $`R\ge\mathrm{rank}A-s`$ and the first-nullity torsion bound and its equality classification hold, with no condition on either exceptional Jordan structure. The same criterion applied to the left kernel alone also suffices.

Choose $`e\in\{0,1,-1\}`$ with $`M=A+(d-e)P`$ integral. It equals $`A`$ on $`K^\perp`$, acts as $`-eI`$ on $`K`$, and has squared Frobenius norm $`R+e^2 s`$. Every integral matrix has rank at most its squared Frobenius norm: use the number of nonzero columns as an intermediate bound. Modulo $`K`$ the images of $`M`$ and $`A`$ agree. Since $`K\subseteq\mathrm{im}A`$, their common projected dimension is $`m=\mathrm{rank}A-s`$. Thus $`\mathrm{rank}M\ge m+\dim M(K)=m+e^2s`$. Combining the two inequalities proves $`R\ge m`$. Transposition preserves rank and Frobenius norm. More generally one may split $`K`$ into rational mutually orthogonal summands with projections $`P_i`$ and pick possibly different $`e_i\in\{0,\pm1\}`$, provided $`\sum_i(d-e_i)P_i`$ is integral: then the same two bounds on $`\mathrm{rank}M`$ contain the common term $`\sum_i e_i^2\dim K_i`$.

For instance denominators $`L\le3`$ pass at **every shift** irrespective of height penalties. The coordinate kernel case $`L=1`$ is only the first instance. For integer $`d\ge3`$, let $`e\in\{0,1\}`$ be the parity of $`d`$ and take

```math
A=\left[-eI_2-\frac{d-e}{2}\mathbf1_2\mathbf1_2^{\mathsf T}\right]\oplus J_b(0),\qquad b\ge3
```

where $`J_b(0)`$ is the upper shift. Here both shifted kernels are spanned by $`(1,1,0,\ldots,0)`$, $`L=2`$, $`\delta=b-1`$ is unbounded, and $`h=h'=k_1,\ J=2`$. For $`d\ge3`$ both Cycle17 one-sided factors remain $`2^{B-1}>1`$. Thus the new test closes examples outside both the previous height test and the new defect-one class. This family decomposes orthogonally; the argument establishing the criterion does **not** assume a direct-sum matrix decomposition.


**General residual bound.** For any integer $`e\equiv d\pmod L`$, the same calculation gives

```math
R-m=\Delta-\delta\ \ge\ -s\max(0,e^2-1).
```

Indeed for $`e\ne0`$ the correcting matrix has image dimension $`m+s`$, and for $`e=0`$ it has image dimension at least $`m`$. Choose the least absolute residue, and use either orientation. This deficit estimate is unconditional even outside residues $`0,\pm1`$; it does not make the missing deficit vanish.

To obtain a family whose *coordinate support graph is connected*, add the two entries $`A_{1,3}=1,\ A_{2,3}=-1`$ to the preceding example. The upper block triangular form preserves the characteristic polynomial, and the new column is orthogonal to $`\mathbf1_2`$, so $`K=K'=\mathbb R(1,1,0,\dots,0)`$ still. For $`e=0`$ the upper shift now maps its first basis vector into $`(1,-1)`$ and extends its zero Jordan chain by one, hence $`\delta=b`$; for $`e=1`$ the complementary upper eigenvalue is $`-1`$ and $`\delta=b-1`$. Both orientations still incur the old height penalty. This test is not just a test on isolated diagonal blocks.


### Coordinate-support compression

Let $`S`$ be any coordinate set supporting $`K`$ and $`D=A[S,S]`$. Extend $`D`$ by zeros to the full size and let $`E=A-(D\oplus0)`$, reordering coordinates only for notation. Write $`m=\mathrm{rank}A-s,\ m_D=\mathrm{rank}D-s,\ R_D=\|D\|_F^2-sd^2`$. As the entries of the two summands are disjoint and rank is subadditive,

```math
R-m\ \ge\ (R_D-m_D)+(\|E\|_F^2-\mathrm{rank}E).
```

The final parenthesis is nonnegative by integrality. The smaller core's $`-d`$-eigenspace contains the specified copy of $`K`$, so $`R_D`$ is a nonnegative integer. If $`R_D=0`$, then $`D`$ annihilates the orthogonal complement of the copy of $`K`$ inside the core, hence $`m_D=0`$. Consequently the rank budget always holds for $`m_D\le1`$. It also holds whenever $`D`$ is invertible: the eigenvalues remaining after factoring exactly the specified $`s`$ copies of $`t+d`$ have nonzero integral product and therefore sum of squared moduli at least $`|S|-s=m_D`$, while the Schur bound puts that sum below $`R_D`$. It follows that $`|S|-s\le2`$ is sufficient at **every** shift, without a denominator or defect condition, since $`m_D=2`$ in this case forces $`D`$ invertible. The transposed criterion likewise suffices. Notably, a primitive kernel ray with at most three nonzero coordinates is covered, however large the denominator of its orthogonal projector and however large the matrix outside these coordinates.

This compression reduces a hypothetical *minimum-dimension counterexample to the rank-budget inequality* (not necessarily to the torsion estimate) to one with both kernels of full coordinate support, as an uncovered smaller core would itself violate the budget. Indeed replacing $`s`$ by the core's possibly larger actual shifted nullity $`s_D`$ only reduces $`R_D-m_D`$ by $`(s_D-s)(d^2-1)`$.


## Reproducible certificate

Run [check_schur_surplus.py](check_schur_surplus.py) with `--full` for the larger sweep. All 786,432 exact matrix/shift pairs and 21 targeted examples passed. This finite evidence is not an exhaustive proof in arbitrary dimension. For the formal scalar transfer see [Cycle18SchurPenalty](../../lean/Cycle18SchurPenalty.lean).

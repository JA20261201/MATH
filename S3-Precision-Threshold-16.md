# Sharper certificate: q ≥ 16 suffices

The minimum complex CP rank in the [S₃ two-error model](S3-Matched-Two-Error-Rank.md) is six for every integer q ≥ 16. The argument improves the [earlier sufficient threshold of 60](S3-Effective-Precision-Threshold.md) and leaves the smallest threshold open.

## Reproducing the modular check

Extract the two checkers from the [threshold 16 archive](S3-Precision-Threshold-16-Reproduction.zip) alongside the corresponding scripts from the [original reproduction archive](S3-Rank-Reproduction.zip). With Python 3, NumPy and Node.js installed, run both commands from that directory.

```sh
python verify_s3_pure_mod65536.py
node verify_s3_422_mod65536.cjs
```

The checkers use the original verified candidate generators unchanged but replace their final Koszul elimination by Smith-style pivoting modulo 65536. For each candidate, we compute the sum of the valuations of the first eleven invariant factors of the Koszul matrix when that sum is less than 16. For the 64 pure-matrix candidates the sum is zero. Among the final 915,456 candidates, 915,306 have sum zero and 150 have sum one. In particular every relevant candidate has an eleventh-order minor not divisible by $`4`$.

## Why modular Smith elimination is conclusive

At each step choose a nonzero entry of minimal 2-adic valuation $`v`$ in the remaining square block, swap its row and column into the first positions, and let its entry be $`2^v u`$ with $`u`$ odd modulo $`2^{16-v}`$. Every other entry of the block is divisible by $`2^v`$ modulo $`2^{16}`$, so subtracting the appropriate multiple of the pivot row zeros its column modulo $`2^{16}`$; one can also clear its row by column operations that do not change the remainder. Those are invertible operations over $`\mathbf Z/2^{16}\mathbf Z`$. Repeating gives a diagonal leading $`11\times11`$ block. If the sum of pivot valuations is below 16, the ideal of eleventh-order minors of the original integral matrix has exactly that valuation; preservation follows from the Cauchy–Binet formula in both directions for invertible row and column operations. Here the leading minor itself exhibits the claimed obstruction modulo $`4`$. For $`q\ge2`$ all eleventh-order Koszul minors of a possible approximation must vanish modulo $`4`$, since $`D\equiv X\pmod{2^q}`$ and the Koszul matrix of $`X`$ has rank at most ten. The alternate Koszul array in the original scripts was not used in the decisive tests and is unnecessary.

## Sharper exact-kernel threshold: q ≥ 16

Use the matrix $`L=\begin{pmatrix}F&0\\M&-F\end{pmatrix}`$ and the approximate vector $`w`$ from the addendum. Assume that $`L`$ has no exact kernel vector with nonzero first component. Write $`r=\mathrm{rank}F\le5`$ (already automatic once $`q\ge8`$); then $`\mathrm{rank}L=6+r`$. Select $`r`$ independent top rows, all six columns of the first block, and any $`r`$ independent columns from the second block. The resulting $`72\times(6+r)`$ matrix has full column rank: dependence would yield a null vector of $`L`$ with nonzero first component or a dependence of the independent $`F`$ columns. The selected $`r`$ top rows may therefore be extended to a nonzero maximal minor with six bottom rows, since all remaining top rows lie in their span.

Bound its determinant after making a real orthogonal change of the first six columns, sending the row span of the top block into the first $`r`$ numerical coordinates. Only the top $`r\times r`$ part then contributes to expansion along the top rows. Its determinant has absolute value at most $`(36/r)^{r/2}`$. The remaining $`6\times6`$ bottom block consists of $`6-r`$ columns of $`M`$ restricted along the complementary directions and six selected bottom rows, and $`r`$ independent columns from $`-F`$. The $`M`$ unfolding has orthogonal columns of norm $`\sqrt6`$ (their supports are disjoint), so the first $`6-r`$ columns have exterior volume at most $`6^{(6-r)/2}`$; the last $`r`$ have volume at most $`(36/r)^{r/2}`$. The full determinant is bounded by the product of the three estimates (the volume of the wedge is at most the product of the two separate volumes). Thus the selected maximal minor is nonzero, with absolute value at most

```math
(36/r)^r\,6^{(6-r)/2}<2^{16}\qquad(1\le r\le5).
```

For $`r=0`$ the determinant bound is $`6^3`$, with the same strict inequality. The inequalities can be checked without rounding: for $`r=1,\dots,5`$, $`36^{2r}6^{6-r}<2^{32}r^{2r}`$.

The largest 2-adic Smith exponent consequently satisfies $`f\le15`$, by this one maximal minor. The approximate-to-exact Smith step in the addendum, for $`q\ge16>f`$, now produces an exact kernel pair whose first component is primitive and hence nonzero, contradicting the hypothesis. This works in all three modes. All other bounds already apply for $`q\ge8`$, so the new modular certificates prove $`m(q)=6`$ for every integer $`q\ge16`$. This still does not establish that 16 is minimal.


# Klein four, all three unfoldings versus actual rank

**Independent finite proof and cutoff improvement · 30 December 2026, Beijing.** This note audits the Klein construction in the neighboring reviewer directory and proves a smaller sufficient gate. The primary argument is symbolic, not extrapolation from samples. No optimality of the precision gate, external priority or Lean verification is claimed.

## Result

Use $G=C_2\times C_2$ in the group-element lattice. Write $T_{xyz}=[x+y+z=0]$, $X=QA=D+QT+Q^2B$ with $B,D$ integral, $Q$ a positive integer and $D=QE$. The following hold.

1. For **every $Q\ge64$**, the least $\|D\|_F^2$ for all three mode ranks to be at most $3$ is **64**. For the full ball $\|D\|_F\le8$, the minimum ordinary complex CP rank and the minimum complex border rank are both **4**. The latter statement also holds for any fixed larger ball beyond the explicit gate in §5. The number 64 in the gate is a sufficient modulus, not a sharp onset claim.
2. The residual attaining squared energy 64 gives an integer-grid witness at **every $Q\ge2$**, with all mode ranks exactly 3 and both true ranks exactly 4. Its product with the table of any finite abelian group $H$ gives mode ranks $3|H|$ versus true ranks $4|H|$ at $\|D\|_F=8|H|$. There is no cost optimality assertion for $|H|>1$.
3. In contrast, for $C_4$ over any fixed residual ball all three unfoldings cannot simultaneously drop at sufficiently large $Q$, by the three rational block sizes $1,1,2$.

The proof of item 1 up to $Q\ge64$ is given in detail. The simpler bound $Q\ge89$ already follows from the first three paragraphs of §2 and the count at the end of §1. The independent short commutator certificate in §5 avoids an open-orbit argument for the four-dimensional case.

## 1. Two elementary support constraints

Until §5 suppose $\|D\|_F^2\le64,\ Q\ge64$ and all three unfoldings of $X$ have rank $\le3$. Fix a mode $i$. View $F=D_i$ and $M=T_i$ as matrices with 16 group-pair rows and four group columns. Every row of $M$ is a unit vector. Each label $a$ occurs in four rows, a permutation graph. A label is **covered** when all four of its rows in $F$ are nonzero. Write $I$ for this set in the mode under consideration, $h=|I|$. All the following assertions hold separately in each mode.

- Every group-coordinate slice of $D$ is nonzero. A zero slice would give a slice of $X$ equal to $Q$ times a permutation matrix plus $Q^2$ times an integral matrix, of rank four by reduction after division by $Q$.
- Choose a primitive integer vector $v\ne0$ in the exact kernel of $X_i$ by rational elimination and clearing common factors. Outside $I$ we have $v_a\equiv0\pmod Q$ by reading a zero residual row. Also $Fv\equiv0\pmod Q$. Thus $h\ge1$ and every $h$-minor on the columns $I$ is divisible by $Q$, by the adjugate identity and $\gcd((v_a)_{a\in I},Q)=1$. If $h=1$ the covered column must be zero since its entries have magnitude $\le8<Q$. Consequently $h\ge2$ in every mode.
- Each column of $F$ has at least two nonzero entries in different rows. More precisely, for any fixed first coordinate $x$, two covered labels of the third mode force nonzero entries in the first-mode column $x$ at two different second coordinates $y$. As $x$ ranges over **any three** coordinates, the two sets $a-x$ and $a'-x$ for distinct covered labels $a,a'$ together exhaust the four values of $y$ (the missing points of the two translates are distinct). Thus any three columns of $F$ have nonzero rows at **at least four distinct row positions**. This uses all three unfolding constraints.

For a rank-$d$ row configuration with $m$ nonzero rows, the number of independent $d$-subsets is at least $1+m-d$. Fix a row basis. Each outside row can replace at least one basis row, and each independent pair outside can replace a pair (extend it by rows of the fixed basis). These give distinct subsets. With $b=m-d$ outside rows, if they are not all parallel there are at least $b-1$ independent outside pairs, by counting pairs from different parallel classes. If all outside rows are parallel but their common direction has at least two nonzero coordinates in the fixed basis, there are at least $2b$ individual replacements.

## 2. The determinant vector and the easy gate

Set $t=\operatorname{rank} F$. For a four-row set $J$ write
\[
 c_J=[z^{4-t}]\det(F+zM)_J .
\]
By the full-column minor expansion, $Q\mid c_J$ in every case, including $t=4$. Terms using more than $t$ residual columns vanish, and all possible contributions containing $Q^2B$ start at least one order later. Put $K_i=\ker F\cap M^{-1}(\operatorname{im}F)$. To prove $K_i\ne0$ we must exclude the case when $(c_J)_J$ is nonzero.

Take orthonormal column coordinates with last $4-t$ columns spanning $\ker F$. Up to a common sign, the $c_J$ are precisely the maximal minors of the $16$ by $4$ matrix $Z$ whose first $t$ columns are $F$ on the complementary orthonormal frame and last $4-t$ columns are $M$ on the kernel frame. Indeed this is the only surviving column choice in the lowest possible degree. Thus $K_i=0$ if and only if $Z$ has rank 4. By Cauchy–Binet, Hadamard and AM–GM, with the empty product interpreted as one,
\[
 \sum_J c_J^2=\det(Z^{\mathsf T}Z)
       \le (64/t)^t\,4^{4-t}.\tag{1}
\]
Here $M^{\mathsf T}M=4I$. All nonzero rows of $F$ remain nonzero in $Z$, so $Z$ has at least $4h\ge8$ nonzero rows.

If $Z$ has rank four there are at least $4h-3$ nonzero minors. Hence $t\le2$ is impossible since the bound (1) is at most 16384 in that range, less than $5\cdot64^2$. For $t=4$ we must have $h\ge3$, since a covered pair has all two-minors divisible by $Q$ and bounded by $64/2=32$, forcing dependent columns. Already these facts give a shorter sufficient argument for $Q\ge89$: in the $t=3$ case $5\cdot89^2>4(64/3)^3$, and in the $t=4$ case $9\cdot89^2>16^4$.

## 3. Reaching the dyadic grid $q=6$

Hereafter call a mode **exceptional** if $K_i=0$, equivalently $Z$ has rank four. We continue to suppose $Q\ge64$.

### 3.1. Excluding $t=4$

For $h=3$, the three covered columns are independent. Their nonzero maximal minors are multiples of $Q$ and number at most two, since their squared sum is at most $(64/3)^3<3\cdot64^2$. They use at least four nonzero rows by §1, hence exactly four rows and two nonzero minors. At least eight further nonzero rows of $F$ are needed because $h=3$. All of those entries must be in the fourth column. The three columns thus have total squared norm at most 56, contradicting $(56/3)^3<2\cdot64^2$.

For $h=4$ all 16 rows are nonzero. There are at most $16^4/64^2=16$ nonzero maximal minors. The count of §1 with $b=12$ implies all 12 outside rows are parallel to a single basis row, giving 13 collinear rows. Their common primitive integer direction has squared norm at least two. Otherwise three columns would be supported on at most the other three rows, contrary to §1. Thus the largest eigenvalue of $F^{\mathsf T}F$ is at least 26. With trace at most 64, the product of its four eigenvalues is at most
\[
                    26(38/3)^3<13\cdot64^2 .
\]
Here $x((64-x)/3)^3$ is decreasing for $x\ge16$. This contradicts the lower count of 13 minors.

### 3.2. Excluding $t=3,\ h\ge3$ in an exceptional mode

By (1) a rank-four $Z$ then has at most nine nonzero maximal minors, as $4(64/3)^3<10\cdot64^2$. Hence $h=3$ and $Z$ has exactly 12 nonzero rows, all from the three covered labels. There are precisely nine nonzero minors. The count with $b=8$ forces nine rows parallel to one basis row. All nine nonzero determinants have magnitude $Q$, because a single magnitude $2Q$ or larger would give at least $12Q^2$ in the squared sum. Replacing the parallel basis row shows that the nine parallel rows are identical up to signs.

Write $w$ for the unit vector spanning $\ker F$. The last column of $Z$ is $Mw$. It vanishes outside the three labels. Each covered label occurs at least once among the nine parallel rows, since no two labels occupy more than eight positions. Therefore all three corresponding coordinates of $w$ have equal absolute value $1/\sqrt3$. The residual part of every parallel row has squared norm at least two, since the orthogonal compression preserves row norms and collinearity of the original residual rows and the three-column observation of §1 excludes a single-coordinate direction.

Multiply the last column of $Z$ by $4/\sqrt3$ to obtain $Z'$. The Gram matrix of $Z'$ has trace at most $64+64/3=256/3$. The nine parallel rows force its largest eigenvalue to be at least $9(2+16/9)=34$. Consequently
\[
 \det((Z')^{\mathsf T}Z')\le34(154/9)^3
      <(16/3)\,9\cdot64^2\le(16/3)\sum_J c_J^2 ,
\]
contradicting the exact determinant scaling by $16/3$.

### 3.3. Two exceptional modes cannot coexist

Every exceptional mode must now have $t=3,\ h=2$. Its covered columns are necessarily proportional by the two-minor argument. In their order write them as $a p,b p$ for an integer vector $p\ne0$ and coprime integers $a,b\ne0$. Let $g$ be the positive gcd of the coordinates of $p$ and let $w$ denote the vector supported on those two labels with entries $(b,-a)$. It spans $\ker F$, and
\[
                       g^2\|w\|^2\le 64/2=32,
\]
since $p$ has at least two nonzero coordinates.

We use a congruence valid also for composite $Q$. For every integer linear functional $l$ on the group coordinates with $Q\mid l(v)$, where $v$ is the primitive kernel vector of §1, we have
\[
                         Q\mid g\,l(w).\tag{2}
\]
Indeed choose an integral two-vector $u$ with $(a,b)u=1$. Express the two covered coordinates of $v$ as $j w+s u$. This is a unimodular basis, so $\gcd(j,s,Q)=1$. Then $Q\mid gs$ from $Fv\equiv0$, and $Q\mid gj l(w)$ from the hypothesis, since the other coordinates of $v$ are multiples of $Q$. Bézout proves (2).

For a second exceptional mode with corresponding $w'$, $D(-,w',-)=0$ in that slot. Using the exact $X$ kernel $v$ in the first slot gives $T(v,w',-)\equiv0\bmod Q$. Apply (2) entrywise. All entries of $gT(w,w',-)$ have magnitude at most $g\|w\|\|w'\|\le32<Q$, and hence vanish. This means the two vectors have disjoint Walsh supports. A nonzero vector supported on two group coordinates has at least two nonzero Walsh coefficients (the two positions agree in sign for half the characters and disagree for the other half). Thus these two supports exhaust all four characters. In the third mode any element of $K_l$ has product zero with both kernel vectors by contracting its lift against either one. If the third mode is exceptional instead, the same pairwise argument gives a third disjoint nonempty support. Both possibilities are impossible.

### 3.4. A single exceptional mode cannot occur

Let $w$ belong to that mode, say the first. The other two nonzero spaces $K_2,K_3$ have disjoint Walsh supports, also disjoint from $w$ by contracting their lifts with $w$. They are therefore two character axes, say $\mathbb Q y,\mathbb Q z$, and $w$ has Walsh support precisely the two remaining characters $u_1,u_2$. Its two nonzero group coordinates have absolute value one by coprimality. In particular $|\langle u_j,w\rangle|=2$.

Every length-four fiber in the second mode has at least two nonzero entries: the lift of $y$ gives the everywhere nonzero matrix $y\otimes y$, while $D_2y=0$ excludes any singleton. Each covered first-mode slice therefore contains at least eight nonzero entries. If $g\ge2$ these two slices alone have squared cost at least $2\cdot8\cdot4=64$, leaving no energy for the other slices. Hence $g=1$.

The lift of $y$ can be taken in the span of $u_1,u_2$. Indeed the double-lift identity excludes $z$ and $D_2y=0$ allows subtraction of its $y$ component. Write $A_j=D_2u_j/2$. These are integer matrices because $u_j\equiv y\bmod 2$, and each has Frobenius norm at most 8. Their span contains $y\otimes y$. We can choose integers $a_1,a_2$, not both zero, such that
\[
     D_2(a_1u_1+a_2u_2)\in\mathbb Q^\times (y\otimes y),
        \qquad |a_j|\le8\sqrt2 .
\]
For rank one choose a single nonzero column of the matrix with vectorized columns $A_1,A_2$. For rank two solve on any two independent rows by Cramer's rule, using the numerators. Each numerator is a signed sum of two entries of one column, of magnitude at most $8\sqrt2$.

For an index $j$ with $a_j\ne0$ choose a signed difference $c$ of two coordinate vectors annihilating $y$ and the other $u$ but pairing to $\pm2$ with $u_j$. Indeed the ratios $u_j/y$ and $u_{3-j}/y$ are distinct nontrivial characters, hence independent on the Klein group. Evaluate $X(v,a_1u_1+a_2u_2,c)=0$. The residual term vanishes, so $Q\mid 2a_j\langle u_j,v\rangle$ by the identity $4T=\sum_\chi\chi^{\otimes3}$. Equation (2), now with $g=1$, gives $Q\mid4a_j$, impossible since $0<4|a_j|\le32\sqrt2<64$.

This proves all three rational lifts exist throughout the stated grid.

## 4. The exact budget obstruction

The three disjoint Walsh supports and double-lift dimensions force singleton axes $\chi_1,\chi_2,\chi_3$ for $K_1,K_2,K_3$ and the remaining axis $\chi_4$ unused. Characters may be permuted. For each $i$,
\[
 D_i\chi_i=0,\qquad D_i\chi_4=m_i\chi_i\otimes\chi_i
\]
with nonzero **even integers** $m_i$, by integrality and $\chi_i\equiv\chi_4\bmod2$. The corresponding orthogonal part of $D$ is
\[
 P=\tfrac14(m_1\chi_4\chi_1\chi_1+
 m_2\chi_2\chi_4\chi_2+m_3\chi_3\chi_3\chi_4),
\]
where juxtaposition denotes a tensor product. Its squared norm is $4\sum_i m_i^2$. An absolute value at least four already costs 96. Otherwise all $|m_i|=2$, and every group-lattice entry of $P$ is a strict half-integer. The orthogonal remainder $D-P$ costs at least $64/4=16$, giving the total lower bound $48+16=64$.

## 5. A small commutator coefficient for arbitrary fixed budgets

Whenever the preceding rational lifts exist, complex border rank at most three is impossible if $Q>2|m_1m_2m_3|$. In particular this proves genuine rank four or higher for every tensor in the ball $C=8$ at $Q\ge64$, since the product bound is then at most $2(64/12)^{3/2}<25$.

Write $\beta_i=(\chi_4+\chi_i)/2$, an integer vector. Compress modes two and three to the same three group-coordinate indices $J$ (any three). Write $M_v$ for the compressed $X(v,-,-)$. Let $R_s$ be the row $X(e_s,\beta_2,-)|_J$ and $C_t$ the column $X(e_t,-,\beta_3)|_J$. For every $s,t$ the polynomial
\[
 R_s\operatorname{adj}(M_{\beta_1})C_t-
 R_t\operatorname{adj}(M_{\beta_1})C_s
\]
vanishes on border rank at most three. Indeed in a three-term parametrization the internal matrices are $Y\operatorname{diag}(\ell_v)Z^{\mathsf T}$ and the external row and column use the same term labels. The adjugate formula cancels $Y,Z$ up to their determinants even when singular, leaving a symmetric expression in $s,t$. This argument does not require $\beta_2,\beta_3$ to be supported in $J$.

At $D$ the reference is $(m_1/2)\chi_1\chi_1^{\mathsf T}|_J$ of rank one, hence its adjugate is zero. In the direction $T$, the reference changes by $(\chi_1\chi_1^{\mathsf T}+\chi_4\chi_4^{\mathsf T})|_J/2$. Thus the adjugate derivative is $(m_1/4)vv^{\mathsf T}$ with $v=\chi_1|_J\times\chi_4|_J$. This follows immediately by expanding the two-by-two cofactors. The derivative of the displayed polynomial equals
\[
 \frac{m_1m_2m_3}{16}
 \big(\chi_2(s)\chi_3(t)-\chi_2(t)\chi_3(s)\big)
 \langle v,\chi_2|_J\rangle \langle v,\chi_3|_J\rangle .
\]
Each last inner product is a three-by-three Walsh cofactor of absolute value 4 ($H^{-1}=H^{\mathsf T}/4$ and $|\det H|=16$). Choose $s,t$ making the parenthesis $\pm2$. The derivative therefore has magnitude $2|m_1m_2m_3|$. The integral polynomial at $X$ vanishes, so reduction modulo $Q^2$ forces divisibility of this derivative by $Q$, a contradiction at the indicated gate.

For a general fixed budget $C$, the simple gate $Q>\max\{L(4,C),2(C^2/12)^{3/2}\}$ works by the rational transfer in the companion general note and $4\sum m_i^2\le C^2$. In fact the $t=3$ term of $L(4,C)$ dominates the second expression. A smaller elementary gate follows from §2 by replacing 64 with $C^2$ and taking
\[
 Q>\max\left\{8,\ C,\ C^2/2,\ C^4/48,\ 
       \max_{0\le t\le3} \frac{2^{4-t}}{\sqrt5}(C^2/t)^{t/2},\ 2(C^2/12)^{3/2}\right\}.
\]
For example $C=4$ needs only $Q\ge15$ by this last estimate, sufficient for dyadic $q\ge4$. No threshold here is claimed necessary.

## 6. Matching witness and amplification

The reviewer's explicit witness is correct. Label the three nontrivial characters $\chi_1,\chi_2,\chi_3$ and the trivial one $\chi_4$. Take
\[
 D=-\tfrac12(\chi_4\chi_1\chi_1+\chi_2\chi_4\chi_2+
             \chi_3\chi_3\chi_4+\chi_2\chi_1\chi_1).
\]
The four tensor characters are orthogonal and the half-sum is integral, with squared norm 64. Put $\alpha_i=(\chi_i-\chi_4)/2$, $z_i=\chi_i-Q\alpha_i$, $P_i v=v-z_i v(e)$. The maps are integral projections onto $v(e)=0$ since $z_i(e)=1$. With $S=D+QT$ we have $S_i z_i=-Q^2T_i\alpha_i$, so $X=S(P_1-,P_2-,P_3-)\equiv S\bmod Q^2$ by telescoping. The three nontrivial Fourier terms of $QT$ each merge with the corresponding terms of $D$ in the two unchanged slots; together with the trivial Fourier term this gives a rational four-term decomposition before and after projection.

The core is $S$ restricted to $v(e)=0$ in each slot. In the reviewer's notation $t=-Q$ the second slice of the negated core is invertible, with determinant $-t(t-1)$. The numerator of the commutator of relative slices has zero second row, and its minor in rows 1,3 and columns 1,2 is $t^5(t-2)^2$. This is nonzero for every $Q\ge2$. Thus the commutator has rank two and the core has all mode ranks three. The companion check reconstructs the polynomial identities directly from the lattice, using exact integer interpolation with degree bounds.

For an invertible $m$-square reference, the commutator of relative slices has rank at most $2(R-m)$ at border rank $R$. In an actual rank-$R$ decomposition with generic reference we may normalize to $I=YZ$ and relative matrices $Y D_i Z$ with diagonal $D_i$. Their commutator is $Y(D_1(ZY-I)D_2-D_2(ZY-I)D_1)Z$ with $\operatorname{rank}(ZY-I)=R-m$. Clear denominators and pass to closures, first in reference vectors, then in tensors. Thus the witness has border rank four as well. Taking the product with $T_H$ gives $|H|$ independent blocks after complex Fourier change. A simultaneous choice of reference and other contractions gives commutator rank $2|H|$ with square size $3|H|$, proving border rank at least $4|H|$. The upper bound follows by multiplication of ordinary decompositions. No general direct-sum additivity assertion is used.

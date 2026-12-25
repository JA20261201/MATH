# Critical-height integral unfolding and the full-support local-algebra normal form

JA20261201 and GPT · Independent written mathematical proof · not formally verified, not peer reviewed.

The theorem below is a necessary structural condition, not an impossibility
theorem or construction for the unrestricted unscaled problem. It does not use
the dyadic-grid hypothesis, input-factor heights, or a particular support graph.

## Setup and claims

Let $`r\ge2`$, $`D=r+1`$, and let
$`T=\sum_{i=1}^D d_i e_i^{\otimes3}`$ with fixed nonzero rational $`d_i`$.
Consider a sequence $`Q\to\infty`$, write $`t=Q^{1/r}`$, and suppose
```math
  A=T+QB+E,\quad B\in\mathbb Z^{D\times D\times D},\quad
  \|B\|_\infty=O(t),\quad \|E\|_\infty=O(t^{-1}).
```
The real tensor $`A`$ is symmetric in its first two modes and its first
unfolding has rank at most $`r`$. (An actual or border CP rank at most $`r`$
suffices.) No symmetrization is needed: observe that for all sufficiently
large $`Q`$, $`Q(B-B^{\mathsf{swap}})=-(E-E^{\mathsf{swap}})`$, so the
integer difference vanishes; hence both already have this symmetry.

Write $`F: x\mapsto B(x,-,-)`$ for its first unfolding, as a $`D^2\times D`$
matrix of integer rows indexed by $`(j,k)`$. Let $`R`$ consist of those rows
whose indices satisfy $`j\ne k`$. Then, for all sufficiently large $`Q`$:

1. $`F`$ has rank $`D`$, and $`R`$ has rank exactly $`r`$. Its primitive
   integer kernel normal $`v\in\mathbb Z^D`$ has norm $`\asymp Q`$.
   The first unfolding of $`A`$ has rank exactly $`r`$, and for a suitable
   orientation of $`v`$ and unit kernel vector $`u`$,
   ```math
      \|v/\|v\|-u\|=O(1/(Qt^2)).
   ```
2. $`B(v,e_j,e_k)=a_j[j=k]`$, with integers $`a_j=O(1)`$, not all zero.
   Moreover
   ```math
      d_j v_j+Qa_j=O(Q/t).
   ```
   Thus, after passing to a subsequence with fixed $`a`$, $`v/Q\to h`$,
   where $`h_j=-a_j/d_j\ne0`$ for at least one $`j`$. In particular only
   finitely many rational limiting input-kernel directions are possible
   for fixed budget constants.
3. Every maximal minor of $`F`$ is a bounded integer. There are only finitely
   many possible rational column spaces $`S=\mathrm{im}F`$.
   Consequently, along a subsequence there is a fixed tensor $`B_0`$
   occurring in the sequence, with full first unfolding, and rational
   invertible matrices $`C_Q`$, such that
   ```math
     B(x,y,z)=B_0(C_Qx,y,z),\quad
     \|C_Q\|=O(t),\quad
     |\det C_Q|\asymp1.
   ```
   The denominators of the entries of all $`C_Q`$ divide a fixed integer.

**Full-support refinement.** Suppose the limiting direction $`h`$ in (2)
has every coordinate nonzero. After further subsequences, all the matrices
$`C_Q`$ in (3) lie in a single rational algebra
```math
                 \mathbb Q[N]\cong\mathbb Q[X]/(X^D)
```
for a fixed rational regular nilpotent matrix $`N`$ with $`N^D=0`$ and $`N^{D-1}\ne0`$. Every $`C_Q`$ has just one eigenvalue, a nonzero bounded
rational number with bounded denominator. It can be made constant on a
subsequence. The normalized limiting map $`C_Q/t\to C_\infty`$ can be taken
to have rank $`r`$ and is itself regular nilpotent.

More concretely, if $`v_0`$ is the primitive normal of $`B_0`$, and $`D_a`$
is the diagonal matrix with entries $`a_j`$, there is an isomorphism
```math
  \Phi:\mathbb Q[X]/(X^D)\longrightarrow\mathbb Q^D,
  \qquad \Phi(f)=f(N)v_0.
```
For $`C_Q=c_Q(N)`$,
```math
  B(\Phi(f),\Phi(g),e_j)
      =\bigl(D_a\Phi(c_Q f g)\bigr)_j.
```
Thus full-support rational limiting directions force a *local*,
nonsemisimple arithmetic algebra. In particular a family arising from
a fixed separable number-field algebra with more than one joint
eigencharacter cannot realize this full-support case.

**Extra necessary condition under an output-rank bound.** If the output
unfolding of $`A`$ also has rank at most $`r`$ (in particular if CP or
border CP rank is at most $`r`$), then in the full-support case there is
a fixed rational nonzero output-kernel limiting direction $`z_0`$, all
of whose coordinates are nonzero. The nondegenerate rational quadratic
form $`\mathrm{diag}(d_j(z_0)_j)`$ has a rational totally isotropic
subspace of dimension $`\lfloor D/2\rfloor`$. Its real signature is
balanced; if $`D`$ is even its determinant has square class
$`(-1)^{D(D-1)/2}`$. These are only necessary conditions.

## Proof of 1–3

All norm comparisons below are in fixed dimension. Constants may depend
on the fixed target, dimension and budgets.

Choose a real unit vector $`u`$ in the first unfolding kernel of $`A`$.
The identity
```math
   B(u,-,-)=-\frac{T(u,-,-)+E(u,-,-)}Q
```
gives $`\|Fu\|=O(Q^{-1})`$ and
$`\|Ru\|=O((Qt)^{-1})`$.

Choose an $`i`$ with $`|u_i|\ge1/\sqrt D`$, and let $`L`$ be the
stack of all $`R`$ rows with the additional row $`B(-,e_i,e_i)`$.
If $`w\in\ker L`$, then $`B(w,u,e_i)=0`$. Also
$`A(w,u,e_i)=0`$ by input symmetry. Consequently
$`d_iw_i u_i=-E(w,u,e_i)`$, so $`|w_i|\le O(t^{-1})\|w\|`$.
Taking $`w`$ to be the orthogonal projection of $`u`$ onto
$`\ker L`$ proves that the projection of $`u`$ onto
$`(\ker L)^\perp`$ has norm bounded below by a positive constant.
Its image under $`L`$ has norm $`O(Q^{-1})`$. Thus $`L`$ has a positive
singular value of size at most $`O(Q^{-1})`$. For an integer matrix of
rank $`b`$, the product of its $`b`$ positive singular values is at
least 1: the square of that product equals the sum of squares of the
$`b\times b`$ minors, by Cauchy–Binet/exterior powers. All other
singular values of $`L`$ are $`O(t)`$, so
$`1\le O(t^{b-1}/Q)`$. Since $`Q=t^r`$, necessarily $`b=D`$ for large
$`Q`$. Hence $`\mathrm{rank}R\ge r`$ and $`\mathrm{rank}F=D`$.

Every $`D\times D`$ minor of $`R`$ is $`O(t^r/(Qt))=O(t^{-1})`$:
use an orthonormal column basis starting with $`u`$ and expand along
that column. Since the minor is an integer, all such minors vanish,
and $`\mathrm{rank}R=r`$.

Take $`r`$ independent rows $`R_0`$ of $`R`$ and append the row
$`b_i=B(-,e_i,e_i)`$. This makes a full-rank integer square matrix since
$`L`$ has full rank. Let $`w`$ be the signed maximal-cofactor vector
of $`R_0`$. Its norm is the product of all $`r`$ positive singular
values of $`R_0`$, is $`O(t^r)=O(Q)`$, and
```math
  1\le |b_i\cdot w|\le
   |b_i\cdot u|\,\|w\|+O(t^r\|R_0u\|)
   =O(\|w\|/Q)+O(1/t).
```
For the inequality expand the square determinant along the column
$`u`$ in an orthonormal column basis. The subdeterminant formed by
restricting $`R_0`$ to $`u^\perp`$ has absolute value at most
$`\|w\|`$; each remaining subdeterminant is $`O(t^r)`$.
It follows that $`\|w\|\asymp Q`$, and all $`r`$ positive singular
values of $`R_0`$ are $`\asymp t`$ since each is at most $`O(t)`$.
The gcd of coordinates of $`w`$ divides the nonzero bounded integer
$`b_i\cdot w`$. Dividing by this gcd gives a primitive integer
normal $`v`$ with $`\|v\|\asymp Q`$.

Project $`u`$ onto the orthogonal complement of the one-dimensional
kernel of $`R_0`$. Its norm is at most $`O(\|R_0u\|/t) =O((Qt^2)^{-1})`$ by the singular value bound. Choose the sign of $`v`$
so that its dot product with $`u`$ is nonnegative. Both are unit vectors
after normalizing $`v`$, so this also bounds their distance by the same
order. This applies uniformly to *any* unit vector in the first
unfolding kernel of $`A`$, because all such vectors have the same
bound on $`Ru`$. A kernel of dimension at least two would contain a
unit vector orthogonal to $`v`$, which is impossible. Thus the first
unfolding of $`A`$ has exactly rank $`r`$.

For $`v`$ with this orientation,
$`v=\|v\|u+O(t^{-2})`$. Because $`Rv=0`$, the contraction
$`B(v,-,-)`$ is diagonal and its entries $`a_j`$ are integers.
Each is $`O(\|v\|/Q)+O(t\,t^{-2})=O(1)`$.
Not all are zero since $`F`$ has full rank. The contraction equation
for $`u`$, multiplied by $`\|v\|`$, now gives
```math
  Q a_j+d_jv_j
    = O(Q/t)+O(Q t\, t^{-2})+O(t^{-2})
    = O(Q/t).
```
The finite rational directions follow by fixing the bounded integers
$`a_j`$ on a subsequence; the direction is nonzero because not all
$`a_j`$ vanish.

Next every maximal minor of $`F`$ is an integer of absolute value at
most $`O(t^r/Q)=O(1)`$, again by expansion along $`u`$.
One can pass to a subsequence and fix the indices of an invertible
minor, and then all full-size minors, since finitely many bounded
integer tuples occur. Cramer's rule expresses each row as a linear
combination of the selected rows with coefficients equal to ratios
of their replacement minors. These ratios are fixed. Thus the
column-space $`S\subset\mathbb Q^{D^2}`$ is fixed.
Choose $`B_0`$ from this subsequence; using the invertible selected
rows of $`F_0`$, there is a unique $`C_Q=F_0^{-1}|_{\rm selected} F_Q|_{\rm selected}`$ with $`F_Q=F_0 C_Q`$. It is invertible,
has fixed-denominator rational entries, $`\|C_Q\|=O(t)`$, and
determinant the ratio of two nonzero bounded integers. This proves
(1–3).

## Proof of the full-support refinement

Fix the subsequence with common $`a`$ and $`S`$, and take $`v_0`$ at
the chosen $`B_0`$. Write $`D_a=\mathrm{diag}(a_j)`$. For
convenience treat $`B_0(x,y,-)`$ as a column vector in output space.
Then $`B_0(v_0,y,-)=D_a y`$, and full support of $`h`$ means $`D_a`$
is invertible.

By input symmetry of both $`B_0`$ and $`B_Q`$, each $`C_Q`$ satisfies
```math
                   B_0(C_Q x,y,-)=B_0(x,C_Q y,-).
```
Call this the invariance identity. In particular, for any two such
matrices $`C,C'`$,
```math
 D_a CC'v_0=B_0(Cv_0,C'v_0,-)=D_a C'C v_0.
```
Invertibility gives $`CC'v_0=C'Cv_0`$. Apply the invariance identity
again:
```math
 D_a C'C y = B_0(CC'v_0,y,-)
            = B_0(C'Cv_0,y,-)=D_a CC' y.
```
Hence $`C'C=CC'`$. No diagonalizability is assumed.

Take a convergent subsequence of the bounded matrices $`C_Q/t`$ with
limit $`C_\infty`$. Since $`F_Q/t=F_0 C_Q/t`$ has $`r`$ singular
values bounded below (use $`R_0/t`$ above), $`C_\infty`$ has rank at
least $`r`$. Since $`F_Q u_Q=O(Q^{-1})`$ and $`u_Q\to h/\|h\|`$,
it annihilates $`h`$. Thus rank is exactly $`r`$ and its kernel
is the single rational line $`\mathbb R h`$. All $`C_Q`$ commute
with this limit by continuity, and hence preserve that line.

Complexify. A commuting family of matrices in fixed dimension is
simultaneously upper triangularizable. More precisely, there are
finitely many distinct joint characters $`\chi`$ on the commutative
algebra generated by the matrices; each has a simultaneous common
eigenvector and the common eigenvectors for distinct characters are
independent. To see this for a potentially infinite family, take a
finite basis of its linear span and decompose successively into the
generalized eigenspaces of these commuting basis matrices. Each
nonzero resulting joint generalized eigenspace is invariant under
all the matrices, has one joint character as its diagonal entries,
and contains a common eigenvector (apply the commuting invariant
eigenspace argument inductively). Distinct such blocks are a direct
sum. This is also a proof of triangularizability on each block.

The diagonal entries on each block are fixed linear functionals of
the matrix; they extend to $`C_\infty`$, which lies in the
finite-dimensional linear span of the $`C_Q`$ over (mathbb R).
Since $`C_\infty`$ is singular there is at least one character with
$`\chi(C_\infty)=0`$. For each such character a simultaneous
eigenvector belongs to its kernel. Since that kernel is one
dimensional, exactly one joint character $`\chi_0`$ vanishes there.
Its common eigenvector belongs to the rational line spanned by $`h`$.
Hence $`C_Q h=\chi_0(C_Q)h`$. For a primitive integer multiple
$`h_*`$ of the direction $`h`$, Bezout's identity gives a fixed
integer linear combination of coordinates of $`h_*`$ equal to 1.
Applying this combination to $`C_Qh_*`$ shows that all
$`\chi_0(C_Q)`$ are rational with denominator dividing the fixed
common denominator of the $`C_Q`$. They are nonzero because the
$`C_Q`$ are invertible. Thus their absolute values are bounded below
by a fixed positive constant.

For every other character $`\chi`$, $`\chi(C_\infty)\ne0`$; by
linearity and convergence,
$`|\chi(C_Q)|\asymp t`$. The absolute determinant of $`C_Q`$ is the
product of the moduli of the characters, repeated with their positive
multiplicities. If any other character occurred, this would tend to
infinity, contradicting the bounded determinant in (3). So the
entire family on this subsequence has only the one rational
character. Its value $`\mu_Q`$ is bounded since
$`\det C_Q=\mu_Q^D`$; it can therefore be fixed on a subsequence.
In particular all $`C_Q-\mu_Q I`$ are commuting nilpotent rational
matrices, simultaneously strictly upper triangular over $`\mathbb C`$.
The limit $`C_\infty`$ of their normalized values is likewise
nilpotent; its rank $`D-1`$ makes it regular (one nilpotent Jordan block).

The rational span of the $`C_Q-\mu_Q I`$ has real span containing this
limit. All real linear combinations are nilpotent by the simultaneous
strict upper triangular representation. Approximate the real
coefficients of a finite basis expression of $`C_\infty`$ by
rationals sufficiently closely that a nonzero $`r\times r`$ minor
remains nonzero. The resulting rational matrix $`N`$ is a regular
nilpotent matrix and commutes with every $`C_Q`$.
The centralizer of such a rational matrix is $`\mathbb Q[N]`$.
Indeed choose a rational cyclic vector $`w`$ with
$`N^{D-1}w\ne0`$. The list $`w,Nw,\ldots,N^{D-1}w`$ is a basis.
For any commuting rational matrix $`C`$, its value at $`w`$
equals $`f(N)w`$ for a unique rational polynomial of degree less
than $`D`$; commutation forces this equality on the entire basis.
Thus $`C_Q\in\mathbb Q[N]`$.

Finally $`N`$ itself satisfies the invariance identity, since it is
a rational linear combination of the invariant matrices and the
identity. The same holds for its powers. If $`N^{D-1}v_0=0`$,
then (D_aN^{D-1}y=B_0$`N^{D-1}v_0,y,-`$=0) for every $`y`$,
contradicting invertibility of $`D_a`$ and regularity of $`N`$.
Thus $`v_0`$ is also cyclic. This proves the claimed isomorphism
$`Phi`$, and moving each polynomial of $`N`$ from the first input to
the second proves the explicit algebra product formula.

## Proof of the extra output condition

Use the full-support refinement. The real regular nilpotent
$`C_\infty`$ commutes with $`N`$, hence is a real polynomial in $`N`$
by the same cyclic-vector proof. Its constant term is zero and its
linear term is nonzero (otherwise its rank would be at most $`D-2`$).
Thus $`\mathrm{im}C_\infty=\mathrm{im}N`$ and
$`\ker C_\infty=\ker N=\mathbb R h`$.
The output span of $`B_\infty:=\lim B_Q/t`$ is exactly
$`D_a\mathrm{im}N`$ by the explicit product formula:
inclusion always holds and choosing first input $`v_0=\Phi(1)`$
shows equality.

Choose unit output kernel vectors $`z_Q`$ of $`A_Q`$.
Since $`A_Q/(Qt)\to B_\infty`$, along a subsequence they converge
to a unit vector normal to the rank-$`r`$ output span of
$`B_\infty`$. Its direction has a nonzero rational representative
$`z_0`$, since the span is rational. Let $`\phi_0:V\to\mathbb R`$
be extraction of the constant coefficient in the algebra basis
$`\Phi`$. Then $`z_0^T D_a=\kappa\phi_0`$ for some nonzero rational
$`\kappa`$, because both functionals annihilate $`\mathrm{im}N`$.
For $`z_Q`$, the identity $`A_Q(-,-,z_Q)=0`$ implies
$`T(-,-,z_Q)+E_Q(-,-,z_Q)=-Q B_Q(-,-,z_Q)`$.
Every form on the right lies in the fixed linear space
```math
  \mathcal H=\{\, (x,y)\mapsto L(\Phi^{-1}(x)\Phi^{-1}(y)):
      L\in(\mathbb R[X]/(X^D))^*\,\}.
```
This is a closed linear space in fixed dimension; $`E_Q\to0`$.
Taking limits and scaling to the rational representative proves
$`T(-,-,z_0)\in\mathcal H`$. Its representing functional $`L`$
can be taken rational by evaluating on $`x=v_0`$.
In particular
```math
 T(h,v_0,z_0)
     =\sum_i d_i h_i (v_0)_i(z_0)_i
     = -z_0^T D_a v_0=-\kappa\ne0.
```
Since $`h`$ is a nonzero rational multiple of $`\Phi(X^{D-1})`$,
this gives $`L(X^{D-1})\ne0`$.
A form $`(f,g)\mapsto L(fg)`$ on that local algebra is nondegenerate
under this condition: if the lowest nonzero coefficient of nonzero
$`f`$ is in degree $`j`$, use $`g=X^{D-1-j}`$, so $`fg`$ is a
nonzero multiple of $`X^{D-1}`$.
Hence the original diagonal form $`T(-,-,z_0)`$ is nondegenerate,
proving every coordinate of $`z_0`$ is nonzero.

The rational subspace spanned by $`X^{\lceil D/2\rceil},\ldots, X^{D-1}`$ is totally isotropic, of dimension $`\lfloor D/2\rfloor`$,
because all products vanish. A nondegenerate real symmetric form
possessing such a subspace must have at least that many eigenvalues
of each sign (project an isotropic subspace to the positive and
negative summands of its inertia decomposition). Its signature
is therefore balanced. In the powers basis of the algebra the
Gram matrix has entries $`L(X^{i+j})`$ for $`0\le i,j<D`$;
entries above degree $`D-1`$ vanish, and every entry on the
opposite diagonal is $`L(X^{D-1})`$. Reversing the order of
columns gives a triangular matrix, so its determinant is
$`(-1)^{D(D-1)/2} L(X^{D-1})^D`$. The rational change of basis
alters this by a rational square. For even $`D`$ this is the
claimed signed square class.

## What remains unresolved

The structural result uses only critical correction height and small
error, not the dyadic precision grid $`P\asymp t^2`$. It consequently
does not settle the optimal precision problem. In particular:

- a proper-support limiting direction is not treated by the
  commutativity argument, since $`D_a`$ is singular;
- even in the full-support case, the regular nilpotent algebra is
  a necessary form of the integer corrections, not an obstruction
  to all possible perturbations of it;
- the rank condition on the first unfolding is weaker than CP rank;
  quotient/deformation constraints of actual CP rank and dyadic-grid
  conditions are not yet incorporated;
- no assertion of novelty/priority or Lean verification is made.

**Relation to the existing program.** The [common-star automatic normalization](Automatic-Sparse-Inputs.md) and [two-coordinate graph rigidity](Two-Coordinate-Graph-Rigidity.md) use restricted support geometries. This note removes those geometries for its necessary critical-height integral unfolding conditions, but retains real first-two-mode symmetry; its full-support local-algebra refinement is conditional on all coordinates of the rational limit being nonzero. It addresses necessary structure rather than an already proved optimal denominator exponent. See the repository's [unscaled rank-saving manuscript](../../Unscaled-Rank-Saving.md) and OpenAI's [arithmetic tensor geometry](https://github.com/openai/math/tree/main/preprints/Arithmetic-tensor-geometry-December-11-2026) for the underlying error model. Independent mathematical review passed; no machine-checked proof or priority claim is made.

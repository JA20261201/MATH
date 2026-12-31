# An explicit finite cutoff for the strict three-quarter obstruction

**JA20261201 and GPT · 30 December 2026.**

**Independent proof supplement · 30 December 2026 (Beijing).** Written mathematics, not a Lean verification or priority claim. This supplements the rational lift proof with finite low-degree equations. It includes an extension of the equality argument from the abelian case to the stated rational division-product class; it does **not** apply without change to arbitrary rational matrix components, e.g. the $M_2(\mathbb Q)$ component of $S_3$.

## Theorem

Use the model, group basis, fixed Frobenius error $C$, notation $n,Q,L(n,C)$ and division-product hypothesis of *Rational lifted kernels for matched-error group multiplication tensors*. If $4\nmid n$, the earlier effective inequality $n\ge4(n-r)$ already implies $r>3n/4$ for $Q>L(n,C)$. If $n=4k$, set
\[
 r=3k,\qquad h=r+1,\qquad M=\max(n^2,\lceil n^{3/2}C\rceil),\qquad
 Q_*=\max\{L(n,C),\,2h\,h!\,M^h\}.
\]
For every integer $Q>Q_*$, every admissible tensor has complex border rank **strictly greater** than $3n/4$ (and therefore ordinary CP rank at least $\lfloor3n/4\rfloor+1$). The cutoff is conservative. For example $n=4,C=8$, dyadic $q\ge32$ suffices; at the smaller budget $C=4$, the original, much sharper $q\ge6$ already works. The unperturbed complex Fourier witness yields **exactly 4** for both groups of order four and every fixed $C$ at sufficient precision.

## 1. Polynomial identities with bounded coefficients, valid modulo every integer

Write $X=D+QT+Q^2B$ with $D$ integral, $\|D\|_F\le C$. Let $P$ range over two templates, each homogeneous of degree $h$:
1. All $(r+1)$-minors of the three unfoldings.
2. Fix an $r\times r$ compression in slots 2 and 3 and three slices $H_a,H_b,H_0$ in slot 1; use each entry of
\[
 H_a\operatorname{adj}(H_0)H_b-H_b\operatorname{adj}(H_0)H_a.
\]
Use all cyclic rotations of this template. It suffices to start with coordinate rows/columns $1,\dots,r$ and distinct slice indices $1,2,3$, because below we allow arbitrary linear substitutions in each mode.

These vanish on complex border rank $\le r$. For the second template an actual CP decomposition, padded to $r$ terms if necessary, writes each compressed slice $H_v=Y D_v Z^{\mathsf T}$ with square $Y,Z$ and diagonal $D_v$. The adjugate product identity gives $H_a\operatorname{adj}(H_0)H_b=(\det Y)(\det Z)Y D_a\operatorname{adj}(D_0)D_b Z^{\mathsf T}$, also for singular matrices. Interchanging $a,b$ makes no difference. Polynomial identities continue to the closure. The sum of absolute coefficients of each template is at most $2h!$: for the minors use $h!$, and for each commutation entry use at most $2r^2(r-1)!=2r\cdot r!$.

Take three formal $n\times n$ matrices $U_1,U_2,U_3$ of commuting indeterminates over $\mathbb Z$. For any tensor $Y$ denote its transform by $\widehat Y(v,w,z)=Y(U_1v,U_2w,U_3z)$. Every entry of $\widehat D$ has coefficient $\ell^1$ norm at most $\|D\|_1\le n^{3/2}C$, and each entry of $\widehat T$ has coefficient norm at most $n^2$ since $T$ has exactly $n^2$ entries equal to 1. Submultiplicativity of coefficient $\ell^1$ norm yields
\[
 \|P(\widehat D)\|_1\le2h!M^h,\qquad
 \|dP_{\widehat D}(\widehat T)\|_1\le2h\,h!M^h.
\]
If $\underline{\mathrm R}(X)\le r$, $P(\widehat X)$ is the **zero polynomial**: independent arbitrary complex values of the transform entries preserve the rank upper bound. Reducing the identity first mod $Q$ gives $Q\mid P(\widehat D)$ coefficientwise, hence $P(\widehat D)=0$ because of the strict bound. Taylor expansion mod $Q^2$ now gives $Q\mid dP_{\widehat D}(\widehat T)$ coefficientwise, so this derivative also vanishes. Consequently both vanish under **all** complex linear substitutions, including rectangular compressions realized by square matrices with spare columns. No coefficient of $B$ needs to be bounded.

## 2. Equality leaves a split diagonal tensor (even when noncommutative factors are present)

From the first-order bound with $n=4k$, all occupied ideals $I_1,I_2,I_3$ and the unused ideal $U$ have dimension $k$; $K_i=I_i$. The projection of the lift $\alpha_i:K_i\to I_i\oplus U$ onto $U$ is an isomorphism $\tau_i:I_i\to U$. Indeed its kernel would put $\alpha_i(x)$ in $K_i$ and hence force $x=0$. The residual $D$ kills $I_i$ in slot $i$. With $v\in U$ in that slot, contracting by $v$ gives exactly the cyclic bilinear slice of $T$ with argument $\tau_i^{-1}v$; it is supported on $I_i$ in **both other slots**. In particular any two $U$ arguments kill $D$. All of this is rational; now extend scalars to $\mathbb C$.

Here is the noncommutative check before using diagonal matrices. Put $\lambda(a)=[1]a$. Each $I_i$ is unital, with identity $e_i$, and $\lambda(yz)$ is nondegenerate on it: $\lambda$ pairs distinct ideals to zero, and is nondegenerate on the full algebra. On $I_1$ let $H_a(y,z)=\lambda(ayz)$. In the first-slot quotient use $x=(x_2,x_3,v)\in I_2\oplus I_3\oplus U$; in the second use rows $I_1,I_3,U$, in the third columns $I_1,I_2,U$. Choose $x_2=e_2,x_3=e_3$ and $v=t\tau_1(e_1)$. The resulting slice has block form
\[
 P=\begin{pmatrix}A&R_{12}&0\\ R_{31}&R_{32}&B_3\\0&B_2&0\end{pmatrix},\quad
 A=tH_{e_1}+R_{11}.
\]
Here the $R$ are fixed. The block $B_3$ pairs $y_3$ with $\tau_3^{-1}z_U$ via $\lambda(e_3y_3\tau_3^{-1}z_U)$, hence is invertible; $B_2$ similarly pairs $\tau_2^{-1}y_U$ with $z_2$ via $\lambda(e_2\tau_2^{-1}y_U z_2)$. For some $t$, $A$ is invertible as $H_{e_1}$ is. The whole $P$ is then invertible and the upper-left block of $P^{-1}$ is $A^{-1}$: solve successively with the last row, the first row, then the middle row. Arbitrary first-slot $v\in U$ gives only an upper-left block $H_a$, with arbitrary $a\in I_1$. From the polynomial identities in §1, use $P$ as invertible reference and take two such slices to obtain
\[
 H_aA^{-1}H_b=H_bA^{-1}H_a .
\]
Put $X_a=H_{e_1}^{-1}H_a$ and $F=A^{-1}H_{e_1}$. Then $X_aFX_b=X_bFX_a$. Setting $b=e_1$ gives $X_aF=FX_a$. Since $F$ is invertible, $X_aX_b=X_bX_a$ for all $a,b$. But $X_a$ is right multiplication by $a$: $\lambda(ayz)=\lambda(yza)$, valid for coefficient of the identity in a group algebra. It is faithful, so **$I_1$ is commutative**. The cyclic versions force $I_2,I_3$ commutative too. If any occupied ideal is truly noncommutative we already have a contradiction. There is no commutativity requirement on $U$.

The three occupied ideals are now products of copies of $\mathbb C$ (commutative semisimple components, rational finite extensions in characteristic zero). Choose their primitive idempotent coordinates; the weights of $\lambda$ therein are nonzero by nondegeneracy. Restoring general $x=(x_2,x_3,v)$, the slice has block form
\[
 H(x)=\begin{pmatrix}
 \operatorname{diag}(L_1v)+R_{11}(x')&R_{12}(x')&0\\
 R_{31}(x')&R_{32}(x')&\operatorname{diag}(x_3)L_3\\
 0&L_2^{\mathsf T}\operatorname{diag}(x_2)&0
 \end{pmatrix},\quad x'=(x_2,x_3).
\]
The $L_i$ are invertible (inverse lifts with nonzero weights); $R_{ij}$ are linear in $x'$ only. Up to a fixed nonzero scalar independent of $x$,
\[
 \det H(x)=\left(\prod_j x_{2j}x_{3j}\right)\det(\operatorname{diag}(L_1v)+R_{11}(x')) .
\]
Choose $x_2^0,x_3^0$ all ones, and entries of $x_2^1,x_3^1$ pairwise distinct. Set $L_1v^0=t{\boldsymbol 1}$, $L_1v^1=t(\lambda_1,\ldots,\lambda_k)$ with $\lambda_j$ all distinct and away from the earlier $2k$ entries. After dividing $\det(H_1-zH_0)$ by $t^k$, its polynomial coefficients converge to a nonzero constant multiple of a degree-$3k$ polynomial with those $3k$ distinct roots. Thus for sufficiently large real $t$, $H_0$ is invertible and $H_1H_0^{-1}$ has simple spectrum (discriminant nonzero). All relative slices $H(x)H_0^{-1}$ commute by §1, hence are diagonal in a common eigenbasis. The map $x\mapsto H(x)$ is injective on the quotient: the last two distinguished blocks detect $x_2,x_3$, then the first detects $v$. Since quotient dimension is $r=3k$, the resulting $r$ first-slot forms are independent, as are the second and third lists. Thus $D$ is carried by invertible transformations in its three full $n$-dimensional slots to the embedded diagonal tensor $\Delta_r=\sum_{\ell=1}^r e_\ell^*\otimes e_\ell^*\otimes e_\ell^*$.

## 3. The displayed finite equations already detect every forbidden tangent coordinate

No equations for the entire secant ideal have to be discovered. At $D=\Delta_r$ call indices $\le r$ active. The orbit tangent is the span of elementary coordinates having two **equal active** indices: replacing one linear form in a diagonal term produces precisely such an elementary form.

First, if the $i$ index is inactive and $(j,k)$ is not an equal active pair, use the $h$-minor of the mode-1 unfolding with its $r$ diagonal rows plus $(j,k)$ and its $r$ active columns plus $i$. Its first derivative is the $(i,j,k)$ coordinate of the perturbation up to sign. The other modes follow by permutation. This detects all forbidden coordinates with at least one inactive index.

For three pairwise distinct active indices $a,b,c$, take the two slice indices $a,b$, and use as reference the contraction against the sum of the $r$ active basis vectors. Then $H_a=E_{aa}$, $H_b=E_{bb}$, $H_0=I_r$. For an arbitrary perturbation $W$ the $(b,c)$ entry of the derivative of $H_a\operatorname{adj}(H_0)H_b-H_b\operatorname{adj}(H_0)H_a$ is precisely $-W_{abc}$: all other terms have row $a$ or column $a$ or $b$. The mandatory derivatives from §1 thus annihilate every forbidden coordinate, including in the original full ambient dimensions by covariance of the set of all transforms. Equivalently, back at the original $D$,
\[
 T(x,y,z)=D(Px,y,z)+D(x,Ry,z)+D(x,y,Sz)
\]
for some linear maps $P,R,S$. This uses the elementary description of the diagonal orbit tangent, not a smoothness assumption about a subvariety cut out by our equations.

The right side vanishes on $U^3$; two $U$ arguments already kill $D$. The left side does not: $U\ne0$ has its own unit $e_U$; by nondegeneracy some $z\in U$ has $\lambda(z)\ne0$, and $T(e_U,e_U,z)=\lambda(z)$. Contradiction, proving the effective strict bound.

**Limits.** This does not determine the best cutoff, attainability of lower bounds for bigger groups, or global algebraic relations for every secant variety. It is a matched-precision theorem for integral group-table approximants, not a statement that the open-orbit obstruction persists for arbitrary error scales.


The separate [asymptotic open-orbit proof](Abelian-Strict-Quarter-Loss.md) and this effective route provide independent written cross-checks in the abelian setting. See [the scoped Lean checks](LEAN-SUBCERTIFICATE.md); they do not formalize the full algebraic-geometric step.

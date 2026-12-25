# A resolvent basis forced by CP rank in the full-support local-algebra case

Working note · written proof, not peer reviewed or Lean-verified.

This is an additional structural theorem, not a full unscaled impossibility. It assumes the full-support branch of the critical-height integral unfolding normal form. It does not assume a dyadic grid or particular decomposition-factor heights. The prior normal form is used as a proved lemma.

## Statement

Let the fixed nonzero rational diagonal tensor $`T=\sum_{j=1}^{D}d_j e_j^{\otimes3}`$, $`D=r+1`$, $`r\ge2`$, and sequence $`A=T+QB+E`$, with critical height $`O(t)`$, error $`O(t^{-1})`$, $`t=Q^{1/r}`$, satisfy the hypotheses of the critical-height normal form. Suppose in addition that complex CP rank or complex border CP rank of $`A`$ is at most $`r`$. Consider a subsequence in the full-support case of that normal form, so there are:

- fixed correction $`B_0`$, primitive normal $`v_0`$, fixed nonzero integers $`a_j`$;
- primitive normals $`v_Q`$, with $`B_Q(v_Q,y,-)=D_a y`$, $`D_a=\mathrm{diag}(a_j)`$, $`v_Q/Q\to h`$, $`h_j=-a_j/d_j\ne0`$;
- $`B_Q(x,y,-)=B_0(C_Q x,y,-)`$, with invertible $`C_Q\in\mathbb Q[N]`$, $`N`$ rational regular nilpotent of index $`D`$;
- the cyclic identification $`\Phi:\mathbb Q[X]/(X^D)\to\mathbb Q^D`$, $`\Phi(f)=f(N)v_0`$, so $`B_0(\Phi(f),\Phi(g),-)=D_a\Phi(fg)`$.

As before, pass to a subsequence with $`C_Q/t\to C_\infty`$ regular nilpotent and $`\det C_Q`$ fixed and nonzero (these determinants lie in a finite nonzero rational set, or use the bounded single rational eigenvalue). Fix any reference index $`\ell`$. Write $`B_{Q,j}`$ for the symmetric matrix slice at output $`j`$, and similarly $`B_{0,j}`$. Every such matrix is invertible. Define fixed rational matrices
```math
   U_j=B_{0,j}B_{0,\ell}^{-1}=B_{Q,j}B_{Q,\ell}^{-1},
   \qquad V_j=\frac{a_\ell}{a_j}U_j .
```

The matrices $`V_j`$ constitute a basis of a conjugate rational local algebra $`\mathcal L\cong\mathbb Q[X]/(X^D)`$; under evaluation at $`e_\ell`$, $`V_j e_\ell=e_j`$. Transporting its multiplication to the rational vector space with basis $`e_j`$, write $`*`$ for the product, with identity $`e_\ell`$, and set
```math
                          p_j=(h_\ell/h_j)e_j .
```
Then the CP-rank hypothesis forces a single rational regular nilpotent $`n`$ in that algebra and distinct rational numbers $`c_j`$, with $`c_\ell=0`$, such that
```math
                       p_j=(1+c_j n)^{-1}.
```
This is a necessary resolvent-basis structure in the full-support case. It does not establish an obstruction to every choice of these rational nodes, nor cover the proper-support case.

## 1. Slice algebra and some limits

Write the original local product on $`\Phi(\mathbb Q[X]/(X^D))`$ by juxtaposition, and let $`\phi_0`$ be the linear functional extracting the constant coefficient. Since $`C_\infty`$ lies in the real polynomial algebra in $`N`$ and is regular nilpotent, its kernel is the top-degree line. This is spanned by $`h`$, so $`hx=\phi_0(x)h`$. For output $`j`$, the form $`B_{0,j}(x,y)`$ is given by the functional $`L_j(xy)=(D_a(xy))_j`$, and $`L_j(h)=a_jh_j\ne0`$. Each form $`B_{0,j}`$ is nondegenerate: in truncated polynomial coordinates, for a nonzero element whose lowest-degree coefficient is in degree $`s`$, multiply by $`X^{D-1-s}`$ to see a nonzero pairing with this functional. Therefore $`B_{0,j}`$, and also $`B_{Q,j}=B_{0,j}C_Q`$, are invertible. This matrix identity follows from input symmetry and the invariance identity in the normal form.

All the ratios $`B_{Q,j}B_{Q,\ell}^{-1}=B_{0,j}B_{0,\ell}^{-1}`$ are fixed. Each $`L_j`$ has a unique representing element $`m_j`$ such that $`L_j(x)=L_\ell(m_jx)`$, by nondegeneracy of $`L_\ell(xy)`$. Thus $`B_{0,j}=B_{0,\ell}M_{m_j}`$, with $`M_{m_j}`$ multiplication by $`m_j`$. Consequently the ratios $`U_j`$ belong to a common conjugate of the original local algebra of multiplication operators. Further $`B_{0,j}v_0=a_j e_j`$, so
```math
                U_j e_\ell=(a_j/a_\ell)e_j .
```
The $`V_j=(a_\ell/a_j)U_j`$ are linearly independent and therefore form a basis of this $`D`$-dimensional rational algebra $`\mathcal L`$. Evaluation on $`e_\ell`$ identifies it with the rational vector space, giving the stated multiplication $`x*y`$. Here $`V_j`$ is precisely multiplication by $`e_j`$ in the transported algebra. This is a second algebra structure on the coordinate vector space, not the earlier product used in $`hx=\phi_0(x)h`$.

For later use, since $`B_Q(v_Q,-,-)=B_0(v_0,-,-)`$ and the first unfolding of $`B_0`$ is injective, $`C_Q v_Q=v_0`$. In the original local algebra $`C_Q^{-1}`$ is thus multiplication by $`v_Q`$, giving
```math
 C_Q^{-1}/Q\longrightarrow M_h=h\phi_0.
```
Moreover $`B_{0,\ell}h=a_\ell h_\ell\phi_0^{\mathsf T}`$. With $`B_{Q,\ell}^{-1}=C_Q^{-1}B_{0,\ell}^{-1}`$, this proves the matrix limit
```math
       B_{Q,\ell}^{-1}/Q\longrightarrow
                         \frac{hh^{\mathsf T}}{a_\ell h_\ell}.
       \tag{1}
```

The full symmetric slice limit $`B_{*,j}=\lim B_{Q,j}/t=B_{0,j}C_\infty`$ has rank $`r`$, common kernel $`\mathbb R h`$, and image $`h^\perp`$.

## 2. Compression identity for the full-rank corrections

Fix distinct $`a,b`$ with $`a,b\ne\ell`$. Let $`I=[D]\setminus\{a\}`$ and $`J=[D]\setminus\{b\}`$; let $`[u]_I,[u]_J`$ mean deleting those respective coordinates. In this section suppress $`Q`$ on the full correction slices. In row order $`(I,a)`$ and column order $`(J,b)`$, represent each $`B_j`$ by block matrix
```math
    \widetilde B_j=
     \begin{pmatrix}M_j&x_j\\ y_j^{\mathsf T}&s_j\end{pmatrix}.
```
Let $`\Delta_Q=\det\widetilde B_\ell`$. This is a fixed nonzero number on the chosen subsequence, since these are fixed row and column permutation signs and $`\det B_{Q,\ell}=\det B_{0,\ell}\det C_Q`$.

The limiting $`M_\ell/t=:M_\ell^*`$ (limit understood) is invertible: the corresponding full slice has kernel and left kernel $`\mathbb R h`$, and the deletion uses complementary input subspaces because $`h_a,h_b\ne0`$. Thus $`M_\ell`$ is invertible for large $`Q`$. Define the scalar Schur complement
```math
                   \sigma=s_\ell-y_\ell^{\mathsf T}M_\ell^{-1}x_\ell.
```
It is nonzero, with $`\Delta_Q=\sigma\det M_\ell`$. Formula (1) and the lower-right entry of the full inverse give
```math
   \frac{\det M_\ell}{Q\,\Delta_Q}
     =\frac{\sigma^{-1}}Q
     =\frac{(B_{Q,\ell}^{-1})_{b,a}}Q
      \longrightarrow \frac{h_a h_b}{a_\ell h_\ell}.       \tag{2}
```

Now the full correction slices commute relative to the full reference $`B_\ell`$:
```math
            B_a B_\ell^{-1}B_b=B_b B_\ell^{-1}B_a .
```
This holds because their multiplication ratios are in a commutative algebra. The upper-left block of the full product on the left is, by the block inverse formula,
```math
 M_a M_\ell^{-1}M_b+
 \sigma^{-1}(x_a-M_aM_\ell^{-1}x_\ell)
        (y_b^{\mathsf T}-y_\ell^{\mathsf T}M_\ell^{-1}M_b).
```
The corresponding expression with $`a,b`$ exchanged is equal to it. The last-column block of $`\widetilde B_j\widetilde B_\ell^{-1}`$ gives
$`x_j-M_jM_\ell^{-1}x_\ell=\sigma[U_j e_a]_I`$. The last-row block of $`\widetilde B_\ell^{-1}\widetilde B_j`$ similarly gives
$`y_j^{\mathsf T}-y_\ell^{\mathsf T}M_\ell^{-1}M_j=\sigma [U_j e_b]_J^{\mathsf T}`$, using $`B_\ell^{-1}B_j=U_j^{\mathsf T}`$ by full-slice symmetry. Set the fixed matrix
```math
  W=[U_a e_a]_I[U_b e_b]_J^{\mathsf T}
      -[U_b e_a]_I[U_a e_b]_J^{\mathsf T}.
```
It follows that the compressed Strassen polynomial for these slices is exactly
```math
             M_a\mathrm{adj}(M_\ell)M_b
                   -M_b\mathrm{adj}(M_\ell)M_a
                    =-\Delta_Q W.                         \tag{3}
```
In particular it is constant here despite the unbounded slice entries. This is an equality for the corrections $`B_Q`$, not the approximation $`A_Q`$.

## 3. Rank-$`r`$ perturbation of the compressed slices

Consider now the corresponding restricted slices of $`A/Q=B+(T+E)/Q`$. The CP- or border-CP-rank bound $`r`$ forces their Strassen polynomial to vanish. This follows directly from a rank-$`r`$ decomposition of restricted slices $`M_j=U D_j V^{\mathsf T}`$: with the diagonal matrices $`D_j`$, the adjugate commutator vanishes on invertible generic factors, hence polynomially on every decomposition, and by continuity on the complex border-rank closure as well.

The target contribution vanishes in restricted slice $`a`$ (row $`a`$ removed) and in restricted slice $`b`$ (column $`b`$ removed). Restricted slice $`\ell`$ has the rank-one target matrix $`d_\ell e_{\ell,I}e_{\ell,J}^{\mathsf T}`$, where $`e_{\ell,I}=[e_\ell]_I`$, $`e_{\ell,J}=[e_\ell]_J`$. The $`E/Q`$ contribution to the Strassen polynomial is $`O(t^r\|E\|/Q)=O(1/t)`$: the polynomial has total degree $`r+1`$, all base matrices have entries $`O(t)`$, and all perturbations from $`E/Q`$ have entries $`O(1/(Qt))`$. This also follows by termwise expansion, including mixed perturbations, whose orders can only be smaller. The adjugate of $`M_\ell`$ updated by the one remaining rank-one target term is affine in its scalar coefficient, by cofactor determinant multilinearity. Therefore, subtracting the base polynomial, only the derivative of the adjugate in that rank-one direction contributes beyond the $`O(1/t)`$ remainder.

For invertible $`M_\ell`$, the derivative in direction $`pq^{\mathsf T}`$ is
```math
 \det M_\ell\left(
    \mathrm{tr}(M_\ell^{-1}pq^{\mathsf T})M_\ell^{-1}
      -M_\ell^{-1}pq^{\mathsf T}M_\ell^{-1}\right).
```
This follows by differentiating $`\mathrm{adj} M=\det(M)M^{-1}`$. In the Strassen polynomial, the trace term equals $`\mathrm{tr}(M_\ell^{-1}pq^{\mathsf T})`$ times the unperturbed polynomial (3). For $`p=e_{\ell,I}, q=e_{\ell,J}`$, its contribution after multiplication by $`d_\ell/Q`$ tends to zero since (3) is bounded and $`\|M_\ell^{-1}\|=O(1/t)`$. The remaining term is
```math
 -\frac{d_\ell\det M_\ell}{Q}
 \left[
 M_aM_\ell^{-1}p q^{\mathsf T}M_\ell^{-1}M_b
       -M_bM_\ell^{-1}p q^{\mathsf T}M_\ell^{-1}M_a
 \right].
```

To evaluate the limiting restricted ratios, define the lifts of $`p,q`$ into $`h^\perp`$:
```math
       \widehat p=e_\ell-(h_\ell/h_a)e_a,\qquad
       \widehat q=e_\ell-(h_\ell/h_b)e_b .
```
The limiting full matrices satisfy $`B_{*,j}=U_j B_{*,\ell}`$, with image $`h^\perp`$. Deletion of coordinate $`a`$ identifies this image with the restricted row coordinates. Hence the limiting vector $`M_jM_\ell^{-1}p`$ equals $`[U_j\widehat p]_I`$. Likewise by full matrix symmetry, the transpose of the limiting row $`q^{\mathsf T}M_\ell^{-1}M_j`$ equals $`[U_j\widehat q]_J`$. Write
```math
    W'=[U_a\widehat p]_I[U_b\widehat q]_J^{\mathsf T}
               -[U_b\widehat p]_I[U_a\widehat q]_J^{\mathsf T}.
```
Combining the vanishing Strassen identity, (2), and (3), dividing by the fixed nonzero $`\Delta_Q`$ and taking limits yields
```math
                  W+\frac{d_\ell h_a h_b}{a_\ell h_\ell}W'=0.
```
Since $`a_\ell=-d_\ell h_\ell`$, equivalently
```math
                         W=\frac{h_a h_b}{h_\ell^2} W'.      \tag{4}
```

## 4. Forced sparse products in the dual algebra

Use $`U_j e_\ell=(a_j/a_\ell)e_j`$. Deletion of coordinate $`a`$ makes $`[U_a e_\ell]_I=0`$, and deletion of $`b`$ makes $`[U_b e_\ell]_J=0`$. Let
```math
       Y=[U_b e_a]_I,\qquad Z=[U_a e_b]_J.
```
Expand the right side of (4) using the definitions of $`\widehat p,\widehat q`$. Its term involving both subtracted coordinate lifts is exactly $`W`$, which cancels. The remaining terms give
```math
 \frac{h_b a_a}{h_\ell a_\ell}Y[e_a]_J^{\mathsf T}
 +\frac{h_a a_b}{h_\ell a_\ell}[e_b]_I Z^{\mathsf T}
 -\frac{h_a h_b a_a a_b}{h_\ell^2 a_\ell^2}
       [e_b]_I[e_a]_J^{\mathsf T}=0.                       \tag{5}
```
All prefactors are nonzero. In every row other than $`b`$, equation (5) forces the corresponding coordinate of $`Y`$ to vanish (look at column $`a`$); in every column other than $`a`$, it forces the corresponding coordinate of $`Z`$ to vanish (look at row $`b`$). Thus $`U_b e_a`$ and $`U_a e_b`$ are each supported on $`\{a,b\}`$.

In the dual algebra, write $`e_a*e_b=m e_a+n' e_b`$ with rational coefficients. By its commutativity and definition via $`V_j`$, the surviving coordinates in (5) are $`Y=(a_b/a_\ell)n'[e_b]_I`$ and $`Z=(a_a/a_\ell)m[e_a]_J`$. Substitute them into (5) and divide by the common nonzero factors. This gives
```math
                       (h_\ell/h_b)m+(h_\ell/h_a)n'=1.
```
With $`p_j=(h_\ell/h_j)e_j`$, it says exactly
```math
                   p_a*p_b=\alpha p_a+\beta p_b,\qquad
                   \alpha+\beta=1,                         \tag{6}
```
for all distinct $`a,b\ne\ell`$.

Each dual algebra element $`e_j`$ is a unit since $`V_j`$ is invertible, so the $`p_j`$ are units too. The local algebra has a single character (constant coefficient in its truncated polynomial description). Its value on $`U_j`$ is $`a_j h_j/(a_\ell h_\ell)`$: indeed $`U_j^{\mathsf T} h=(B_{0,\ell}^{-1}B_{0,j})h=(a_j h_j/(a_\ell h_\ell))h`$, so this is an eigenvalue and hence the single character. Consequently the character of $`p_j`$ is 1 for every $`j`$, and $`p_\ell=e_\ell`$ is the identity.

Multiply (6) by both inverses to obtain
```math
                   \alpha(p_b^{-1}-1)+\beta(p_a^{-1}-1)=0 .
```
For distinct nonidentity basis elements these two differences are both nonzero. Therefore every two such differences are proportional. They are nilpotent (character zero), rational elements in the fixed rational local algebra. Fix any nonidentity index $`b`$ and put $`n=p_b^{-1}-1`$. For every $`j`$ there is a rational $`c_j`$ such that $`p_j^{-1}=1+c_jn`$; for $`j=\ell`$ take $`c_\ell=0`$. These parameters are distinct because the $`p_j`$ are a basis, hence pairwise different. Since $`n`$ is nilpotent, the inverse of $`1+c_jn`$ is a finite geometric polynomial in $`n`$, so every $`p_j`$ belongs to $`\mathbb Q[n]`$. They span the entire dimension-$`D`$ algebra, forcing the minimal polynomial of $`n`$ to have degree $`D`$. A nilpotent element with that minimal polynomial is regular nilpotent. This proves the statement.

## Scope and remaining work

This result forces all critical full-support CP candidates into a single regular-nilpotent resolvent-basis architecture. It makes no rationality assumption on the original CP factors, and uses polynomial identities, so applies also to complex border rank. This is stronger than just proving that the corrections come from a local algebra.

It does not show that the resulting rational nodes $`c_j`$ are dyadic or that their odd-prime denominators must be bounded in a manner conflicting with unscaled weights. The critical-grid pencil restrictions in the companion note may give further arithmetic constraints. In particular neither this theorem nor the companion pencil theorem eliminates all possible dense full-support candidates, and the proper-support local algebra case remains unresolved.

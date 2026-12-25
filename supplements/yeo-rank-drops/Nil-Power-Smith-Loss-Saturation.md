# Exact nil-power Smith loss and strengthened norm-aware saturation

JA20261201 and GPT · 25 December 2026 · Independent research, not peer reviewed. No priority claim.

New ordinary theorem, strengthening the [earlier nil row-energy sufficient class](Norm-Aware-Truncated-Torsion.md) by an explicit 2-adic saturation defect. It does not claim unrestricted q32 or q33. All lattice indices below use the same integral quotient by the generalized negative primary as the torsion proof, not the generally different orthogonal quotient by the true kernel alone.

## 1. Setup and exact nil defect

Let A∈M_n(Z), d=2^b, C=dI+A, E=||A||_F², a=algebraic multiplicity of −d, and h=count of Smith factors of C divisible by 2^(b+q), including zeros. Remove the saturated generalized negative-primary lattice V_−∩Z^n, where V_−=ker(A+dI)^n. The resulting integral quotient C' is nonsingular. In an integral basis for that quotient, let Λ_0 be its saturated generalized zero-primary lattice, with induced nilpotent map N; put J_j=rank N^j. The remaining nonzero spectrum quotient is C''=dI+A'', nonsingular with A'' also nonsingular.

Let L0=the original real generalized zero-primary ker A^n; its rank J=rank(A|L0)=J_1 equals the projected nil rank because removing the disjoint generalized −d primary does not change the nil primary up to an algebraic isomorphism. Its original row energy is E0=||P_{L0}A||_F², and R'=E−d²a. With x=sum squared moduli of all residual even-constant characteristic roots, Schur in the orthogonal split L0⊕L0⊥ gives

```math
x+E_0\le R'.
```


For every integer j≥1 let Λ_j=Λ_0∩im_Q N^j be the saturated image lattice, M_j=N^j Λ_0⊂Λ_j, and T_j=Λ_j/M_j finite, of index i_j. If rank J_j=0 both lattices are zero and T_j is trivial. The action of N preserves Λ_j and M_j and hence acts nilpotently on T_j; if nilpotency index of N is m, its induced index is at most m−j when j<m.

Define the exact 2-adic Smith loss

```math
\ell_j=\log_2|T_j/(dI+N)T_j|.
```

The odd-primary components contribute no factor to this quotient: multiplication by d is invertible on them, and the inverse of I+d^(-1)N is a finite nilpotent geometric sum. Thus ell_j is a nonnegative integer.

The nil 2-primary group is G0=coker(dI+N) on Λ_0 (already a 2-group since determinant d^{rank Λ_0}). Inclusion of Λ_j induces an injection

```math
\Lambda_j/(dI+N)\Lambda_j\ \hookrightarrow\ G_0.
```

Indeed the quotient Λ_0/Λ_j is torsion-free by saturation, and dI+N acts rationally invertibly there. If a vector in Λ_j equals (dI+N)y for y∈Λ_0, then the quotient class of y is zero. The source has order d^{J_j}, since the restriction remains nilpotent.

On G0 multiplication by d is equal to −N, so d^j G0 is exactly the image of M_j in this injected group. Its quotient there is

```math
\Lambda_j/[M_j+(dI+N)\Lambda_j]\cong T_j/(dI+N)T_j.
```

Therefore the exact identity is

```math
\boxed{\log_2|d^jG_0|=bJ_j-\ell_j.}\tag{1}
```

In particular at j=1, if t_i are the nonzero Smith factors of N as a map on Λ_0, then

```math
\ell_1=\sum_{i:t_i\ne0}\min(b,\nu_2(t_i)).\tag{2}
```

Proof of (2): G0/d G0≅coker(N mod d), of order d^{dim Λ_0−J_1}∏_{i=1}^{J_1} gcd(d,t_i). Divide |G0|=d^{dim Λ_0} by this to get |d G0|, and compare (1). This requires no semisimplicity or reducing metric.

Optional lower at higher powers: for j<m, write p_j=dim_F2(T_j/2T_j). On this vector space induced N has nilpotency index≤m−j. Since (dI+N)≡N mod2, ell_j≥dim coker(N mod2 on T_j)≥ceil(p_j/(m−j)), by counting nilpotent Jordan blocks or the rank decomposition of the kernel flag. Here p_j is exactly the count of nonzero Smith factors of N^j that are even; choosing primitive codomain Λ_j does not change its nonzero Smith factors, since its basis extends in Λ_0. The exact identity (1) is stronger than this optional bound.

## 2. Exact higher-power group inequalities with the loss

Fix j≥1 with q'=q−(j−1)b≥b. If h≤a then E≥d²a≥d²h by Schur. Otherwise H'=h−a>0. The quotient C' has at least H' high Smith factors: choose a primitive integral basis adapted to V_− and project the mod-2^(b+q) kernel onto the quotient kernel. Multiplication of these kernels by 2^(b+q−1) produces F2 subspaces with dimensions h and h(C'). The kernel lost under coordinate projection is at most a-dimensional. Thus h(C')≥h−a.

The saturated zero-primary quotient gives exact sequence of finite 2-primary groups

```math
0\to G_0\to G'\to G''\to0,
```

where G'=Tor_2 coker C', G''=Tor_2 coker C''. For injectivity use that C'' rationally invertible and the lattice quotient torsion-free; surjectivity is projection and exactness follows by lifting representatives.

Choose a subgroup G⊂G' with H' cyclic direct summands each of order 2^(b+q) (cap each chosen high cyclic factor at that exponent), and K=G∩G0. Let Q=G/K⊂G'', and D_j=d^jG/d^jK. The natural homomorphism Q→D_j sending [g] to [d^jg] is well-defined and surjective; D_j has exponent≤2^q', because it is a quotient of d^jG. Put L=log₂|d^jG|=q'H'. Exact size identity and (1) give

```math
L=\log_2|d^jK|+\log_2|D_j|
\le bJ_j-\ell_j+\nu_2|\det C''|. \tag{3}
```

Here |d^jK|≤|d^jG0| by subgroup inclusion and |D_j|≤|G''| by the quotient-of-subgroup property.

For every cyclic exponent 0<w≤q', the assumption q'≥b gives w≤(q'/b)min(w,b). Summing over D_j,

```math
\begin{aligned}
\log_2|D_j|
&\le(q'/b)\log_2|D_j/dD_j|\\
&\le(q'/b)\log_2|Q/dQ|\\
&=(q'/b)\log_2|Q[d]|\\
&\le(q'/b)\log_2|G''[d]|\\
&=(q'/b)\log_2|G''/dG''| \le(q'/b)\alpha_2,
\end{aligned}
```

where alpha_2=nu_2|det A''|. The middle inequalities follow respectively from quotient surjection and subgroup inclusion of d-torsion; the last follows from C''≡A'' mod d and its Smith factors. Hence the second exact group inequality is

```math
L\le bJ_j-\ell_j+(q'/b)\alpha_2. \tag{4}
```

Both (3) and (4) use the same loss, not a second subtraction from already truncated exponents. No assertion that d^jG∩G0=d^jK is used.

Let f be the product of even-constant monic irreducible factors of char(A''), with multiplicity. Odd factors contribute no valuations to f(0),f(−d), so alpha_2=nu_2|f(0)| and nu_2|det C''|=nu_2|f(−d)|. For any existing valid spectral estimate with alpha≥0,

```math
\ln|f(-d)|+\alpha\ln|f(0)|^2\le\beta x,\qquad c=\beta/\ln2,
```

one obtains ν₂|det C''|≤c x−2α alpha_2. From (4), alpha_2≥(b/q')(L−bJ_j+ell_j). Substitution in (3) yields

```math
\boxed{(1+2b\alpha/q')L\le c x+(1+2b\alpha/q')(bJ_j-\ell_j).}\tag{5}
```

This is the refined higher-power norm-aware group theorem. It reduces exactly to the old theorem upon dropping ell_j, and is valid for weak E≤d²h as well as strict.

## 3. New sufficient saturation class

Assume c≤b+2b²α/q', a condition on the auxiliary scalar coefficients and cutoff. Divide (5) by b(1+2bα/q') to obtain

```math
(q'/b)(h-a)\le x+J_j-\ell_j/b.
```

Since x≤R'−E0, a sufficient condition for ideal energy E≥d²h is

```math
\boxed{J_j-E_0\le\left(\frac{q'}{bd^2}-1\right)R'+\ell_j/b.}\tag{6}
```

Indeed (6) bounds the RHS by (q'/(bd²))R', then cancel q'/b>0. For any larger actual q keep the same capped subgroup at the verified cutoff, so the conclusion is monotone in q.

At d4 the [prior audited](Norm-Aware-Truncated-Torsion.md) alpha=33/25 and c<34/16 satisfy the coefficient condition for q'=32 and 33, and all smaller q'≥2. Set j=1:
- q32 saturation whenever $`J-E_0\le\ell_1/2`$.
- q33 saturation whenever $`J-E_0\le R'/32+\ell_1/2`$.
These genuinely enlarge the previous sufficient conditions by the positive finite 2-adic Smith charge in (2). General j may use (6) independently; do not add the losses across powers as if the underlying finite groups were independent. Equality attained within both classes by ordinary diagonal correction A=−4 diag(I_k,0), with J=0 and ell_1=0. No unrestricted or equality-classification claim.

For general d with earlier elementary norm-aware coefficients alpha=ln d and c=(1/2)log₂(d²+d+1), condition c≤b+2bα/d² gives at ideal q=b d², j=1, the new class J−E0≤ell_1/b. It applies in particular for d=4,8,16,32,64 as previously certified; d2 was already unrestricted.

## 4. The same projected lattice index controls nil volume

This is useful because the groups use the generalized negative quotient, not the quotient by K=ker C alone. Let P project orthogonally onto V_−⊥. The Euclidean realization of the integral quotient lattice is Λ=P Z^n (discrete since V_− rational), with quotient operator Abar=P A|_{V_−⊥}. Its real generalized zero-primary Z is invariant; the saturated lattice there is Λ_0=P Λ_{V_−⊕Z}. The equality follows by checking a projected representative: its inverse lift lies in V_−⊕Z. For rational subspace W write D_W=covol(W∩Z^n).

Set S=V_−⊕Z, S_j=V_−⊕ker N^j, Q_j=V_−⊕im N^j in the original ambient orthogonal complement to V_−. The orthogonal quotient lattice covolume identity gives

```math
D(\Lambda_0)=D_S/D_{V_-},\quad
D(\Lambda_0\cap\ker N^j)=D_{S_j}/D_{V_-},\quad
D(\Lambda_j)=D_{Q_j}/D_{V_-}.
```

Projecting Λ_0 onto the orthogonal complement of ker N^j within Z gives domain lattice covol D_S/D_{S_j}. The image has covol i_j D_{Q_j}/D_{V_-} with precisely the index i_j of §1. Therefore

```math
\mathrm{vol}_{J_j}(N^j)=i_j \frac{D_{S_j}D_{Q_j}}{D_{V_-}D_S}. \tag{7}
```

This equality is for the same nil lattice and exact saturation index as (1), not another potentially incompatible nil chart.

For j=1 and J>0, AMGM yields

```math
\|N\|^2_F \ge J\left(i_1\frac{D_{S_1}D_{Q_1}}{D_{V_-}D_S}\right)^{2/J}.
```

The comparison of original row energy $`E_0`$ with this projected Euclidean nil energy requires care: quotienting by the whole generalized negative primary, when defective, is not a scalar row-energy-preserving graph. However **no metric comparison is needed**. Independently take the orthogonal split $`V_-\oplus V_-^\perp`$ of A. The restriction on $`V_-`$ has Frobenius energy at least $`d^2a`$ by Schur; therefore $`\|\bar A\|_F^2\le R'`$. Now use the orthogonal zero-primary split $`Z\oplus Z^\perp`$ for $`\bar A`$ on the quotient space. Its actual nil row energy $`\bar E_0=\|P_Z\bar A\|_F^2`$ and the residual spectrum energy satisfy

```math
x+\bar E_0\le\|\bar A\|_F^2\le R'.
```

Moreover $`\bar E_0\ge\|N\|_F^2`$. As the only energy premise of (6) was $`x+E_0\le R'`$, the sufficient criterion (6) remains true replacing $`E_0`$ by $`\bar E_0`$, by $`\|N\|_F^2`$, or by the maximum of the two independently valid row-energy bounds $`E_0`$ and $`\bar E_0`$. Thus the nonlinear lower from (7) may be substituted into (6) for j=1 even when −d is defective, without assuming orthogonal primary metrics or comparing the two row energies. One explicit all-dimensional sufficient q32 condition at d4 (J>0) is

```math
J\left[1-\left(i_1\frac{D_{S_1}D_{Q_1}}{D_{V_-}D_S}\right)^{2/J}\right]\le\ell_1/2.
```

For q33 replace the right side by $`R'/32+\ell_1/2`$. Both the Euclidean volume and the finite group loss employ the same lattice saturation index $`i_1`$, but $`\ell_1`$ depends on its Smith factors, not just its product. For J=0 both zero-primary energy conditions hold trivially.

For common nil Jordan length m, im N^j=ker N^{m−j} for 1≤j≤m, so Q_j=S_{m−j}. The endpoint curvature and invariant flag become directly expressible in terms of these projected primitive indices.

## 5. Actual strictly enlarged example

Let u=(1,1), v=(8,1), w=(1,−1), z=(1,−8), all column vectors in two coordinate pairs. Define the integral 4×4 block matrix

```math
A=\begin{pmatrix}
ww^{\mathsf T}& B\\
0&zz^{\mathsf T}
\end{pmatrix},
\qquad B=\begin{pmatrix}0&4\\1&-4\end{pmatrix}.
```

Equivalently the rows are (1,−1,0,4), (−1,1,1,−4), (0,0,1,−8), (0,0,−8,64). Since Bv=4u, A u=0 on the first pair and A v=4u across the pairs. Its generalized zero-primary L0 is span((u,0),(0,v)), as the other eigenvalues are 2 and 65. The displayed two vectors form a primitive lattice basis, because each of u,v is primitive in its disjoint coordinate pair. Nil map on this basis sends v→4u and u→0, so J=1 and ell_1=min(2,ν₂4)=2 exactly. Equivalently coker(4I+N) on this lattice has Smith factors 4,4, hence |4G0|=1=4^(J)/2^2.

The original nil row energy is

```math
E_0=\|P_{L0}A\|^2=\|P_u B\|^2=1/2,
```

because P_u wwᵀ=0, P_v zzᵀ=0 and uᵀ B=(1,0). Thus J−E0=1/2>0, failing the old q32 sufficient condition E0≥J, yet J−E0≤ell_1/2=1. The new q32 class genuinely admits this actual integer matrix. Add an independent scalar −4 coordinate if a nonzero true C nullity is desired; the nil lattice, defect, and row energy are unchanged. The example is only a strict inclusion witness for the sufficient class, not a counterexample or a claimed global threshold improvement.

A standalone exact integer witness checker accompanies this note. Hosted execution returned {"status":"PASS","J":"1","E0":"1/2","nilSmith":"4","C0Smith":["4","4"],"ell1":"2","oldClass":false,"newClass":true}. It checks the primitive nil basis, its action, nonzero quotient eigenvalues, rational row energy, Smith factors and both sufficient-class inequalities. This is a strict-inclusion witness, not a certificate for the general threshold.

## 6. Optional residual Smith and odd-norm refinements

These arithmetic losses are distinct from the nil charge. Write $`\alpha_2=\nu_2|\det A''|=\nu_2|f(0)|`$. Set

```math
\delta_{\rm res}=\alpha_2-\log_2|G''/dG''|\ge0,\quad
\omega_0=\log_2|f(0)|-\alpha_2\ge0,\quad
\omega_-=\log_2|f(-d)|-\nu_2|f(-d)|\ge0.
```

The first quantity is exactly the sum of $`(\nu_2(t)-b)_+`$` over the Smith factors `$`t`$` of `$`A''`$`, because `$`C''\equiv A''\pmod d`$`. In (4) retain `$`\alpha_2-\delta_{\rm res}`$` rather than `$`\alpha_2`$. From the absolute spectral inequality, retain both nonnegative odd-norm terms in (3); its right side is bounded by

```math
bJ_j-\ell_j+c x-2\alpha\alpha_2-\omega_--2\alpha\omega_0.
```

Equation (4) with the sharper projected residual group size gives $`\alpha_2\ge(b/q')(L-bJ_j+\ell_j)+\delta_{\rm res}`$. Substitute, producing

```math
(1+2b\alpha/q')L
\le c x+(1+2b\alpha/q')(bJ_j-\ell_j)
-\left[2\alpha\delta_{\rm res}+\omega_-+2\alpha\omega_0\right].
```

Thus the right side of (6) may be enlarged by

```math
\frac{2\alpha\delta_{\rm res}+\omega_-+2\alpha\omega_0}{b(1+2b\alpha/q')}.
```

These terms account for exact residual truncated Smith length and odd-prime contributions to absolute norms that were previously dropped. No unconditional positive minimum is asserted. All terms derive from the same exact group inequalities; do not sum independent applications over different powers. This optional refinement does not alter the stated strict-inclusion example or introduce a general q32/q33 claim.

The positive-loss hypothesis is not automatic. In the 4-dimensional construction of §5 instead use v=(2,1), z=(1,−2), B with rows (0,1),(1,−1). Then Bv=u, uᵀB=(1,0), the primitive nil map has positive Smith factor 1, and J=1, E0=1/2, ell_1=0. Total Frobenius energy is 4+3+25=32. Thus nil row-energy deficit can occur with zero Smith loss; no universal bound J−E0≤ell_1/2 follows. This is not a counterexample to the ideal threshold, and cautions against assuming a positive loss in an unconstrained real relaxation.

The same standalone witness checker independently verified this limitation: {"status":"PASS","limitation":true,"J":"1","E0":"1/2","E":"32","nilSmith":"1","ell1":"0","chargedClass":false}.

The explicit positive-loss and zero-loss witnesses can be checked using the [exact integer/rational diagnostic](evidence/nil-power-smith-loss-witness.js) and [native receipt](evidence/nil-power-smith-loss-witness.log).

The finite-group and lattice geometry arguments above are written mathematics independently reviewed, not end-to-end Lean. The conditional algebraic combination and saturation implications are formalized in [NilSmithLossAlgebra.lean](../../lean/NilSmithLossAlgebra.lean); see the [verification receipt](evidence/kernel-layer-smith-loss-lean-replay.log).

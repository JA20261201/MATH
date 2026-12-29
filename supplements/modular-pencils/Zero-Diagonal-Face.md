# The zero-diagonal-output face: exact modular 3/4/5 ranks

**Private research note for review.** Companion to [the primitive singular-pivot note](Primitive-Single-Corner.md). Fixed [Cycle21A definitions and baseline](https://github.com/JA20261201/MATH/blob/5bd3abfbe41c1dee00b750007c582977af049028/supplements/oa-cut-rigidity/Cycle21-Weighted-CRT.md). This is a written theorem; no end-to-end Lean or human peer review claimed.

## Statement

Fix a prime power q=p^ν≥2. In the notation D_i,E_i,O_i,φ,ψ of the companion note, take d_0=d_1=d_2=0 **modulo q**. After an ordinary-slot and letter permutation, suppose b_1,b_2,c_1,c_2 are p-units; b_0,c_0 can be arbitrary. Write B=Πb_i, C=Πc_i, Δ=B−C. All zero and nonzero tests below are *modulo q*, not just mod p. Among all integral four-tensors lifting the residues, the minima of complex ordinary and complex border rank coincide and equal:

| residues at q | minimum |
|---|---|
| b_0=c_0=0 | 3 |
| b_0, c_0, Δ all nonzero | 5 |
| all other cases | 4 |

The φ slice can be chosen identically zero for the upper bound, whether or not the input integer representatives d_i are zero. Conversely projecting away all outputs except ψ cannot increase either rank, even when an arbitrary full lift has dense other output slices. Thus it suffices to give the all-lifts three-tensor lower bound and an integral three-tensor upper. This is a different statement from applying the sharp 6/7 theorem at unit d_i.

**Example.** Let q=8, b=(2,1,1), c=(6,1,1). Both chirality products are nonunits, both are nonzero mod 8, and B−C=−4 is nonzero mod 8. The minimum is 5. The usual scalar Koszul determinant, ±BCΔ=±48, is zero mod 8; testing its residue alone does not prove this. At q=4 the same weights give minimum 4. For b=(0,1,1),c=(0,1,1) the minimum is 3 at every q; this is an arbitrary-lift statement, not a rank-three assertion for the literal sparse tensor.

## Lower bound: a matrix-rank lift lemma, not a determinant test

For X=Σ H_ijk e_i⊗e_j⊗e_k, take its 9×9 Koszul map from A⊗B* to ∧²A⊗C: a⊗β maps to Σ H_ijk (e_i∧a)⊗e_k β(e_j). A simple tensor has Koszul rank at most 2, so for every complex tensor this rank is ≤2·BR (bounded matrix rank is closed). No converse about equations for a secant variety is required.

Represent the wedge e_i∧e_u by the missing letter t with sign ε(i,u,t); use row (t,k) and column (u,j), in lexical order 00,01,…,22. For H=Σ(b_i E_i+c_i O_i) the singleton entries in rows other than 00,11,22 are

| row | column | value |
|---|---|---|
| 01 | 10 | −b_2 |
| 02 | 20 | c_1 |
| 10 | 01 | c_2 |
| 12 | 21 | −b_0 |
| 20 | 02 | −b_1 |
| 21 | 12 | c_0 |

The 00,11,22 rows and columns give the remaining block
```
[  0   −c_2   b_1 ]
[ b_2    0   −c_0 ]
[−c_1   b_0    0  ] .
```
Its determinant is B−C. Its upper-left 2×2 minor has determinant b_2 c_2, a p-unit. Over L=Z_(p), use this invertible 2×2 pivot to clear the last row and column; the Schur entry is Δ/(b_2 c_2). After unit changes and permutations, the *entire* Koszul matrix is therefore equivalent by GL_9(L) row and column operations to
```
diag(1,1,1,1,1,1, b_0,c_0,Δ).
```
No ordering of the three last valuations is needed.

**Rank-lift lemma.** If a matrix over L is equivalent to a diagonal matrix diag(s_1,…,s_N), every lift congruent to it mod p^ν has characteristic-zero rank at least the number of s_i nonzero mod p^ν. Indeed apply the same two fixed invertible L operations to the lift, obtaining diag(s_i)+p^νY. For each i with a_i=v_p(s_i)<ν, divide column i by p^a_i. Its mod-p reduction is a nonzero multiple of the ith basis vector, since all errors are divisible by p^(ν−a_i). These columns remain independent even when their combined minor has valuation ≥ν. Indices where s_i is zero mod p^ν are not divided and contribute no asserted lower bound. Applied to the Koszul maps, whose coefficients depend integrally linearly on H, this gives rank≥6+#nonzeros among (b_0,c_0,Δ). Since the four outside weights are units the last number is 0, 2, or 3; the ceilings of half these bounds are 3,4,5 respectively. This holds in residue characteristic two and three: the complex Koszul rank uses no assumption about finite-field tensor rank.

## Constructions attaining all three bounds

**Balanced (b_0,c_0 nonzero, Δ=0).** Put r_i=b_i/c_i (i=1,2), v=(1,r_2^{-1},r_1), u_i=b_i/v_{i+1} in Z/qZ. Then u_iv_{i+1}=b_i and u_iv_{i−1}=c_i, including i=0 because c_0=b_0r_1r_2. Choose arbitrary integer representatives of u,v. Let P be the integral tensor having coefficient 1 on every all-distinct word and zero otherwise. It has complex CP rank at most 4 via
```
P = (1/4) Σ_{s,t=±1} st · (e_0+s e_1+t e_2)^(⊗3).
```
At degree 3 the sign average is 1 exactly when the counts of letters 1 and 2 are both odd, which selects exactly the six permutations of 012. Scale its first and second ordinary slots by diag(u_i) and diag(v_j). The resulting integral tensor is a correct q-lift. The 1/4 is used only for its complex rank, never for arithmetic mod q.

**Unbalanced with b_0,c_0 both nonzero.** The same four-term integral tensor fits everything except possibly O_0. Add the single integral rank-one correction (c_0−u_0v_2)O_0. This gives ≤5.

**At least one of b_0,c_0 zero.** Temporarily omit both corner words. The remaining two first-index slices, at i=1,2, are integral 3×3 matrices M,N. Pick the integral diagonal D=diag(1,2,3). Replace them by M_t=M+qtI, N_t=N+qtD. These are allowed dense perturbations, not changes to residues; first-index 0 remains zero at this stage. Both det M_t and disc_x det(N_t−xM_t) are nonzero for some t∈{1,…,16}:

* det M_t has degree 3 and leading coefficient q³.
* The polynomial in x has coefficients of degree at most 3 in t, with t³ coefficient polynomial q³ det(D−xI). The cubic discriminant is homogeneous of degree 4; its t^12 coefficient is q^12 disc[(1−x)(2−x)(3−x)]=4q^12. This is nonzero over Q, including when p=2 or 3.
* The product of the two nonzero tests is a degree-15 polynomial with leading coefficient 4q^15. Sixteen distinct integer values cannot all be roots.

For this t, over C first left-multiply the two slices by M_t^{-1}, then simultaneously conjugate to diagonalize M_t^{-1}N_t. It has three distinct eigenvalues; the pencil with slices I and that diagonal matrix decomposes into three simple terms (one for each diagonal position). The new *integer* tensor on first indices 1,2 thus has ordinary rank at most three, regardless of whether its decomposition is rational. If b_0 or c_0 is nonzero mod q, restore precisely that one rank-one corner coefficient. This gives ≤4 if exactly one survives and ≤3 if neither does. Together with the lower bound this proves the trichotomy.

The Koszul method, sign polarization and diagonalizable-pencil argument are classical elementary ingredients; the modular all-lifts classification on this particular face is the statement proved here. No global priority claim is implied. There is no simultaneous-modulus gluing assertion for this separate 3/4/5 face.


## Reproduction and limitations

Run `python3 -IB check_zero_diagonal.py` (Python standard library). It rebuilds the Koszul map from its wedge definition, checks the displayed sparse block and its determinant with signs, independently reduces the matrix over Z/qZ, checks the sign polarization on all 27 words, and verifies the literal congruences in the constructive upper branches. In 248 small fixtures it obtains 7/95/146 cases of minimum 3/4/5. Nineteen of the minimum-5 fixtures had zero scalar Koszul determinant modulo q despite nine active local pivots. For q=2,3,8 an exact fifteenth finite difference agrees with 15!·4q^15 in the perturbation test. These finite checks are separate from the general proof; the binomial tightness of sixteen trials is not claimed. No end-to-end Lean verification of this 3/4/5 theorem is claimed.

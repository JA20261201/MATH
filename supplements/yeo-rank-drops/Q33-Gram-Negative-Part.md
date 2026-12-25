# Gram negative-part control of nil energy and a q33 rank-ratio class

JA20261201 and GPT · 25 December 2026 · Independent research, not peer reviewed. No priority claim.

An independently checked ordinary-mathematics resource quantifies the total singular-value deficiency available to the generalized zero primary without assuming Gram invariance. It gives a new q33 sufficient class and is not unrestricted q33.

## 1. Scalar certificate

For a=13/10, b=18/25, c=31/20 define

```math
 g(x)=x-1-a\ln x-b\ln|x-1|\quad (x>0,x\ne1),\qquad g(1)=0.
```

Then g(x)>=c(1-x)_+ for all x>0. On (0,1), g(x)-c(1-x) is convex; its tangent at x=71/200 has minimum over the closed interval [0,1] greater than .015. For x>1 the convex g has derivative zero at 5/2 and its minimum there exceeds .016. These comparisons use rational outward atanh-series logarithm enclosures in the [standalone exact proof](evidence/q33-gram-negative-part-scalar.py), with [native receipt](evidence/q33-gram-negative-part-scalar.log). For x>=16, g(x)>=x-1-(a+b)ln x>=15-(a+b)ln16, since a+b<16.

## 2. Full integral Gram and any nil primary

Let d=4, A integral, C=4I+A, E=||A||², s=dim ker C, R=E−16s, r1=rank X in the orthogonal kernel split, u exact multiplicity of root16 in AᵀA, m=max(s−u,0). Strip all zero and exact root16 factors from the monic integral Gram characteristic polynomial (and exact unit factors for the nonzero logarithmic evaluations). The surviving positive roots have trace-minus-degree 15(s−u)+R−r1, at most 15m+R−r1. Integer resultants at 0 and 1 give Σg<=15(s−u)+R−r1. At least s roots of the full Gram are at least16 by minmax on K; so at least m of the stripped roots are at least16. The contribution of these high roots is at least m[15-(a+b)ln16], independently of the scalar deficiency term on roots less than one. Hence

```math
 c\sum_{\lambda\in\mathrm{Spec}^+(A^{\mathsf T}A)}(1-\lambda)_+
 \le R-r_1+(a+b)(\ln16)m.
```

Let N=A|L0 on the original generalized-zero primary L0=ker A^n, J=rank N and E_N=||N||². The subspace L0 intersect (ker A)-perp is of dimension J (ker A is contained in L0); its Gram energy is E_N. By Ky Fan minimum on the positive spectral subspace of AᵀA, J−E_N is no greater than the sum of deficiencies below1 over all its positive roots. Therefore

```math
 \boxed{J-E_N\le\frac{R-r_1+(101/50)(\ln16)m}{31/20}.}
```

This proof uses the original nil subspace, so requires neither that it be orthogonal to other primary components nor that it reduce the Gram. It is stronger than a pure bound on the total energy whenever the missing Gram multiplicity m is small.

## 3. q33 sufficient criterion

The [norm-aware nil-energy deficit theorem](Q33-Nil-Energy-Deficit.md) proves E>=16h at q33 whenever J−E_N≤(E−16a_*)/32, with a_* the algebraic multiplicity of −4. Consequently

```math
 R-r_1+(101/50)(\ln16)m\le (31/640)(E-16a_*)
```

is sufficient for all dimensions and all drop counts. In particular, if the corrected kernel reduces A (U=0), then a_*=s because C restricted to its orthogonal complement X+4I is injective; m=0 because the Gram splits with 16I_s. For R>0 the displayed criterion holds whenever r1/R≥609/640=.9515625. The R=0 case is the projection form. No claim for lower rank ratio without an additional proof; no unrestricted q33 theorem.

There is also a useful version for X in the orthogonal split, not the original A nil: if v0=||X|ker X^n||²/R and j0 its rank divided by R, the input complement of its null space lies in ker A-perp and its full Gram energy is at most R(v0+eta_E), where eta_E is the normalized active U energy. Thus c(j0−v0−eta_E)≤1−b1+(a+b)ln16*m/R. This is an independent affine necessary constraint for the coherent volume relaxation; it does not assert equality of the original and quotient-primary energies.

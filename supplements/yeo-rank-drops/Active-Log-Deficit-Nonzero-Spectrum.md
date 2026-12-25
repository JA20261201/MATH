# Active Gram logarithmic-deficit and nonzero spectral product cancellation

JA20261201 and GPT · 25 December 2026 · Independent research, not peer reviewed. No priority claim.

New exact necessary resource for all power levels, valid without eigenvector orthogonality or nilpotent semisimplicity. It is not an unrestricted q33 theorem by itself.

## Scalar lemma (exact)

For positive real x≠1,
 x−1−(143/100) ln x−(1/5) ln|x−1| ≥ (22/25)(−ln x)_+.
Let a_s=143/100, b_s=1/5, c_s=22/25, D_s=a_s−c_s=11/20. On x∈(0,1) the difference is x−1−D_s ln x−b_s ln(1−x), strictly convex. On x>1 it is x−1−a_s ln x−b_s ln(x−1), strictly convex. Tangents at x=.411 on (0,1), x=1.862 on [1,4], lower-bound the difference over each compact endpoint interval by positive exact lower numerators 5,346,365 and 2,717,481 respectively (scale 10^9). Derivative at4 interval [575833333,575833334] is positive, so convexity covers x≥4. The [standalone exact scalar checker](evidence/active-log-deficit-scalar.js) and [native receipt](evidence/active-log-deficit-scalar.log) yield these intervals; no floating optimization premise. At exact x=1 the trace excess and log-deficit both zero; we remove unit eigenvalues from the resultant.

## Active rational Gram and nonzero eigenproduct

Use A integral, C=dI+A,d=2^b, A=[−dI,U;0,X] in K=ker C orthogonal splitting. Normalize R=E−d²s=||U||²+||X||²>0, s=dim K, a algebraic multiplicity −d, g=(a−s)/R. X has gR copies of −d and the residual nonzero spectrum (other than original generalized zero). Write α₂=ν₂ f(0) for even-constant residual factors f; odd-constant factors have constant product gap≥1. Let V=g ln d+(α₂/R)ln2, nonnegative.

At power j≥1, E_j=(K⊕ker X^j)^⊥, rank r_j=dim E_j=rank X^j, b_j=r_j/R, θ_j=||A|E_j||²/R. Let D_j primitive lattice covolume of E_j and L_j=ln D_j/R. The Gram T_j=(A|E_j)^*A|E_j is positive definite (X|E_j injective), eigenvalues μ_i positive. Define ℓ_T=Σ ln μ_i/R and L_-=Σ(−ln μ_i)_+/R.

The quotient compression Y=P_Ej X|E_j has all the nonzero eigenvalues of X with their algebraic multiplicities. Indeed ker X^j is invariant and X on it nilpotent; the orthogonal splitting is block upper triangular, with Y the remaining quotient block. Let m be the algebraic nonzero eigenvalue count. The spectral radius of ∧^m Y includes the product of the m nonzero eigenvalues, whose absolute logarithm is at least R V by the integral constant factors and −d copies. Its norm is the product of top m singular values of Y. Projection contraction yields σ_i(Y)≤σ_i(X|E_j), and PSD T_j≥(X|E_j)^*X|E_j gives top μ_i≥corresponding squared singulars. Therefore Σ_i (ln μ_i)_+/R≥2 V (sum of positive logs is at least the top m log sum, even with negative terms). In particular L_-≥2V−ℓ_T. Empty rank convention m=0 is harmless.

For rational E_j choose an integer basis T of its primitive lattice, G=T^TT,H=T^T A^T A T. det(tG−H) integral leading D_j². Strip monic (t−1) factors; nonzero value at1 gives Σ_{μ_i≠1} ln|μ_i−1|≥−2 ln D_j. Also det H positive integer, so ℓ_T≥−2L_j. Sum scalar lemma, unit factors omitted:
 c_s L_-+a_s ℓ_T≤θ_j−b_j+2b_s L_j.
Hence with Q_j=b_j−θ_j+2c_s V,
 Q_j+D_s ℓ_T≤2b_s L_j.                              (A)
Using ℓ_T≥−2L_j:
 L_j≥Q_j/[2(D_s+b_s)]=Q_j/(3/2).                    (B)
No upper on effective Gram deficit, cross rank or nil energy needed.

## Direct lattice-determinant cancellation via actual transfer

For r_j>0, let μ^⊥_j=ln vol(X|E_j)/R, λ_j=ln vol(X^j)/R, Huni_j=(b_j/2)ln(A0/b_j), Htop_j the top-r_j singular log sum/R. Let raw U_j=stackUpper_j+j Huni_j be a valid raw unfiltered transfer bound, req_j the necessary transfer target, δraw_j=raw U_j−req_j. The actual transfer and primitive right kernel imply λ_j≥jHuni_j−δraw_j+L_j. Composition of X^j|E_j yields μ^⊥_j≥λ_j−(j−1)Htop_j (first restriction and j−1 injective factors rank r_j). These are the same audited all-power transfer relations in [all-power transfer](All-Power-Active-Gram-Nil-Cancellation.md).

PSD gives ℓ_T≥2 μ^⊥_j. Insert in (A):
 Q_j+2D_s[jHuni_j−(j−1)Htop_j−δraw_j]+2(D_s−b_s)L_j≤0.
Here D_s−b_s=.35>0. Substitute lower (B) to weaken; simplify by positive 2D_s:
 **Q_j≤(D_s+b_s)[δraw_j−jHuni_j+(j−1)Htop_j]=.75[...].**      (C)
All inequalities weak, so applies to E≤d²h,h>a equality branch. No repeated determinant subtraction; this takes two independent lower estimates of the SAME ℓ_T in (A), then convex elimination. If Q_j negative, (B) is still valid.

## Eliminate V in the normalized Smith regime

For q_j=q−(j−1)b≥b, H'=h−a>0, higher-power group theorem gives α₂≥(b/q_j)(q_j H'−bJ_j). J_j/R=z_j=j0−ell_j. Under E≤d²h, H'/R≥1/d²−g. Because ln d=b ln2,
 V≥ln2 [b/d²−(b²/q_j) z_j].                        (D)
g cancels exactly; no need nonnegative RHS (actual V≥0).

At d4 use V≥ln2(1/8−4z_j/q_j). For any valid top energy cap A_j=A0*u_j with 0<u_j≤1, θ_j≤A_j+η (drop −η0), and Htop_j≤Huni_j+(b_j/2)ln u_j. Therefore from (C)
 z_j≥[b_j−(A0 u_j+η)+2c_s ln2/8−(3/4){δraw_j−Huni_j+(j−1)(b_j/2)ln u_j}]/[(8c_s/q_j)ln2].      (E)
At j1 use u_1=1, z_1=j0, no η charge since A0+η=1. At j2 use existing rigorous ucap on top-r2 energy, add ell=b1−b2 to lower j0. Exact outward numerator/denominator interval gives a point lower; may clip to 0. Valid regardless of negative numerator.

Independent entropy option: use (B) directly in variational first unfiltered actual transfer
 2L1+μ j0−b1 ln[1+(exp μ−1)v0/A0]≤2δraw_1.
With k=8c_s ln2/q, Q_1≥b1−1+2c_s ln2/8−k j0,
 (μ−k/(D_s+b_s)) j0≤2δraw_1−(b1−1+2c_s ln2/8)/(D_s+b_s)+b1 ln[1+(exp μ−1)v0/A0].
For μ≥1/2 at q33 denominator positive; usual scalar tangent yields affine j0 upper. This is separate from (E). All q33 inequalities use raw U_j, not U_j already discounted by L_j.

Diagnostic exact raw bound (not threshold): at four outer points [b1,b2,eta,tau] = [1.04,.97,.04,.1],[1.03,.96,.04,.09],[1,.94,.05,.08],[1.06,.98,.083,.144], j0 direct lower from E at j1 approximately .8935,.8823,.7905,.7319, substantially above prior coherent candidates in .5–.65. The points were already excluded by older checker and are not new proof coverage. The new inequalities may significantly reduce interval work.

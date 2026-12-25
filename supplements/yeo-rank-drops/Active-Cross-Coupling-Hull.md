# Rational active-coupling hull and rank surplus (25 Dec 2026)

JA20261201 and GPT · 25 December 2026 · Independent research, not peer reviewed. No priority claim.

Ordinary-mathematics structural refinement for the q34 rank-bound class. Not a general q34 theorem.

Let A be integral, C=dI+A, d=4 for the numerical consequence. K=ker C, s=dim K, V=K⊥, and A=[−dI,U;0,X] in K⊕V. Let Z=ker X, E=Z⊥∩V. Write U0=U|Z, U_E=U|E, r1=rank X=dim E, and R=||X||²+||U||². All subspaces and operators in ambient Euclidean coordinates are rational: K is the kernel of an integral matrix, its orthogonal projector is rational, X is the induced compressed map, and Z,E are rational.

Define the rational cyclic hull H⊂K as the smallest U0 U0ᵀ-invariant subspace containing im U_E. In particular H=span{(U0 U0ᵀ)^i im U_E : 0≤i<s}; Cayley-Hamilton gives invariance. Let h0=dim H. Since U0U0ᵀ is self-adjoint, H⊥∩K is also invariant. If U_E=0 then h0=0. If im U_E itself is invariant, h0=rank U_E.

Use the map B:K⊕Z→K, B(k,z)=−d k+U0 z; it is onto. Put S=BBᵀ=d²I_K+U0U0ᵀ, positive definite. The map A on K⊕Z equals B (output inside K); on E its components are U_E and X|E. Since X|E is injective, ker A=ker B (embedded in K⊕Z). The active orthogonal complement to ker A in K⊕Z is im Bᵀ. Define L_-=Bᵀ(H⊥∩K) and L_+=Bᵀ H. These rational subspaces form an orthogonal decomposition of im Bᵀ because
```math
 \langle B^T v,B^T w\rangle=\langle v,S w\rangle=0
 \quad(v\in H^\perp,w\in H).
```
For v∈H⊥∩K, A Bᵀv=S v∈H⊥∩K. Since im U_E⊂H, U_EᵀS v=0. Hence
```math
 A^T A B^T v=B^T S v\in L_-,
```
so the integral self-adjoint Gram G=AᵀA preserves the rational subspace L_-. Its restriction there is conjugate by Bᵀ to S|H⊥, with rank s−h0 and trace
```math
 d²(s-h_0)+\|P_{H^\perp}U_0\|_F² .
```
The Gram preserves its kernel and consequently the rational orthogonal complement L_+⊕E of ker A⊕L_-. This remaining restriction is positive definite of dimension r1+h0. Because both the subspace and integral Gram matrix are rational, its characteristic polynomial is monic rational and is a monic factor over Q of the monic integer characteristic polynomial of G; by Gauss's lemma it is monic integer. Its positive roots thus have product a positive integer. The remaining trace is exactly
```math
 R+d² h_0-\|P_{H^\perp}U_0\|_F² .
```
Additionally at least h0 of its roots are ≥d², by minmax on L_+. For example, for a vector w=Bᵀv with v∈H, ||A w||²=||S v||²≥d²〈v,Sv〉=d²||w||². This requires neither A-invariance of H nor a rational square root D of S.

When h0=0, AMGM for the positive integer root product gives r1≤R−||U0||²=||X||². In particular **U_E=0**, even with nonzero U0 and unbounded J, always lies in r1≤R and hence in the proven q34 rank-bound class.

For h0>0, apply the previously independently certified three-log Gram auxiliary inequality to the positive roots of the residual monic integral factor (its proof needs positivity and integrality only; exact t−1 roots stripped). At d=4 its charge for each root≥16 is at least 13.186=6593/500, all other roots have nonnegative auxiliary contribution after nonnegative integral product/resultant charges. Therefore
```math
 (R-r_1)+(d²-1)h_0-\|P_{H^\perp}U_0\|_F²
 \ \ge\ 13.186\, h_0 .
```
Equivalently at d4,
```math
 \boxed{r_1-R+\|P_{H^\perp}U_0\|_F²\le(1.814) h_0.}\tag{H}
```
The strict constant from the previous exact scalar may be retained, but the weak rational constant is enough here. This specializes to r1≤||X||² for h0=0 and is independent of the total rank of U. The already proven r1≤1.01R theorem gives q34 saturation, for instance whenever h0≤(5/907)R (and in particular h0≤R/182). More generally the nonnegative removed energy is explicitly helpful: if 1.814 h0−||P_H⊥U0||²≤.01R, saturation follows.

This is not a general q34 theorem. A low-rank active U_E can generate a large hull under U0U0ᵀ, so **rank U_E alone is not a sufficient replacement for h0** without invariance or a separate bound on its cyclic hull. The high singular product associated to algebraic −d multiplicity a cannot automatically be divided by all of the removed roots (they may exceed d²); this result uses only the h0 geometric high-root minmax and does not claim a g refinement.

All of the above identities are ordinary linear algebra and Gauss's lemma, no numerical certificate required. Independent mathematical audits passed.

# Higher-power truncated torsion and rank-norm entropy

JA20261201 and GPT · 25 December 2026 (UTC+8) · Independent research · Unreviewed, no priority claim.

Independent general improvement; the separate [d8 q203 proof](D8-Q203-Higher-Power.md) applies these resources. This extends the earlier norm-aware group theorem and permits rank-j rather than rank-1 characteristic and entropy resources. Structural reviewer independently verified the higher-power group step.

Let d=2^b, C=dI+A with A integral square, E=||A||_F², h the number of Smith factors of C divisible by 2^(b+q), counting zero factors. Let s=dim ker C, a=algebraic multiplicity of −d. For a positive integer j put q'=q−(j−1)b, assume q'≥b. Let N be the nilpotent restriction of A to its rational generalized zero primary, J_j=rank N^j. Removing the generalized −d primary does not change this rank (distinct primary factors).

## Group inequality

First quotient the ambient integral lattice by the saturated invariant lattice of the generalized −d primary. The remaining C' is rationally invertible and has at least h−a Smith factors divisible by 2^(b+q): this follows by projecting any congruent rank-deficient lift, or equivalently comparing the mod-2^(b+q) generator count under deletion of a-dimensional lattice. If h≤a, the energy lower E≥d²a≥d²h holds already by Schur; otherwise H'=h−a>0.

Inside the quotient lattice, the saturated generalized zero-primary lattice gives block diagonal restrictions C0=dI+N and C''=dI+D, both nonsingular. Their 2-primary cokernel groups are G0,G',G'', with exact sequence 0→G0→G'→G''→0 (injectivity follows since C'' is rationally invertible). Denote by L_j the intersection of the lattice with im_Q N^j, a saturated invariant sublattice of dimension J_j. Multiplication by d^j acts on G0 as (−N)^j. Hence d^jG0 is in the image of the cokernel of C0 restricted to L_j. This restriction is dI plus nilpotent, with determinant d^J_j; therefore |d^jG0|≤d^J_j. No assumption of a direct sum or semisimple zero is needed.

Choose a capped 2-primary subgroup G of G' consisting of H' cyclic summands of order exactly 2^(b+q), and K=G∩G0. Set Q=G/K⊂G'', and D_j=d^jG/d^jK. This group is a quotient of Q because the map multiplication d^j followed by quotient kills K; its exponent divides 2^q'. Put L=log2|d^jG|=q'H'. Then
L=log2|d^jK|+log2|D_j|≤bJ_j+log2|D_j|.
In particular L≤bJ_j+nu2 det C''. Also for each cyclic summand of D_j exponent 2^v with 0<v≤q', v≤(q'/b) min(v,b) since q'≥b. Consequently
log2|D_j| ≤ (q'/b) log2|D_j/dD_j| ≤ (q'/b) log2|Q/dQ| ≤ (q'/b) log2|G''/dG''| ≤ (q'/b) alpha2,
where the middle inequality uses |Q/dQ|=|Q[d]|≤|G''[d]|. The last follows from C''≡D mod d and Smith of nonsingular integral D, alpha2=nu2 det D. For 0<q'<b the cyclic comparison instead uses max(1,q'/b); we do not use that variant here.

Let f be the product (with multiplicities) of all even-constant irreducible factors of char D, and X_e the sum of squared moduli of their roots, alpha2=nu2 f(0). Odd-constant factors have odd f(−d), so can be omitted from valuation. Suppose an auxiliary result gives ln|f(−d)|+alpha ln|f(0)|²≤beta X_e, with alpha≥0. Then c=beta/ln2 and combining the two group inequalities gives
(1+2b alpha/q') L ≤ c X_e + b(1+2b alpha/q') J_j.
Indeed alpha2≥(b/q')(L−bJ_j), valid even if RHS is negative. Substitution into L≤bJ_j+c X_e−2alpha alpha2 yields formula. For d≥4 use the [norm-aware theorem](Norm-Aware-Truncated-Torsion.md)'s audited elementary alpha=ln d, beta=.5 ln(d²+d+1), or any stronger certified coefficients.

## Orthogonal-energy resources at rank r_j

Split A=[−dI,U;0,X] over ker C and its orthogonal complement. Write R=E−d²s, eta=||U||²/R, A0=1−eta, tau=tr X/R, b_j=rank X^j/R, g=(a−s)/R, x=X_e/R, y=X_o/R (other nonzero D spectral energy), v=||N_R||²/R where N_R is the restriction of X to its generalized zero-primary in a real orthonormal basis. Write z=J_j/R. Supposing E<d²h yields H'=h−a>R/d²−(a−s). Thus with Gamma=b(1+2b alpha/q'), C=c/Gamma, T=q'/(bd²), necessary
d² T g + C x+z ≥ T.
All resource variables g,x,y,v,z nonnegative. Orthogonal Schur energy gives d²g+x+y+v≤A0. The trace estimate even roots ≤x/2 (by integer product |lambda−1|²≥1 and AMGM) and odd roots ≤y (product |lambda|²≥1, hence sum |lambda|≤sum |lambda|²) gives tau≤−d g+x/2+y. Eliminating y:
d²g+x+v≤A0,
(d²+d)g+x/2+v≤A0−tau.

Rank X^j=J_j+(a−s)+m_e+m_o, with nonzero eigenvalues counted algebraically. AMGM/log gives m_e≤X_e−2alpha2 ln2, m_o≤X_o (log t≤t−1). From group inequality above alpha2/R≥b(1/d²−g)−b²z/q'. Therefore
H3 g+v≤A0−b_j−2b ln2/d²+chi z,
H3=d²−1−2b ln2, chi=1+2b² ln2/q'.

Using strong trace inequality from [the strong trace inequality](Cyclotomic-Trace-Strong.md) with r=127/200,
T_even≤X_e−r m_e−alpha2 ln2.
As m_e/R≥b_j−z−g−y, substituting trace, energy and alpha2 gives
H4 g+r x+(1+r)v≤(1+r)A0−r b_j−b ln2/d²−tau+K4 z,
H4=d+(1+r)d²−r−b ln2, K4=r+b² ln2/q'.
This trace auxiliary does not depend on d and applies to all even-constant factors. No special root exception needed for r=.635.

## Entropy penalty at the last restriction

For W_i=im X^i, M=X|W_{j−1} has rank r_j and generalized zero primary im N_R^{j−1}. Its nilpotent restriction has rank J_j and energy v'R≤vR, by restriction of Frobenius norm. On the generalized zero-primary and its orthogonal complement, write M=[N_j,V;0,D_j] with D_j invertible. Since ker M=ker N_j inside the zero primary, an orthogonal basis of ker M⊥ gives exact determinant of its Gram by Schur complement. Thus its maximal volume is at most (v'R/J_j)^(J_j/2) ((A0−v')R/(r_j−J_j))^((r_j−J_j)/2), using artificial total A0 R even if actual energy smaller. Empty factors use endpoint convention. Compare with (A0 R/r_j)^(r_j/2), giving penalty (r_j/2) KL(J_j/r_j || v'/A0).

Factor X^j=M X^{j−1}; exterior norm of X^{j−1}≤ product of (j−1) top-r_j exterior norms of X. Together with the [stacked bound on AᵀY|W_j](Rank-Norm-Dual-Q36.md), the normalized unfiltered log torsion bound U_j loses at least b_j KL(z/b_j||v'/A0)/2. Transfer lower req_j=q' ln2/d² forces delta=U_j−req_j≥0. Pinsker gives z≤ b_j v'/A0+sqrt(b_j delta), hence z≤k v+t0 with k=b_j/A0, t0=sqrt(b_j delta). This can be substituted in every upper constraint, as all become weaker when z increases. Here U_j is the unfiltered upper retaining ordinary uniform top-r_j AMGM for each of j X factors, not an estimate that has already charged the same Frobenius energy. No KL saving is deducted twice. We are in the positive-transfer case R>0 and A0>0; otherwise the target rank is zero. Binary variational tangent may tighten, but not needed for the stated theorem.

## Independently improved filtered quotient

Let Z=ker(X−I), with dimension G. Since Z⊂W_j, dim im X^j(X−I)=dim W_j−G. Orthogonal split Z⊕Z⊥ gives X=[I,U1;0,X0], where ||X0||²≤||X||²−G. Commutation and annihilation of Z show X^j(X−I)=(X−I)|Z⊥ X0^j P_{Z⊥}; the output of X0^j is W_j projected onto Z⊥, namely W_j∩Z⊥ because Z⊂W_j. The Frobenius norm squared D=||(X−I)|W_j||² is unchanged when restricting to W_j∩Z⊥. Therefore the exterior bound for all j power factors improves to ((A0−gamma)/b')^(j b' R/2), gamma=G/R, b'=b_j−gamma. Here the exponent is for the full volume; normalize logs by R. This uses the invariant kernel to quotient, not an assumed orthogonal invariant decomposition. On S=im X^j(X−I), trace is R(tau−gamma), X|S energy≤R(A0−gamma) by orthogonal Schur on the S quotient, and Xᵀ|S energy≤A0 R. Thus normalized bottom nuclear bound S0=sqrt(A0[d²+(2d tau+A0−(2d+1)gamma)/b'])+eta/sqrt(b'); retain the favorable subtraction. Top square bound d² eta R. With optimized stacked scalar L>0 the corresponding filtered log upper per R is
b'[ln L+S0/L−1+euler d² eta/(2L²)−(j+2)/2 ln b'+j/2 ln(A0−gamma)+1/2 ln D_norm],
D_norm≤A0+b_j−2 tau.
Cases with zero rank or zero energies follow by limit or contradict positive torsion.

The generalized filtered quotient refinement is independently reviewed, but is not required by the separate exact d8 q203 proof. Full matrix results in this note are written proofs, not end-to-end Lean.

## Exact removal of the filtered rank-loss variable

In the last section, drop favorable −(2d+1)gamma and replace tau by tau_+=max(tau,0), to enlarge S0 and ensure S0²≥A0 d². Use the earlier simpler stacked bound log S0+euler d² eta/(2 S0²), whose penalty may be further enlarged to euler eta/(2A0). This is valid even when the actual bottom radical is smaller: choose the enlarged S0 as the scalar L in the full stacked lemma, and bottom nuclear term ≤1 can be dropped.

Set p=b_j−gamma>0, a=A0−gamma>0, B=A0+2d tau_+>0, H(p)=sqrt(A0(d² p+B))+eta. Then S0=H(p)/sqrt(p). With D_norm=A0+b_j−2tau>0 (upper Frobenius bound of X-I restriction), the normalized filtered log bound becomes
F(gamma)=p[ln H(p)−((j+3)/2) ln p+(j/2)ln a+(1/2)ln D_norm+euler eta/(2A0)].
Here H is increasing in p. Its derivative wrt gamma is exactly
F'(gamma)=−F(gamma)/p−p H'(p)/H(p)+(j+3)/2−j p/(2a).
Whenever F(gamma)≥req, use a≤A0≤1 and AMGM:
F'(gamma)≤(j+3)/2−req/p−j p/(2a)≤(j+3)/2−sqrt(2j req).
If req>(j+3)^2/(8j), the derivative is strictly negative throughout the superlevel. Thus F(gamma)≥req anywhere in the admissible interval implies F(0)≥req. Proof by continuity: if F(0)<req and F(gamma)≥req, its first crossing from below has nonnegative derivative, contradicting the strict inequality. Endpoint p=0 or a=0 cannot have positive actual exterior volume; handle them separately. This argument does not claim global monotonicity of F, only that the superlevel cannot be entered from below.

Consequently one can test a single filtered bound at the actual unfiltered rank b_j, with no extra gamma subdivision, when req is above the elementary threshold. This applies for d8,j3,q202 and d16,j4 near high precision. The result uses the higher-power quotient-by-ker(X-I) factor proved above. At gamma=0 it is the usual filtered scalar log expression evaluated at z=1/b_j rather than maximized over arbitrary filtered rank. It may be combined with previous filtered tangent by taking min of necessary upper tests. The separate [q202 d8 proof](D8-Q202-Higher-Power.md) turns this new necessary bound into an exact all-domain threshold certificate.

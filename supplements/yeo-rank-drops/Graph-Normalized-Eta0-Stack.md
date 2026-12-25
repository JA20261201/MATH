# Graph-normalized first stack with shared null-column energy

JA20261201 and GPT · 25 December 2026 · Independent research, not peer reviewed. No priority claim.

Independently audited ordinary upper on the unfiltered transfer for every positive j. It uses the same actual cross energy η0 as the [doubled first-power discriminant](Doubled-First-Power-Discriminant.md), and is an alternative upper to the old stack, not an additive extra entropy loss.

Let A=[−dI,U;0,X] in the orthogonal K=ker(dI+A),V=K⊥ splitting, Y=[U;dI+X], R=||U||²+||X||²>0, η=||U||²/R, A0=1−η; τ=tr X/R. In V split E=(ker X)⊥, Z=ker X. Write U_E=U|E and U0=U|Z, η0=||U0||²/R, p0=rank U0/R. Thus ||U_E||²/R=η−η0. For W_j=im X^j, r_j>0, b_j=r_j/R,z=R/r_j, the unfiltered transfer has block A^T Y|W_j times X^j.

In output coordinates K⊕E⊕Z its first factor is the stack

    [−d U_W ;
     Xᵀ|W (dI+X|W)+U_Eᵀ U_W ;
     U0ᵀ U_W].

Indeed Xᵀ has output in E. The K/Z pair has graph embedding G=[−dI;U0ᵀ], whose Gram is d²I+U0U0ᵀ. With D=(I+U0U0ᵀ/d²)^(1/2), G D⁻¹/d is isometric. Its image is orthogonal to the remaining E block. After this isometry the original stack is the product of diag(D,I_E) with a simpler stack consisting of top d U_W and the unchanged E block. Every singular value of D is ≥1, so the r_j exterior norm of this block-diagonal scaling is at most det D. Consequently

    vol(AᵀY|W_j) ≤ det D · vol([d U_W; Xᵀ|W(dI+X|W)+U_Eᵀ U_W]).

The normalized log charge satisfies log det D/R ≤ η0/(2d²); more sharply it is ≤(p0/2)ln(1+η0/(p0 d²)) by AMGM on rank U0 (zero if p0=0). No assumption that U0 and U_E have orthogonal output images.

The top squared energy is still ≤d²η R. The bottom nuclear norm is at most

    sqrt(A0 R · (d²r_j+2dτ R+A0 R)) + R sqrt(η(η−η0)).

This follows from Frobenius Cauchy–Schwarz for Xᵀ restricted to W_j and dI+X on W_j, plus the same inequality for U_EᵀU_W. Since W_j is invariant and the quotient by W_j is nilpotent, tr(X|W_j)=tr X. The radical is nonnegative for actual matrices; the energy cap A0R only enlarges it.

In d4 write

    S_new=sqrt[A0(16+(8τ+A0)z)] + sqrt(η(η−η0))sqrt(z).

The old bottom nuclear parameter S_old has η instead of sqrt(η(η−η0)) in the second term. The normalized [optimized stacked bound](Rank-Entropy-FM-Q35.md) for any L>0 therefore becomes

    U_new,j = η0/32 + b_j [ln L + S_new/L−1 + 8eη/L²
                              − ((j+1)/2) ln b_j + (j/2) ln A0].

Here e=exp(1), and the rank-aware logdet charge can replace η0/32. Take L=(S_new+sqrt(S_new²+64eη))/2 or any positive L. The same top and all X-power energy caps remain; no second subtraction of old nuclear loss. Use min with old stack and other independently valid upper estimates, then apply appropriate lattice/entropy factors only once. This proof concerns the unfiltered W_j; it does not automatically assert the analogous filtered +1 resource. η0=0 and η0=η are valid endpoints, and rank zero is trivial.

## Exact point diagnostic

With b=(1.098279,1.071667,1.047987), η=.051107, η0=.050288, τ=.211231, the [standalone exact diagnostic](evidence/q34-eta0-stack-diagnostic.js) and [receipt](evidence/q34-eta0-stack-diagnostic.json) compute old and new chosen-L stacks by outward integer arithmetic. Certified gains old minus new at j1/j2/j3 respectively at least .008421731, .008286302, .008164280. Native and hosted V8 agree exactly. This is an upper-bound comparison at rational parameters, not an assertion the point is now excluded or realized by an integer matrix. Source SHA-256 e9115ab44da3f19305073de6e09c73e38cb6c2a84f46089a68d94b8bbed0eed2. No unrestricted q34 or extra Lean count.

# Consequences of unrestricted q34 and a nonorthogonal nil-energy q33 class

JA20261201 and GPT · 25 December 2026 · Independent research, not peer reviewed. No priority claim.

Independently audited ordinary mathematics. No unrestricted q33 or q32 claim.

## 1. q34 resource simulation improves the interpolation bound

Use the now complete [unrestricted q34 certificate](Q34-Unrestricted-Saturation.md), with its actual necessary resources, not its saturation conclusion alone. Let d=4, E=||A||²_F, C=4I+A, h count Smith factors divisible 2^(q+2) including zeros, s=dim ker C, a algebraic multiplicity of −4. Assume E<16h (h≤a impossible by Schur), H=h−s>0, R=E−16s>0, g=(a−s)/R≥0. For any integer 4≤q≤34 define q_j=q−2(j−1), Q_j=34−2(j−1), j=1,2. If R≤16H(q−2)/32, then q_j H/R≥Q_j/16 because q/34≥(q−2)/32. Both q_j≥2. The actual torsion transfer volume lower normalized by R is therefore at least Q_j ln2/16. Moreover the group lengths L_j=q_j(h−a) satisfy
L_j≥R Q_j(1/16−g)
since q_j≤Q_j and g≥0. The norm-aware higher-power group upper bounds L_j≤2J_j+ν₂ f(−4), L_j≤2J_j+(q_j/2)α₂ imply the same bounds for Q_j lengths and coefficient Q_j/2, since α₂≥0. All rank, spectral, entropy, direct active lattice, reverse propagation and split determinant resources used in q34 are independent of q except through these normalized transfer/group inputs. Thus the full q34 certificate excludes this putative counterexample. This requires no reversal of monotonicity of actual q.

For q<34, the resulting unconditional integer energy bound is
F_k(q,2,n)≥floor[16(q−2)k/32]+1.
Indeed E<16h forces R>16H(q−2)/32, hence E=16s+R>16(q−2)h/32, and E≥16h also gives the strict inequality when h≥k≥1. In particular q33 gives floor(15.5k)+1, q32 gives 15k+1. This is not full saturation, and prior lower-precision bounds may be stronger. The same ratio criterion gives exact saturation for any counterexample regime with R≤16H(q−2)/32. No equality classification at q<34 follows from this criterion.

## 2. q33 saturation under small nil trace deficit, without Gram invariance

Let L0=ker A^n be original generalized-zero primary, N=A|L0 nilpotent, J=rank N, E_N=||N||² in its Euclidean metric. Let R'=E−16a≥0, X energy sum of squared moduli of roots of the retained even-constant nonzero spectral factor f. Orthogonal Schur decomposition beginning with L0 gives X+E_N≤R' (and additional off-block energy can be kept if known).

Use the audited [norm-aware truncated group theorem](Norm-Aware-Truncated-Torsion.md) with d4, α=33/25, c<34/16. If h≤a, E≥16h immediately. Otherwise H'=h−a>0. At q33,
(33+4α)H'≤ c X +(2+8α/33)J,
where the left after dividing by 16 equals Q*=957/400 times 16H'. The coefficient of J is B*=58/25=928/400, and c<850/400. (The group theorem has L=33H' and is valid since q≥b.) Therefore the condition
928 J−850 E_N ≤107 R'                         (A)
suffices for E≥16h, since RHS ≤(850(R'−E_N)+928J)/400≤957R'/400 and hence 16H'≤R'. This holds for arbitrary complex and nonnormal matrices, without −4 semisimplicity or zero-primary Gram invariance.

Three useful consequences:
- J≤107 R'/928 suffices (no nil geometry condition).
- E_N≥(32/33)J suffices independent of J: 928J≤957 E_N, and E_N≤R' implies (A). This admits actual nil energy up to about 3.03% below rank, so is weaker than old Gram-invariant sufficient condition.
- If E_N≥J then the old norm-aware theorem already gives ideal q32 saturation (the Gram-invariant hypothesis was a sufficient route to that trace inequality, not necessary).

For q≥33, monotonicity of divisibility gives same q33 saturation within this class; projection construction A=−4P for integral 4P supplies equality attainable. This is a subclass statement; no unrestricted claim at q33 or q32 and no equality characterization beyond attainability is asserted here.

## 3. Primitive lattice sufficient criterion

L0 rational, W=ker N=ker A, Z=im N rational. For Λ_V=V∩Z^n let D_V=det Λ_V. Nil map N carries Λ_L0 into Λ_Z, with finite saturation index I_N=[Λ_Z:NΛ_L0] for J>0. Exact rank-volume identity
vol_J(N)=I_N D_Z D_W / D_L0
follows primitive basis/projection formula. Thus if Λ=ln[D_L0/(I_N D_Z D_W)] (which may be negative), AMGM yields
E_N≥J exp(−2Λ/J)≥J−2Λ.
Use empty rank J0 conventions: N=0, W=L0, Z=0, I_N=1, Λ=0. The ambient determinantal divisor Δ_J(A) divides I_N, because every J-minor of A times an integer basis of Λ_L0 is an integer linear combination of J-minors of A and the gcd of maximal minors is the index in the primitive image. Hence one can also replace I_N by Δ_J(A) to obtain a safe upper Λ.

A sufficient explicit linear condition for q33 is
78J+1700 max(0,Λ)≤107 R'
by substituting E_N≥J−2Λ_+ into (A). Alternatively, using J≤E_N+2Λ_+≤R'+2Λ_+, the simpler Λ_+≤R'/64 suffices, since 78R'+1856Λ_+≤107R'. The exact nonlinear condition
928J−850J exp(−2Λ/J)≤107R'
is stronger when J>0. In particular if J>R'/32, Λ≤−(J/2)ln(1−R'/(32J)) implies E_N≥J−R'/32 and thus q33 via X+J≤R'+R'/32 and the same norm-aware inequality with c≤B*. If J≤R'/32 the trace-deficit bound is automatic.

This lattice criterion does not require L0 to reduce AᵀA. It quantifies the nonorthogonal nil primary rather than imposes exact invariance. It can be weak when Λ large; no claim every integral A meets it.

## 4. Retain the entire outgoing row-block energy

In the orthogonal split L0⊕L0⊥ write A=[N,T;0,Y]. In §2 the stronger bound X+E_0≤R' holds with E_0=||N||²+||T||²=||P_{L0}A||², since Schur on Y alone pays 16a+X. Every criterion in §2 may therefore use E_0 instead of E_N. In particular E_0≥(32/33)J suffices at q33 and E_0≥J suffices at q32. This includes matrices where the nil block itself has Euclidean energy below rank but its off-diagonal coupling makes up the deficit.

A separate lattice test for E_0 follows by applying the rank-volume formula to Aᵀ|L0 (integer on Λ_L0). Let J_0=rank(Aᵀ|L0)=rank(P_{L0}A)≥J, W_0=ker Aᵀ∩L0, Z_0=im(Aᵀ|L0), and I_0=[Λ_{Z_0}:AᵀΛ_{L0}]. Its positive singular product is I_0 D_{Z_0}D_{W_0}/D_{L0}. Consequently E_0≥J_0 exp(−2Λ_0/J_0), where Λ_0=ln[D_{L0}/(I_0 D_{Z_0}D_{W_0})], with empty-rank conventions. The exact nonlinear sufficient criterion 928J−850 J_0 exp(−2Λ_0/J_0)≤107R' is sometimes stronger than testing the nil map alone. As before I_0 may be lower-bounded by ambient Δ_{J_0}(A). These are alternative sufficient conditions and not a claim E_0≥J universally.

## 5. Arbitrary triangular coupling: local nil-deficit criterion

The same q33 energy hypothesis admits a cumulative local version. Suppose each singular diagonal block C_i=4I+A_i in a block upper triangular decomposition has semisimple local −4, so a_i=s_i, and satisfies (A) with its own R'_i=E_i−16s_i, J_i and nil energy E_{N,i} (or the stronger row energy E_{0,i}). No assumption on cross-block coupling or the global Jordan form. We may use the SCC decomposition, in which nonsingular diagonal components satisfy the previously audited determinant-support bound on total truncated Smith length.

For a singular block, quotient by the saturated local ker C_i. Its finite torsion subgroup injects into the nonsingular quotient coker: a torsion representative lies in im_Q C_i; if it maps to zero then x−C_i y lies in ker C_i∩im_Q C_i=0 by semisimplicity, so the original class was zero. Truncated finite Smith lengths monotone under subgroup embedding as in the norm-aware proof. Choose the entire capped 2-primary subgroup in the nonsingular quotient, capped at exponent 35, so L is its total truncated length after multiplication by4. Norm-aware (3) with q33 gives
(1+4α/33)L≤c X+B*J≤(957/400)R'_i
under (A), with B*=58/25. Dividing yields L≤33R'_i/16. Thus local total truncated length including zero factors obeys
L_{2,35}(C_i)≤33s_i+33R'_i/16=33E_i/16.
For nonsingular SCC blocks, the earlier determinant/graph bound L_{2,35}(C_i)≤2E_i≤33E_i/16 applies without other hypotheses. The audited triangular composition inequality L_{2,35}([C1,T;0,C2])≤L_{2,35}(C1)+L_{2,35}(C2)+2||T||² then yields L_{2,35}(C)≤33E/16 since 2≤33/16 and energies partition. Every high factor of C contributes 33 to this length, including zeros, so 33h≤33E/16 and saturation follows. This is an all-dimensional composable class with local trace tolerance replacing local Gram invariance. The analogous q32 statement follows when every singular local nil energy (including row coupling) is ≥J_i, using the original ideal norm-aware coefficient condition. No condition is imposed on global Jordan defect generated by couplings.

## 6. Exact bridge to the normalized X nil variables (no metric assumption)

This matters for the q33 coherent LP, whose nil variables refer to the orthogonal K⊥ quotient X rather than the original A zero-primary. Let K=ker(4I+A), A=[−4I,U;0,X], R=E−16s. Let Z=ker X^n (generalized zero-primary of X), N=X|Z, j0=rank N/R, v0=||N||²/R, η0=||U|ker X||²/R, g=(a−s)/R. Let L=ker A^n be the original zero-primary. The space W=K⊕Z is A-invariant; L is the zero-primary within W, and projection onto Z along K gives a linear isomorphism L→Z intertwining A|L and N. Indeed the −4 block is invertible and the unique graph L is T:Z→K solving T(4I+N)=U|Z. Hence original nil rank J equals rank N exactly (not necessarily its Euclidean energy).

In the orthogonal W=L⊕(W∩L⊥) splitting, A|W has block [A|L, T';0,−4I_s], because L is invariant and quotient W/L is precisely −4I (the invariant K provides an algebraic complement). Total energy of this restriction, computed in the original orthogonal K⊕Z split, is 16s+||U|Z||²+||N||²; its bottom row energy in L⊕(W∩L⊥) is exactly 16s. Consequently
||P_L A|W||²=||U|Z||²+||N||²,
so original full row energy E_0=||P_L A||²≥||U|Z||²+||N||²≥R(v0+η0), since ker X⊂Z. Also R'/R=1−16g. Applying §4 yields the exact q33 sufficient condition
928 j0−850(v0+η0)≤107(1−16g).
Thus every actual q33 counterexample satisfies the strict reverse inequality; an LP may safely retain weak ≥. This explicitly bridges the metric issue: we never identify ||A|L||² with ||N||², instead pay the original incoming row-coupling energy. The stronger actual ||U|Z||²/R can replace η0 if tracked.

# Kernel-layer lattice curvature criterion at the ideal q32 threshold

JA20261201 and GPT · 25 December 2026 · Independent research, not peer reviewed. No priority claim.

Ordinary mathematical theorem, based on the previously certified norm-aware truncated torsion inequality. No unrestricted q32 claim. The conditional scalar consequences and telescoping have also been Lean-checked; see the end of this note. The endpoint criterion permits nonorthogonal generalized primary spaces, arbitrary Jordan defect at −4, and arbitrary dimensions.

## Theorem

Let A∈M_n(Z), C=4 I+A, E=||A||_F², and h be the number of Smith factors of C divisible by 2^(2+q), including true zero factors, for q≥32. Put s=dim ker C and a=the algebraic multiplicity of −4 as an eigenvalue of A. In the orthogonal decomposition K⊕K⊥, K=ker C, write A=[−4 I U;0 X]. Define the rational invariant nested subspaces
 S_j=K⊕ker X^j, j≥0, S_0=K.
For every rational subspace W write Λ_W=W∩Z^n, with Euclidean covolume D_W (unit for zero dimension), and put D_j=D_{S_j}. Let m be the nilpotency index on the generalized zero-primary Z=ker X^n, taking m=1 if Z=0. Thus S_m=K⊕Z. Put H_j=S_{j+1}∩S_j⊥, l_j=dim H_j.

For j≥1 define the quotient image I_j=P_{H_{j−1}}A(H_j) and Q_j=S_{j−1}⊕I_j. Then the following computable sufficient condition implies E≥16h:

```math
B_{\rm lat}:=\ln\frac{D_m D_0}{D_{m-1}D_1}
+\sum_{j=1}^{m-1}\ln\frac{D_j}{D_{Q_j}}\le0. \tag{1}
```

If the generalized zero-primary has all its Jordan blocks of one common length m, then it is enough that

```math
D_mD_0\le D_{m-1}D_1.\tag{2}
```

If m=1, the sum is empty and both conditions hold with equality. For q≥33 the weaker sufficient condition $`B_{\rm lat}\le(E-16a)/64`$ follows from the already proved q33 nil-deficit theorem (proved below). This criterion is on actual integer matrices, not a claim about all matrices. In dimensions n≥k the usual diagonal correction A=−4 diag(I_k,0) realizes E=16k with h=k and meets (1) (m=1), so the restricted minimum cost is exactly 16k, not merely a lower estimate.

## Proof of rationality, projected quotient volume and endpoint bound

In the displayed orthogonal splitting C has its last-column block Y=[U;4I+X]. It is injective because ker C=K. Therefore C A^j has last-column block Y X^j and S_j=ker(C A^j), proving rationality. Since A induces X on K⊥ after projection, S_j is invariant and $`A^{-1}S_{j-1}=S_j`$ for j≥1. For w∈H_j, Aw lies in S_j; if its projection to H_{j−1} vanishes then Aw∈S_{j−1}, whence w∈S_j and w=0. Thus B_j=P_{H_{j−1}}A|H_j injective, with rational image I_j and l_j≤l_{j−1}. The projection removes the K-output part; B_j=P_{H_{j−1}}X|H_j has squared energy at most ||X|H_j||_F².

For nested rational V⊂W, Λ_V is primitive in Λ_W: if a multiple of an integral vector lies in V then the vector lies in V. Extend its lattice basis to one of Λ_W. Projecting the remaining basis onto W∩V⊥ gives a lattice basis of the projected quotient lattice, with covolume D_W/D_V by orthogonal Gram determinant factorization. Thus the domain quotient lattice on H_j has covol D_{j+1}/D_j. Because A integral and $`A S_{j+1}\subseteq S_j`$ and $`A S_j\subseteq S_{j-1}`$, the induced B_j sends this lattice into the projected target quotient lattice P_{H_{j−1}} Λ_{S_j}. Its intersection with I_j is precisely P_{I_j}Λ_{Q_j}: an integral representative indexed in S_j lies in S_{j−1}⊕I_j if and only if its projection onto H_{j−1} lies in I_j. Thus this saturated image lattice has covol D_{Q_j}/D_{j−1}. The image of the domain quotient lattice is a finite-index sublattice (injective, full rank in its rational image). Comparing covolumes proves

```math
\mathrm{vol}_{l_j}B_j\ge\frac{D_j D_{Q_j}}{D_{j+1}D_{j-1}}.
```

Here all covolumes are positive. If l_j=l_{j−1}, I_j=H_{j−1}, Q_j=S_j exactly. No monotonicity of D_j or D_{Q_j} is assumed.

For l_j>0, AMGM on the nonzero singular squares yields

```math
\|X|_{H_j}\|_F^2\ge l_j\exp\!\left(\frac{2}{l_j}\ln\frac{D_j D_{Q_j}}{D_{j+1}D_{j-1}}\right).
```

Using exp t≥1+t, equivalent additive lower

```math
l_j-\|X|_{H_j}\|_F^2\le2(\ln D_{j+1}-2\ln D_j+\ln D_{j-1}+\ln D_j-\ln D_{Q_j}).
```

The active nil layers H_j for j=1,...,m−1 are mutually orthogonal and decompose Z⊖ker X. H_0=ker X contributes zero X energy. Let J_X=rank(X|Z), E_X=||X|Z||². Then sum l_j=J_X, sum of actual X energies=E_X. Telescoping the second differences gives exactly

```math
J_X-E_X\le2B_{\rm lat}.\tag{3}
```

For all zero Jordan blocks common length m, l_0=...=l_{m−1}, so every intermediate Q_j=S_j and (1) reduces to (2). For m=1, J_X=0, E_X=0 and (3) holds directly.

## Bridge to original integral generalized-zero row energy

The original generalized zero-primary L=ker A^n is contained in W=K⊕Z. Projection onto Z along K intertwines A|L with X|Z and is an isomorphism. Indeed K is invariant with action −4 I and generalized zero-primary in W is a graph T:Z→K satisfying T(4I+X|Z)=U|Z; since X|Z nilpotent this equation has a unique solution. Consequently $`J:=\mathrm{rank}(A|_L)=J_X`$. There is no identification of Euclidean norms under this generally nonorthogonal graph.

Compute the restriction energy of A on W in two orthogonal splittings. In K⊕Z it is 16s+||U|Z||²+E_X. In L⊕(W∩L⊥), L is invariant and the quotient W/L acts as −4I (K provides algebraic complement). Thus the bottom-row energy is exactly 16s. The original total outgoing row energy $`E_0:=\|P_L A\|_F^2`$ satisfies

```math
E_0\ge\|P_L A|_W\|_F^2=\|U|_Z\|_F^2+E_X\ge E_X.
```

By (3), $`J-E_0\le2B_{\rm lat}`$. This bridge handles both a defective −4 eigenvalue and arbitrary metric distortion.

## From the verified torsion inequality to saturation

For completeness cite the exact norm-aware truncated torsion lemma with its verified d=4 constants $`\alpha=33/25`$, $`c<34/16`$ ([Norm-aware truncated torsion](Norm-Aware-Truncated-Torsion.md), §2). Write R'=E−16a; let x be the sum of squared moduli of all even-constant nonzero characteristic orbits after removing generalized zero and −4 primary. Orthogonal Schur decomposition beginning with L gives
 $`x+E_0\le R'`$,
since E_0 accounts for the first row block and the other square block has eigenvalues including a copies of −4 and the x roots. This uses Schur's Frobenius spectral inequality and does not identify any nonorthogonal norm.

If h≤a then E≥16a≥16h by Schur. Otherwise quotient by the saturated generalized −4 primary. Its integral quotient C' is nonsingular and has at least h−a Smith factors of exponent ≥2+q: in an integral basis adapted to that saturated primary, project the mod-N kernel onto the quotient kernel. Multiplication by 2^(q+1) gives elementary 2-torsion dimensions h and at most h(C') in their respective mod-N kernels; the projected kernel dimension that can be lost is at most a (first a coordinates). This proves h(C')≥h−a. For any cutoff q₀≤q, choose exactly h−a such cyclic factors of C' capped at exponent 2+q₀. The established norm-aware lemma gives for L=q₀(h−a)

```math
(1+4\alpha/q_0)L\le c x+(2+8\alpha/q_0)J.\tag{4}
```

The constants follow from the independently audited scalar estimate $`\ln|f(-4)|+\alpha\ln|f(0)|^2\le(184/125)x`$, with c=(184/125)/ln2<34/16. Equation (4) is the prior group theorem; no new spectral estimate is assumed.

At q₀=32, if (1) holds then E₀≥J. Since c<34/16<2+8α/32, (4) implies

```math
(1+4\alpha/32)32(h-a)\le(2+8\alpha/32)(x+J)\le(2+8\alpha/32)R'.
```

As 32(1+4α/32)=16(2+8α/32), E≥16h follows.

At q₀=33 under $`B_{\rm lat}\le R'/64`$, we have J−E₀≤R'/32. Bound c<34/16<2+8α/33=58/25. Consequently the sharper estimate

```math
cx+(58/25)J\le(58/25)(x+J)\le(58/25)(33/32)R'=(957/400)R'.
```

holds. The left factor (33+4α)=957/25=16·957/400 gives E≥16h. This verifies the asserted q33 tolerance independently of any unproved layer-tail bound.

## Sharp finite flag example

Take A=diag(−4,N) with N e1=−e3,N e2=e3,N e3=e1+e2 in a 3-dimensional complement. Then X=N, ker N=span(e1+e2), ker N²=span(e1+e2,e3), N³=0, single length-three block. The primitive covolumes are D0=D3=1,D1=D2=sqrt2. Each l0=l1=l2=1. B1 sends e3→e1+e2, B2 sends (e2−e1)/sqrt2→sqrt2 e3; both have singular value sqrt2, agreeing exactly with $`D_j^2/(D_{j+1}D_{j-1})`$. The endpoint condition holds strictly, and the matrix has a nonorthogonal kernel chart. The example demonstrates the quotient-volume inequality, not that the new threshold improves a known example-specific lower bound or that (1) is universal.

Neither q32 nor q33 is claimed unrestricted. The criterion is a genuine sufficient subclass; equality is attainable by standard diagonal corrections but not classified.

## Optional exact refinements and other d

The quotient-volume comparison is actually equality with the integer saturation index $`\iota_j=[P_{I_j}\Lambda_{Q_j}:B_j(P_{H_j}\Lambda_{S_{j+1}})]\ge1`$. Thus one may replace $`B_{\rm lat}`$ everywhere by $`B_{\rm lat}-\sum_{j=1}^{m-1}\ln\iota_j`$, a sharper sufficient criterion. Alternatively use the direct nonlinear lower

```math
E_X\ge \sum_{j=1}^{m-1}l_j\left(\frac{\iota_j D_j D_{Q_j}}{D_{j+1}D_{j-1}}\right)^{2/l_j}.
```

It suffices that this right side be at least J_X (for q32) or at least J_X−R'/32 (for q33). No unproved index divisibility is required.

The flag and original nil-row bridge are independent of d (replace 4 by d in the defining graph equation and bottom-row energy). Existing elementary norm-aware coefficients $`\alpha=\ln d`$, $`c=\tfrac12\log_2(d^2+d+1)`$ give ideal q=b d² for any d=2^b satisfying $`c\le b+2b\alpha/d^2`$, since then x+J≤E−d²a yields the same proof of the ideal plateau. In particular d=4,8,16,32,64 satisfy this inequality by the [earlier certified](Norm-Aware-Truncated-Torsion.md) $`d+1\le4(\ln d)^2`$; d=2 was already unrestricted. No assertion is made that this elementary coefficient condition holds for all d.

A non-Gram-invariant variant: enlarge the sharp example by a nonzero scalar block 1 coupled into the nil block. In block form take A=diag(−4, [[N,e3],[0,1]]) with N as above. The generalized zero-primary is still the coordinate first three axes of the four-dimensional complement; Nᵀe3=(−1,1,0)≠0, so AᵀA does not preserve this primary. Its kernel flags and covolumes D0=D3=1, D1=D2=sqrt2 are unchanged because the extra scalar 1 is invertible and creates no zero-primary vectors. The strict endpoint criterion remains true. This illustrates that Gram invariance is not required, while correctly remaining within the previously known nil row-energy sufficient condition E_0≥J. The novelty here is the exact lattice-curvature certificate for that condition, not a claim to enlarge the class beyond it.


## Conditional Lean verification

[KernelLayerCurvature.lean](../../lean/KernelLayerCurvature.lean) compiles under pinned Lean 4.37.1/Mathlib and passes independent leanchecker replay with five audited theorem objects: the exponential-to-additive inequality, exact finite telescoping, the combined finite bound, and q32/q33 conditional saturation arithmetic. See [replay receipt](evidence/kernel-layer-smith-loss-lean-replay.log). The geometric quotient-lattice volumes, original-row/Schur bridge and group inequality remain ordinary proof premises, not end-to-end Lean-verified.

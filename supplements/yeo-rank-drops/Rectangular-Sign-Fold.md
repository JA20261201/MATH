# Sign-fold completions and precision-preserving sheared deletion

JA20261201 and GPT · 25 December 2026 · Written mathematics and exact finite controls, not peer reviewed. No priority claim. The bounds below do not settle unrestricted q33.

Let d=2^b with b≥1, q≥1, m=b+q and t=ceil(q/b). A is an integral square matrix, C=dI+A, e=||A||²_F, and h_m(C) counts Smith factors whose 2-valuation is at least m (zero factors have infinite valuation). For a finitely generated group G, the high count is dim over F₂ of 2^{m−1}G/2^mG. Thus a surjection cannot increase it; quotienting by r generators decreases it by at most r. For the latter assertion, the kernel on this layer is an image of a subgroup of the r-generated subgroup in G/2^mG, hence has dimension at most r (subgroups of an r-generated finite abelian 2-group need at most r generators). Use L(C)=sum(min(v,m)−min(v,b)), also on rectangular full-row-rank matrices using their finite cokernel; a length v=∞ contributes q. Write T₂(C) for finite 2-primary torsion.

## 1. Complete a rectangular presentation, without extra energy

Let B=[dI_n+X | Y] be full row rank over Q. Put j=nullity_Q(dI_n+X). Choose n−j original columns spanning their image and denote the other j original indices by J. Choose j columns of Y, indexed by P, complementing this rational image, and pair P bijectively with J. For each matched pair (p,k), add either sign of Y_p onto original column k. The resulting square matrix C'=dI_n+X' is nonsingular for **every** sign choice: in the multilinear determinant expansion every term using fewer than j extra columns has rank <n, and the sole remaining term is a signed nonzero basis determinant. This includes j=0. Since the columns of C' lie in B's column lattice, coker C' surjects onto coker B. Choose the sign in each distinct target column to minimize its squared error. Then exactly

    e' = ||X||² + sum_{p∈P} ||Y_p||² − 2 sum_{(p,k)} |<X_k,Y_p>|.

We may use the best permitted choices. More generally any integral folding X'=X+YV for which C' is nonsingular gives the same surjection; it is valid to reuse a Y column, but its cost must be recomputed from the actual X'. The distinct-column construction guarantees e'≤||X||²+||Y||² without a search.

By Yeo's nonsingular Theorem C (see [the original model and cited source](Rank-Drops-Beyond-Two.md)), e'≥t h_m(B). Moreover

    log₂ |d·coker(B)₂| ≤ log₂ |d·coker(C')₂| ≤ b e'.

The first bound follows by surjection on finite 2-primary groups and then multiplication by d. For the second, [the nonsingular determinant/tree argument](SCC-Primary-Composition.md), §3, actually bounds the **uncapped** sum of max(v−b,0). Apply it to each connected weak component of C' (after splitting the support of X'); a tree has det=d^n and an exponent above b saves at least b in the clipped baseline, while a component with at least n signed units has total valuation ≤ b times the number of units. A zero singleton contributes zero. Thus the bound does not assume semisimplicity or a restriction on the Jordan form.

For singular square C of true nullity g, take any g coordinate indices I whose evaluations on ker(Cᵀ) form a basis, and put O=Iᶜ. Removing output rows I gives such a full-row-rank B with X=A[O,O], Y=A[O,I]. Indeed the O rows are independent, since there is no nonzero left null vector vanishing on I. The projection coker C → coker B kills the image of Z^I. This copy is free of rank g: the coordinate span maps injectively even after tensoring with Q, by the left evaluation basis property. In fact the original finite torsion embeds in coker B; no claim of splitting. An embedding of a finite abelian 2-group does not increase any high count (use the 2-torsion in 2^{m−1}G). Consequently, with W=e−e' measured on the chosen fold,

    e ≥ W + t(h_m(C)−g),
    log₂ |d T₂(C)| ≤ b(e−W),     L(C) ≤ qg+b(e−W).                 (1)

The guaranteed W is all removed row energy, unused Y-column energy, and twice the sum of the matched absolute inner products. The transposed choices also apply. No primitive-volume, orthogonality or peripheral integral-splitting assumption is needed.

In particular this genuinely composes through directed SCCs, unlike per-block high-factor counts. Choose W_i as above for singular diagonal blocks; W_i=0,g_i=0 for nonsingular ones. The [general truncated-length composition](SCC-Primary-Composition.md) charges at most b times cross-block energy. Thus L(C)≤q sum g_i+b(e−sum W_i). At q≥b d² put β=q/d²; if

    b sum W_i + (β−b)e ≥ q sum g_i,

then e≥d² h_m(C), in arbitrary dimension and with no local −d-semisimplicity hypothesis. For d=4, q=33 this reads sum W_i+e/32≥16.5 sum g_i. One may independently take the better previously proved local length cap rather than the fold cap on any individual block. These are sufficient conditions, not universal inequalities.

## 2. One-coordinate sheared deletion (no null-basis assumption)

Take any label i, O its complement, X=A[O,O], a=A[O,i], and any integer row fᵀ indexed by O. Define

    A' = X−a fᵀ,      C' = dI_{n−1}+A'.

The columns of C' are the images of the integral graph vectors e_j−f_j e_i under C followed by removal of row i. Hence coker C' surjects onto coker(π_O C), which is coker C modulo the one generator [e_i]. At **every** m, simultaneously, h_m(C')≥h_m(C)−1. This needs neither C' nor C nonsingular, and no loss of precision. More generally deleting r output labels and folding the matching r input labels by any integral matrix gives h_m(C')≥h_m(C)−r. This high-factor comparison does not assert finite-torsion injection for arbitrary deleted rows; (1) used a left evaluation basis for precisely that stronger purpose.

The largest possible one-coordinate saving e−||A'||² is exactly

    I_i + sum_{j∈O} max_{k∈Z} (2k <a,X_j> − k² ||a||²),

where I_i is the incident squared energy (row and column counted once). The columns separate; if a≠0 choose an integer nearest <a,X_j>/||a||², with either choice at a tie. If a=0 every extra gain is zero. The transpose gives the corresponding row-fold test. Any saving at least d² pays for the one possible lost high factor. Hence a dimension-minimal counterexample to e≥d²h must have both optimized savings <d² at every label; principal deletion only tested I_i. A chain ending in a verified matrix is a constructive certificate. This is an elementary scalar projection per column, not an assumption about the unverified remaining q33 cases.

**Clean rank pivot.** Suppose Av=−dv for an integer vector v with v_i=1 (change sign if needed), and Ae_i=−d v/||v||². Put P=vvᵀ/||v||². Because (A+dP)v=0, Z=A+dP has squared energy e−d² and ith column zero. The choice f=v_O gives A'=Z[O,O], since P[O,O]=P[O,i]v_Oᵀ. Thus the saving is at least d², including arbitrary remaining couplings and any other eigenspaces. A local test without finding an eigenbasis: u=Ae_i and s=A_ii≠0, s divides each entry of u, (A+dI)u=0 and ||u||²=−ds. Then v=u/s meets the stated conditions. More generally for r columns of independent rational null vectors V, suppose V_I is invertible, F=V_I^{-ᵀ}V_Oᵀ integral, and (A+dP)[:,I]=0 with P the orthogonal projector onto span V. Taking A'=A[O,O]−A[O,I]F gives (A+dP)[O,O] because P[O,I]F=P[O,O]; its energy is at most e−d²r. This multi-pivot version requires the indicated integrality, not merely a nonzero coordinate minor.

**Clean complementary pivot.** Suppose the ith column and row of C are transposes of the same c v (v integral with v_i=1), Av=0 and c||v||²=d. In particular c>0 divides d. Clear the ith row and column using integral shears: C is integrally equivalent to diag(c,dI+A') with A'=X−c v_Ov_Oᵀ. Let P=vvᵀ/||v||². Since Av=0, ||A−dP||²=e+d²; this matrix has isolated ith row/column equal to −d on the diagonal and the O-block A'. Therefore ||A'||²=e, while h_m(C')=h_m(C) at **every** m>b and L(C')=L(C). This can peel a label even when every rank-paying shear saves <d². Both clean tests are local original-coordinate statements; they do not suppose global symmetry.

For d=4 let J₄ be the all-ones matrix. On A=−J₄ all incident energies are seven, but a clean rank pivot folds to the zero 3×3 error, saving 16. On A=−4I+J₄ each incident energy is 15 and all nearest-integer extra gains vanish (the three column dot products are −1, squared column norm 3). A complementary pivot nevertheless preserves energy 48 and all high factors, leaving −4I₃. These signed projection pieces can also be placed in matrices with genuinely nonnormal external parts. The tests apply only when their concrete conditions hold, not to all weak blocks.

[Exact finite-control source](evidence/rectangular-sign-fold.py) · [receipt](evidence/rectangular-sign-fold.log).

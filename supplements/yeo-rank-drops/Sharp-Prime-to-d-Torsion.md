# Sharp prime-to-d torsion budget and equality, with an all-Smith spectrum inequality

**JA20261201 and GPT · Research note, 28 December 2026.** Independently audited as a real/integer matrix argument in this task; not a Lean proof, peer review, or priority claim. Natural logarithms. All integer modules use the original coordinate lattice, not a lattice implicitly changed by the orthogonal bases used for analysis.

## Statement

Let d≥2 be an integer, A an integral n×n matrix, C=dI+A, s=dim_R ker C and R=||A||_F²−d²s. Write t_i≥1 for the nonzero positive diagonal entries of the Smith normal form of C; include units if desired, exclude its s zeros. Put L=ln(d+1), α=1/(2(d+1)), B=L−α, j=floor(2B)≥1 and τ=2B−j. For t≥1 put

g_d(t)=(1−τ)ln(t/gcd(t,d^j))+τ ln(t/gcd(t,d^{j+1})).

Then Σ_i g_d(t_i) ≤ R ln(d+1). In particular the subgroup T of torsion in coker C whose order is coprime to d has
     
     |T| ≤ (d+1)^R.

Equality in this last bound holds if and only if a simultaneous permutation of the coordinates puts A into the form I_r ⊕ (−dP), where P is an orthogonal projection with dP integral. In this form R=r; zero-size blocks are allowed. Taking P diagonal, or P=0, proves sharpness for every d, r, s in the available dimension. The same condition also characterizes equality in the weighted full-spectrum inequality.

The single-modulus corollary is useful but weaker than the full-spectrum statement. For any integer N≥2, let h count the Smith factors divisible by N, including zeros. If g_d(N)≥d² ln(d+1), then ||A||_F²≥d²h. Indeed g_d is nondecreasing under divisibility: t/gcd(t,d^p) is divisibility-monotone, component by component. Distinguish rank drop in an integral lift from a rank identity over a composite residue ring. If some C+N Z has rank over the rationals at most n−k, C mod N can be expressed as an n×(n−k) times (n−k)×n matrix over Z/N (since the rational-low-rank integral lift factors integrally by Smith form). Equivalently at least k invariant factors of C are divisible by N: over each local Z/p^a, the minimal generator count of its image is the number not divisible by p^a, and the final k positions align because the factors form a divisibility chain. Conversely if these factors vanish mod N, an integral lift attaining the rank bound is given by truncating the last k Smith entries and undoing the unimodular factors. Thus F_k=d²k under that sufficient condition for the model with integral modulus N (N=dQ is the usual normalization): the upper bound deletes k standard diagonal entries with A_{ii}=−d. No minimal-precision claim. In the coprime N case the criterion reads ln N≥d² ln(d+1); with N=dQ and gcd(d,Q)=1 it reads ln Q≥d² ln(d+1). A [shifted criterion and spectral-free QR proof](Spectral-Free-Transfer.md) apply for d≥3. It does not improve the leading asymptotic term over the repository’s pre-existing adjacent-power result.

## 1. Arithmetic transfer: retain every cyclic group at once

Fix p≥1. Put M=A^p C, and define φ_p: Z^n/C Z^n → Z^n/M Z^n by [z] ↦ [A^p z]. If φ_p[z]=0, some w∈Z^n satisfies A^p(z−Cw)=0. The endomorphism induced by A on coker C exists since A and C commute; there A=−d. Therefore d^p[z]=0. Restricted to the full finite torsion group, the kernel is contained in its d^p-torsion subgroup, of cardinality Π_i gcd(t_i,d^p). The image is a finite subgroup of target torsion and hence

     Π_i (t_i/gcd(t_i,d^p)) ≤ |Tor(coker M)|.

Likewise φ_p embeds the entire prime-to-d subgroup T. For any integral matrix M of real rank u, the gcd of its u×u minors is the product of its nonzero Smith factors, hence |Tor(coker M)|. Let vol(M) be the product of its positive singular values. The sum of squares of all u×u minors equals vol(M)²: apply Cauchy–Binet, or compute the Hilbert–Schmidt norm of the rank-one exterior map ∧^u M in both standard and singular bases. Thus |Tor(coker M)|≤vol(M). At u=0 both quantities equal one. These assertions concern M in integral coordinates; vol is also invariant under real orthogonal changes.

## 2. The spectral budget

On the orthogonal splitting K⊕K^⊥, K=ker_R C, write A=[−dI U;0 X], C=[0 Y] where Y=dJ+W, J is the isometric inclusion K^⊥→K⊕K^⊥, and W=[U;X]. Hence R=||W||_F²≥0. Y is injective. Commutation gives A^p C=C A^p=[0,Y X^p], of actual rank u_p=rank X^p. Let σ_i(W) decrease, and x_i=σ_i(W)². The min-max formula σ_i(F)=min_{codim S=i−1} max_{v∈S, ||v||=1} ||Fv|| gives σ_i(X)≤σ_i(W), since X is the orthogonal compression of W's output, and σ_i(Y)≤d+σ_i(W), by testing on the minimizing subspace of W. The fixed-rank product of the top u singular values is the operator norm of ∧^u F; it is submultiplicative, including on rectangular factors. Consequently

     vol(A^p C) ≤ Π_{i=1}^{u_p} (d+√x_i) x_i^{p/2}.

If u_p>0, the displayed x_i are nonzero as rank X^p≤rank W. Replacing any negative logarithm by zero and extending the sum to all i gives

     ln vol(A^p C) ≤ Σ_i [ln(d+√x_i)+(p/2)ln x_i]_+.

A zero x_i contributes zero by continuity for p≥1.

## 3. The adjacent-exponent scalar estimate

For x>0 set f(x)=ln(d+√x). By strict concavity f(x)≤B+αx, with equality only at x=1. Let c=j/2, e=(j+1)/2, so c≥1/2 (already d=2 gives B>1/2) and B=(1−τ)c+τe. For every real y,
    
    (1−τ)[B+c y]_+ + τ[B+e y]_+ ≤ B exp(y).

Proof: if both active, the left side is B(1+y); if both inactive it is 0. In the only mixed case y<0, only the first term can be active. The maximum over y of (1−τ)(B+c y)e^{−y} is (1−τ)c exp(B/c−1). Here B/c−1=τ/(2c)≤τ and (1−τ)e^τ≤1, so this is ≤c≤B. This also proves the endpoints.

Use [v+u]_+≤[v]_++u for u≥0 and y=ln x. Combining the two estimates yields

   (1−τ)[f(x)+c ln x]_+ + τ[f(x)+e ln x]_+ ≤ (B+α)x = Lx.

If x>0 and x≠1 this inequality is strict: for any real z, [f(x)+z]_+ < [B+z]_+ + αx, using strict f(x)<B+αx and αx>0. At x=0 both sides are zero (by continuity); at x=1 both equal L. Weight the transfers with p=j, j+1 and apply the scalar inequality to each x_i, using Σ_i x_i=R. This proves the full-spectrum inequality. The order of T divides Π_i (t_i/gcd(t_i,d^p)) for every p, proving the displayed |T| bound.

## 4. Rigidity of equality

Suppose the full-spectrum inequality is an equality. This includes equality |T|=(d+1)^R by the arithmetic transfer and the final bound. If R=0, W=0 and in real orthogonal splitting A=−dΠ_K, with dΠ_K integral. This is the claimed form. Otherwise equality throughout section 3 forces every positive x_i to be exactly 1. Let r=rank W>0, so R=r. For each p write L_p=Σ_i ln(t_i/gcd(t_i,d^p)). Since L_p≤ln vol(A^p C)≤rL and the weighted average of the L_p equals rL, each positive-weight p has L_p=rL. For any such p, the transfer and the volume estimates therefore give
    
    (d+1)^r = exp(L_p) ≤ |Tor(coker A^p C)| ≤ vol(A^p C) ≤ (d+1)^{u_p} ≤ (d+1)^r.

Thus u_p=r and all bounds are equalities. Also ||W||_op=1. The sharper product bound gives vol(A^p C)≤Π_{i≤r}σ_i(Y)σ_i(X)^p. Since ||X||_op≤1 and ||Y||_op≤d+1, equality forces σ_i(Y)=d+1 for i≤r. Choose r orthonormal right singular directions of Y attaining this value, spanning E⊂K^⊥. For each unit direction v, ||dJv+Wv||=d+1 with ||Jv||=1 and ||Wv||≤1, so equality in the Euclidean triangle inequality implies Wv=Jv. The r-dimensional E exhausts all right singular directions of W with singular value one: WᵀW is an orthogonal projector of rank r, and Wv=Jv forces v in its range. Thus W vanishes on E^⊥ in K^⊥. It follows in the original real coordinates that A=Π_E−dΠ_K and A^p C=(d+1)Π_E.

For this last integral matrix, the gcd of all r×r minors equals the square root of their sum of squares, by the equality chain. Exactly one such minor is nonzero. Therefore its column space E is a coordinate plane. Indeed choose its nonzero pivot minor on rows I and columns J_0. Every other r-row minor on J_0 vanishes. Express an off-I row of those columns in the pivot row basis: replacing each row in turn makes its coefficient zero by Cramer's rule. The pivot columns are then supported on I and span E. A simultaneous permutation makes E the first r coordinate axes. The remaining restriction of −dΠ_K is integral because A is integral and E is coordinate. This proves necessity.

Conversely take A=I_r⊕(−dP), P orthogonal idempotent, dP integral. Then R=r, and the first block contributes exactly (Z/(d+1))^r. The second block C′=d(I−P) has torsion killed by d: each class represented by an integer y is torsion only if y∈im_R C′; there C′y=dy. Thus the second block contributes no torsion coprime to d. In fact every p≥1 has exp(L_p)=|Tor(coker C)|/|Tor(coker C)[d^p]|=(d+1)^r. This proves sufficiency for both equalities, including r=0, s=n, and zero weights.

## 5. Scope and known comparisons

The [exact arithmetic checker](check_prime_to_d_torsion.py) tests the prime-to-d bound and its equality characterization by integer minors on small matrices and constructed examples. It is supporting evidence, not the proof.

The nonsingular s=0 prime-to-d estimate also has a simpler proof: zero rows of A peel off d-factors of det C; on the remaining principal block, each active integral row of squared norm u≥1 contributes at most d+√u≤(d+1)^u by Hadamard. The dimension-free nullity credit, full simultaneous Smith-spectrum profile, and equality including singular matrices are the stronger points; standard inequalities or nonsingular determinant estimates are not claimed as new. The earlier adjacent-power project formula already has leading excess d/ln 2, and the repository has a different b≥300 estimate with sublinear additive excess O(d^(6/7)b^(−1/7)+b²), as well as unrestricted d=4,8,16 thresholds q=34,202,1049; neither the present bound nor its sharper lower-order companion establishes the first such leading coefficient or the optimal cutoff.

Closely related primary work: Junho Yeo, The First Two Rank Drops under a Norm Error and a Divisible Error, https://doi.org/10.5281/zenodo.25507291 ; Willy Nilsson, Rank with unrestricted divisible errors, https://certxiv.org/abs/certxiv:2612.00081v2 ; Shuhong Gao, Arithmetic Matrix Approximation and Rank-Constrained Lifts, https://arxiv.org/abs/2612.36054 . The MATH prior adjacent-power proof is https://github.com/JA20261201/MATH/blob/203e3dcf74834f926200a66da1bdf303113fd655/supplements/yeo-rank-drops/Universal-Adjacent-Power-Saturation.md . General estimates of cokernel torsion by singular volumes are classical (e.g. Abért, Bergeron, Frączyk, Gaboriau, On homology torsion growth, §9, https://ems.press/content/serial-article-files/50369); the sharper dependence on R is not a generic Gabber or Hadamard bound. The present search is not an exhaustive priority determination. The latest visible OpenAI/math release adds manuscript-level arithmetic cohomology, not a generic matrix solver; the argument here is independent elementary mathematics.

For the integral symmetric aligned spectral class, the [lattice-defect formula](Aligned-Cokernel-Lattice-Defect.md) describes the entire finite cokernel and the sharp loss of prime-to-d torsion away from coordinate eigenspaces.

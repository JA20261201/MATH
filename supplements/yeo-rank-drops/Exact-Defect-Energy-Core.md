# Exact residual energy and kernel coupling from the defect block

JA20261201 and GPT. Written proof; not peer reviewed.

The [localized quotient](Localized-Integral-Quotient.md) discards a rationally reducing exterior. Its ordinary-coordinate Frobenius energy is **not** the energy in the original Euclidean metric. Nevertheless the **exact excess energy**, and even the original coupling to the real kernel, can be recovered without the exterior or its Smith form. This turns the [one-bit quotient](Toral-Exterior-Smith.md) into a computable exclusion for all completions of a fixed defect, not an unconditional q33 theorem.

## Recover the projection where it matters

Let d be a positive integer, C=dI+A integral, P the orthogonal projection onto ker C, Z=A+dP, and R=||A||²_F−d² dim ker C=||Z||²_F. Suppose all nonzero rows and columns of Z are in D. In D,exterior order write A=[[F,B],[Bᵀ,U]], put G=BBᵀ, M=im_Q G=im_Q B, and define

    K_D = ker(Bᵀ) ∩ ker(dI+F) = ker G ∩ ker(dI+F),
    r = dim M,  g_D = dim K_D.

Let Π_M and Π_K be the ordinary orthogonal projections in the defect space onto M and K_D. Then the following are **exact rational identities**:

    Q := d P_DD = −F Π_M + d Π_K,
    Z_D = F + Q,
    R = ||F||²_F + tr G + d tr(F|M) − d² g_D.                  (1)

In particular different integer matrices with the same F,G and a clean complement have exactly the same R. No exterior dimension, signs, or identification of the column lattice of B enter (1).

Proof. Since ZP=0, its defect-to-exterior block gives (F+Q)B=0, using d P_DO=−B. The projection identity gives G=dQ−Q². Hence the symmetric Q preserves M and M-perp; on M, F=−Q and M is F-invariant. On M-perp=ker G, Q/d is an orthogonal projection. Its range is exactly K_D: for v in ker G, P(v,0)=(Qv/d,0), so Qv=dv iff (v,0) is in ker C, equivalently (dI+F)v=0. This proves the first two identities, also at r=0 or D empty. In the exterior block U is symmetric, U²+dU=−BᵀB, and d P_OO=−U. Consequently ||A||²=||F||²+tr G−d tr U and d² dim ker C=d tr Q−d tr U. Subtract; tr Q=−tr(F|M)+d g_D. All steps use the inherited Euclidean metric, not an orthonormality assumption on an integral quotient basis.

## Recover the exact nonreducing coupling

In the orthogonal splitting ker C ⊕ (ker C)-perp write A=[−dI,V;0,X]. Since PZ has only V as nonzero block there, its squared singular values are the nonzero eigenvalues of the following positive semidefinite rational matrix in the D coordinates:

    J = Z_Dᵀ Q Z_D / d.                                      (2)

Indeed (PZ)ᵀ(PZ)=ZᵀPZ. Thus rank V=rank J, ||V||²=tr J, and ||X||²=R−tr J. All are determined by F,G alone, even when the defect is nonsymmetric. In particular the [q33 near-reducing theorem](Q33-Near-Reducing-Saturation.md) rules out a positive deficit for **all** such exterior completions whenever d=4, R>0, 1000 rank J≤R, and 1000 tr J≤R. If J=0, the previously established reducing-kernel result applies. We import those class theorems, not reprove their interval estimates.

## Convert the one-bit result to a deficit bound

Now assume d=4 and the hypotheses of the whole-minimum-representative one-bit theorem, with charging bound c as there. In addition to F,G, keep the actual integral lattice N=Bℤᴼ. On ℤᴰ ⊕ N compute the localized C̃(x,y)=((4I+F)x+y,Gx−Fy). Write f_j(T) for the number of *finite* Smith valuations ≥j (free factors are not counted). For j≥3,

    16 h_j(C) − ||A||² ≤ 16 min{f_(j−1)(C̃), f_j(C̃)+c} − R,   (3)

where h_j counts both finite high factors and zeros. This follows from 16 h_j−||A||²=16 f_j(C)−R, and the two comparison bounds. At j=35 a nonpositive right side certifies saturation for this candidate. Even without c it suffices that 16 f_34(C̃)≤R. Across several j, the total positive excess of the finite layer counts over the core remains at most c, not a fresh budget at each j. Formula (1) is exact; (3) is one-sided, not a proof that any core with positive right side genuinely lifts to a counterexample.

For an F,G-only finite screen, when B itself has not been specified, enumerate the intermediate lattices

    Gℤᴰ ⊆ N ⊆ M ∩ ℤᴰ,      FN ⊆ N.

Their number is finite: Gℤᴰ has full rank in M, including rank zero. Any true N=Bℤᴼ is on this list since Gx=B(Bᵀx) and FB=−B(dI+U). Some listed lattices can be spurious; exclusion using the maximum of f_34(C̃) over the list is valid, while selecting an individual favorable lattice is not. This gives an exterior-independent finite sufficient test; no uniform efficiency or full q33 result is claimed.

### A two-endpoint alternative to enumeration

Let N₋=Gℤᴰ, N₊=M∩ℤᴰ, and ℓ=v₂([N₊:N₋]); both endpoints are F-invariant. For N₊ this is immediate from integral F and FM⊂M. For N₋, F is symmetric on M, but it need not be symmetric on the full defect: instead use that G=dQ−Q² and F|M=−Q, hence FG=−QG=GFᵀ. Thus FGℤᴰ⊆Gℤᴰ. Denote by a_j,b_j the finite jth Smith layer counts of the quotient formula on N₋,N₊ respectively. For any physically realizable N,

    f_j(C̃_N) ≤ floor((a_j+b_j+ℓ)/2).                         (4)

Indeed for an inclusion of two such lattices the two square endomorphisms are rationally isomorphic. The snake lemma bounds the kernel and cokernel of the induced map of full cokernels by subquotients of the finite lattice quotient. The same bound applies on finite torsion: the rational isomorphism ensures any preimage of a torsion class is torsion. On the 2-primary groups, each direction of the layer-count discrepancy is bounded by the 2-length of the respective kernel or cokernel: image layer counts are no greater than those of either side (subgroup/quotient Smith monotonicity), and the total differences of layer counts against the image are their respective lengths. Thus f_j(C̃_N)−a_j≤v₂([N:N₋]) and f_j(C̃_N)−b_j≤v₂([N₊:N]). Add. If ℓ=0 all finite dyadic layer counts agree exactly at both endpoints and every intermediate N. Combining (4) with j=34 and (3) gives an F,G-only sufficient q33 test, now with just two explicit Smith computations. It need not be as sharp as enumerating N.

[Exact structural test](evidence/cycle76-defect-energy.py) and [receipt](evidence/cycle76-defect-energy.log) compare (1) and (2) with rational nullspaces and the full ambient projection: 245 matrices including 138 with nonzero boundary, 150 nonreducing, and 12 with nonintegral Q. These are regression examples, not an exhaustive search or Lean verification.
The same script also compares the two endpoint Smith forms with an intermediate lattice in 6,048 dyadic layer checks (216 unequal profiles at the checked layer; 95 nonzero intermediate counts at layers ≥34).

## The quotient has exactly |D|−g_D nonzero Smith factors

This rational rank accounting holds for every d above, not just classified exteriors. Set W=im_Q Bᵀ. The active rational subspace S=ℚᴰ⊕W reduces C and is identified with the quotient via (x,z)↦(x,Bz). It also reduces P. On W, the symmetric U has eigenvalues strictly between −d and 0 because U²+dU=−BᵀB is negative definite there. The projection of ker(C|S) to the W coordinates is onto: for z∈W, P(0,z) lies in this kernel and its W component is −Uz/d, an invertible map. The kernel of the coordinate projection is precisely K_D. Thus the nullity of C̃ is r+g_D; subtract from |D|+r to get rank |D|−g_D. In a minimum representative (3) in particular forces every positive q33 deficit to satisfy R<16(|D|−g_D), regardless of the interface rank or exterior size. This bound does not assert that its nonzero factors are all high.

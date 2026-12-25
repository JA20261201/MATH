# A square-matrix correction to the bipartite support bound

JA20261201 and GPT · 25 December 2026 · Written proof, not peer reviewed. This statement concerns square matrices with **the same coordinate labels on domain and range**. It is not a strengthening for arbitrary rectangular threshold spectra. It does not resolve unrestricted q33.

Let A be an integral m by m matrix with no zero rows or columns, d≥2 an integer, D=d², g=dim ker(dI+A), and e the squared Frobenius norm. Then

    2(e−m) ≥ D g.

Here is a slightly more precise inequality. Denote by s the number of singular squares at least D and let κ=(1+1/d)/2. Then

    2(e−m) ≥ D g + [D−1−κ/(1−κ)] · (s−g).

The coefficient in square brackets is nonnegative for d≥2: (d²−1)(d−1)≥d+1 is equivalent to (d−1)²≥1. And s≥g, by min–max on the genuine eigenspace of A at −d.

## 1. A unit of slack on every non-star high component

Use the bipartite incidence decomposition into separate row and column vertices and its rectangular blocks indexed by i. Let v_i count the vertices, e_i the energy and s_i the number of singular values at least d. Define

    γ_i=e_i+1−v_i,  δ_i=2e_i−v_i−(D−1)s_i.

All γ_i≥0. If s_i=0 then δ_i=(e_i−1)+γ_i≥0. If s_i>0, the exact decomposition is δ_i=(s_i−1)+(e_i−D s_i)+γ_i. It follows that δ_i≥s_i−1; equality forces both e_i=Ds_i and γ_i=0. The latter says the support is a tree and every entry has modulus one, since connectivity requires at least v_i−1 edges. The former forces all nonzero singular values to be exactly d, with rank s_i. On a tree we can multiply rows and columns by signs to make every nonzero entry positive: propagate signs from one root, no cycle obstructs consistency. For this sign-adjusted block the connected bipartite symmetric adjacency has simple largest eigenvalue by Perron–Frobenius. The positive eigenvalues of that adjacency are exactly the positive singular values, with multiplicity. Thus s_i=1. A rank-one matrix with no zero row or column has complete bipartite support, and a complete bipartite tree is a star. Its energy forces exactly D unit edges. Conversely any such signed star has s_i=1 and δ_i=0.

Call just those high components good; all other high components are bad. By the **integrality** of δ_i, every bad high component satisfies δ_i≥s_i. Let s_B be their combined number of high singular values and let s_G be the number of good components. Thus s=s_B+s_G and δ=Σδ_i≥s_B.

## 2. Eigenspace information that a rectangular count discards

Inside the g-dimensional eigenspace K impose orthogonality to every right singular vector with singular value ≥d on bad high components (extend the vectors by zero to the original column coordinates). This costs at most s_B dimensions; call the resulting space K'. Any x in K' satisfies ||Ax||=d||x|| because Ax=−dx. On the orthogonal complement just imposed, all singular values are at most d; the only ones equal to d come from the good stars. Expand x in a complete right singular basis. Equality of norms forces it entirely into the right high directions of these stars.

Write V and U for the matrices whose columns are the right and corresponding left unit singular vectors of the good stars, in the *original common* m coordinates, with A V=d U. Each list of columns separately is orthonormal (disjoint supports on each side). For a good star one singular vector is a coordinate unit vector; the other has D entries of modulus 1/d on distinct coordinates. Thus |(VᵀU)_ii|≤1/d, irrespective of how the original row and column indices overlap. Cross entries are not asserted small. Every x∈K' is V a and U a=−V a, so a is a −1 eigenvector of M=VᵀU. This real contraction has all eigenvalues of modulus at most 1 and trace at least −s_G/d. If k is its −1 geometric multiplicity, counting algebraic eigenvalues and taking real parts gives tr M≤−k+(s_G−k)=s_G−2k (also if defective). Consequently k≤κs_G. This works with empty star list as well. We have proved

    g ≤ s_B + κs_G = κs + (1−κ)s_B ≤ κs+(1−κ)δ.

Rearrange this last bound and use 2(e−m)=(D−1)s+δ. This proves both stated comparisons.

## 3. Transfer to the original weak component

For singular diagonal strong blocks every row/column is active; if of order one the only singular case is A_ii=−d. Thus each such block of order m_i, energy e_i and geometric nullity g_i pays e_i−m_i≥Dg_i/2. Other diagonal strong blocks are weakly connected so e_i−m_i+1≥0, including isolated zero singletons. Cross-block entries in a connected condensation cost at least the number of diagonal blocks minus one. Triangularity gives Σg_i≥g. Hence for every singular weak component,

    p=e−m+1 ≥ (# singular diagonal strong blocks) + (D/2) Σ_singular g_i ≥ 1+Dg/2.

This bound uses the integer spectral count, the bipartite positivity slack and the **square eigenspace** alignment; it is not a bound on w=e−rank A. Its q33 consequence follows by substituting it into the companion half-and-half cofactor calculation, and its fractional-precision applications require a positive p coefficient. A rectangular star at the threshold alone does not contradict this strengthened square-eigenspace bound.

## 4. Stronger alignment bound by the labelled star equations

There is a second proof of the square-matrix correction, giving the sharper nonnegative excess coefficient D−2. In the preceding notation, the equation Va+Ua=0 has at most two nonzero terms in any original coordinate, because the v_i supports are disjoint and the u_i supports are disjoint. If the terms use distinct indices, their coefficients are linked by a fixed nonzero ratio; if only one term occurs, its coefficient must be zero. Equations involving the same index are either identically zero or force that coefficient to zero. Form the undirected graph on good-star indices given by the distinct-index links. In a connected component all coefficients are determined by one, and can be forced to zero by an incompatible relation. A singleton component is forced to zero: its two supports have distinct sizes (one and D>1), so at least one coordinate is present on only one side, and that coordinate cannot link to a distinct index in a singleton. Thus the solution space has dimension at most s_G/2, including the case of an empty set of good stars.

In particular g≤s_B+s_G/2=(s+s_B)/2, and δ≥s_B≥2g−s. Consequently

    2(e−m) ≥ Dg + (D−2)(s−g).

The trace proof in §2 is useful independently of this labelled-support argument; either proves the full coefficient D. The stronger excess term can be summed over the singular strong blocks when transferring to weak components. There is no extra energy charged to a star merely because it has many vertices.

## 5. Half-and-half cofactor interpolation at q33

Use d=4, q=33, α=log₄(5/4), S=f(16)>13.23645 from the [five-factor Gram result](Five-Factor-Gram-Resultant.md), w=e−rank(A)≥Sg, and p=e−m+1≥1+8g. For a mixed weak component h>g>0, H=h−g, the two prior [omitted-row cofactor bounds](Multiple-Omitted-Rows-Cofactor.md) give by averaging with weights one half each

    e ≥ 17H + (g−1)/2 + (1/2−α)p + w/2 + 4αg.

Notice that this choice of averaging weights, unlike the earlier cancellation of p, has slope 17, exactly matching the nonsingular comparison. Substituting the two new lower bounds gives

    e ≥ 17h − βg − α,
    β = 12.5 + 4α − S/2 < 6.526.

With the exact enclosures in [the companion rational script](evidence/square-star-gram-exact.py), β+α/38 < 6.53. Thus for each g≥38 the right side is strictly greater than 17h−6.53g. For 1≤g≤37, replace w by the integer lower bound ceil(Sg) (computed with a certified lower endpoint) and p by 1+8g; since e and 17h are integers, round the resulting upper bound on their difference down. All 37 rational comparisons strictly prove e>17h−6.53g. This is an all-dimensional bound: no finite search over matrices is used. The simpler coefficient D−1=15 from §1 and the transfer of §3, even with the old Gram surplus S>13, already yielded the unconditional seven-to-one exclusion; the present coefficient and scalar certificate improve it.

Sum the inequalities across weak components. Each nonsingular component satisfies e≥17h by Yeo; each purely singular high component h=g>0 pays e≥16g>17h−6.53g. Hence for any integral error matrix, with h counting all 4·2^33-divisible Smith slots including the zeros and g its actual zero-kernel dimension,

**If h≥(653/100)g and h>0, then E>16h.**

For g>0 the summed bound is strict; for g=0 the nonsingular comparison suffices. No coordinate-overlap bound, rank cap, algebraic simplicity or symmetry is needed. Thus the unrestricted q33 case remaining with E≤16h is in h/g<6.53; the q33 conjecture itself remains open, and the ideal q32 remains open.

## 6. New exact fractional-precision path endpoints for every drop count

In the notation of [fractional cofactor interpolation](Fractional-Cofactor-Interpolation.md), for a dyadic base d=2^b and q not divisible by b, put t=ceil(q/b), δ=q/b−t+1 so 0<δ<1−α, since bα=log₂(1+1/d)<1 and the noninteger dyadic fraction has 1−δ≥1/b. The prior interpolation with weights 1−δ,δ gives

    e ≥ t(h−g) + (1−δ)(g−1) + (1−δ−α)p + δw + αdg.

By the square support theorem and five-factor Gram result,

    e ≥ th − α + g[(1−δ)+(1−δ−α)D/2+δ S(D)+αd−t].

If t≤D and

    q/b ≤ (1−δ−α)D/2 + δ S(D) + αd,

then e≥th−α >th−1 and the integer energy obeys e≥th. Nonsingular and pure singular components pay th separately. In the original Yeo energy notation this proves F_k≥tk for all n≥k; disjoint paths give equality whenever n≥(t+1)k. The new support coefficient strengthens the entire noninteger branch, replacing the previous S(D) in the support term by D; it does not enter the negative-coefficient integer branch.

Examples of improved sufficient cutoffs (compared with the previously published unrounded three-factor Gram, refined integer and fractional cofactor estimates, not a literature priority claim):

| d | q | t | sufficient n for equality |
|---:|---:|---:|---:|
| 8 | 118 | 40 | 41k |
| 16 | 625 | 157 | 158k |
| 32 | 3552 | 711 | 712k |
| 64 | 18369 | 3062 | 3063k |
| 128 | 65437 | 9349 | 9350k |
| 256 | 294721 | 36841 | 36842k |

The [exact checker](evidence/square-star-gram-exact.py) compares all residues b=2,…,12 and finds 66 improved residue cutoffs, including the separately improved integer branch from the new Gram function. [Native receipt](evidence/square-star-gram-exact.log). For the integer branch at higher bases and the growing improvement, see the [five-factor Gram note](Five-Factor-Gram-Resultant.md).

Independent AI mathematical reviews checked the bipartite and square-label proofs, both treatments of good stars, the transfer, the Smith interpolation and the scalar comparisons. This is not a claim of human peer review or end-to-end Lean verification.

The [finite support-count module](../../lean/StarSupportCounts.lean) proves the conditional integer per-piece bounds, summation over finite lists, combination with given half-star or trace inequalities, and the sharper arithmetic excess. It has nine theorem axiom reports with exactly standard axioms, and [actual compiler/kernel replay](evidence/star-support-lean-replay.log) under Lean 4.37.1. The inputs concerning graph connectivity, Perron-Frobenius, singular-value counts, eigenspaces, Smith factors and the analytic constants are not formalized by this module.

A sharp example for the excess coefficient, not a q33 extremizer: take the negative adjacency matrix of the undirected star with D=d² leaves, on the common D+1 labels. The two oppositely oriented bipartite good stars give e=2D, m=D+1, g=1, s=2. Both sides of the stronger inequality in §4 equal 2D−2. [Exact rational inertia test](evidence/square-star-matrix-exact.py) and [receipt](evidence/square-star-matrix-exact.log) verify this for d=2,3,4 along with 68 active square test matrices; the script also checks the K5 doubled circulation counts from the cographic companion. No completeness claim for these tests.

**Later strengthening.** [Round 70 comparison](Entropy-Norm-Q33-Comparison.md) gives the stronger unrestricted 4.914g ratio, [quarter support](Quarter-Unit-Square-Support.md) and [linear-in-base support](Linear-High-Base-Square-Support.md) strengthen the active-square coefficient, and [path ranges](Projection-Entropy-Path-Ranges.md) enlarge the original all-k results.

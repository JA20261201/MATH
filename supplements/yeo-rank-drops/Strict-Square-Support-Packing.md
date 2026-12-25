# A strict square-support surplus from packing and singular-vector alignment

JA20261201 and GPT · 25 December 2026 · Written proof, not peer reviewed.

**Statement.** Suppose that an integral real square matrix A of order m has no zero row or column, d is an integer at least 4, D=d², e=||A||²_F and g=dim ker(A+dI). Then

    2(e−m) ≥ (D+c)g,     c=1/(D+3).

In particular the constant is 16+1/19 for d=4. The result concerns geometric eigenspace dimension; it is not a statement about algebraic multiplicity.

## 1. Weighted support and a tree packing

Use distinct row and column copies of the index set; the support is a simple bipartite graph with nonzero signed integer edge weights. In a connected component let v be the number of vertices, E the sum of squared weights, s the number of singular values at least d, η=E−Ds, and τ=E+1−v. Both η,τ are nonnegative integers; τ is the ordinary cycle rank plus the sum of (weight²−1) over all edges. Write

    δ=2E−v−(D−1)s = s−1+η+τ.

The symmetric adjacency eigenvalues are the positive and negative singular values and possible zeros. On a tree signs can be switched away. Call a connected vertex subtree heavy if its adjacency spectral radius is at least d. Its energy is at least D by the squared-singular-value trace. For a family of connected subtrees of a finite rooted tree, its minimum vertex hitting number equals its maximum vertex-disjoint packing size: take a subtree with deepest highest vertex x. Every intersecting subtree contains x since its highest vertex is an ancestor of (or equal to) x. Choose x and the indicated subtree, discard all subtrees hit by x, and iterate. Deleting a hitting set for all heavy subtrees leaves only components of radius <d. Principal interlacing therefore gives a packing of at least s disjoint heavy subtrees. The same argument applies componentwise to a forest.

Hence a connected tree with s≥1 has E≥Ds+s−1: reconnecting the disjoint subtrees takes at least s−1 additional edges of energy ≥1. If s≥2, this is strict. Indeed at equality, exactly s disjoint connected energy-D subtrees span the vertices, linked in a tree by s−1 unit bridges. Each subtree has rank-one biadjacency (its entire energy lies at singular value d), in particular it is a weighted star. More generally only its simple positive Perron eigenvalue is needed. For two adjacent subtrees H,K left linked by a unit edge uv, there is no eigenvalue d: evaluating the bridge determinant at d gives
p_H(d)p_K(d)−p_{H−u}(d)p_{K−v}(d)<0 since a proper principal deletion of a connected positive Perron block has strictly smaller radius. The bridge contributes at most one positive direction to H⊕K, so the pair has at most one eigenvalue >d. Root the quotient tree toward this adjacent pair; delete in each other subtree the endpoint of its parent bridge belonging to that subtree. Only the pair remains connected across subtrees, and all surviving fragments of other subtrees have radius <d. Interlacing would give at most 1+(s−2)=s−1 eigenvalues ≥d, a contradiction.

On any connected component (cycles allowed), deleting one vertex on each non-tree edge of a spanning tree gives a forest, deleting at most τ vertices. The residual forest has at least s−τ eigenvalues ≥d and correspondingly many disjoint heavy subtrees by interlacing and packing. Reconnecting those subtrees in the original connected graph gives E≥D(s−τ)+(s−τ)−1 if s−τ≥1; for s≤τ the resulting bound below holds trivially:

    η+(D+1)τ ≥ s−1.                                          (1)

The graph arguments do not assume the rectangular components have identical row and column labels.

## 2. The only cheap high components

If s>0, then δ≥s−1. Equality forces η=τ=0: the component is a signed unit tree with E=Ds. Tree packing forces s=1 and hence the tree is a unit D-edge star. Call it good.

If δ=s then η+τ=1, so all weights have magnitude 1 (any non-unit contributes ≥3 to τ).
* For τ=0, η=1 the component is a tree with E=Ds+1; strict tree packing if s≥2 shows s=1. It is a star with D+1 edges or a broom (a D-edge star with one arm subdivided). To see this set N=D+1≥17, let λ be the largest squared singular value, and z=N−λ≤1. The number of unordered disjoint edge pairs equals the second elementary symmetric sum of squared singular values: squared 2-by-2 minors count the matchings, since a tree contains no four-cycle. It is thus at most (N−z)z+z²/2≤N−1/2, and as an integer at most N−1. If maximum degree ≤N−2, the quantities degree−1 sum to N−1 and are bounded by N−3. The number of intersecting pairs, a convex sum of binomial(degree,2), is maximized by concentrating these quantities at N−3 and 2. Thus there are at least 2(N−3)>N−1 disjoint edge pairs, impossible. Degrees N and N−1 give exactly the two listed shapes. Both satisfy the threshold (for the broom the Gram matrix on its two nonzero rows is, up to signs, [[D,1],[1,1]], whose largest eigenvalue exceeds D).
* For τ=1, η=0 the component is unicyclic and all nonzero singular values equal d. Its biadjacency B satisfies BBᵀB=D B. On an edge uv this gives deg(u)+deg(v)−1 plus the sum of sign products around the four-cycles through uv equal to D: this counts length-three walks with endpoints u,v. If there is no four-cycle, connectedness makes degrees constant on each side. Each side has degree at least two on the cycle, hence everywhere; a connected unicyclic graph then has every degree two, forcing D=3, impossible. Thus the unique cycle is a four-cycle. Each leaf parent has degree D; if the parent is off cycle all its neighbors must have degree one, impossible. Consequently all off-cycle vertices are leaves. The cycle degrees are 2 or D. Around each cycle edge their sum is D+1 minus the sign product. For D≥16 only the negative sign product is possible, with alternating D and 2 degrees. The two opposite hubs have D−2 private leaves each and share the other two cycle vertices. Their rows (or columns) have squared norm D and are orthogonal by the negative sign product, so this gives exactly two large singular directions.

Call these δ=s components cheap and every other high component costly (δ≥s+1).

## 3. Charging middling directions

In each component count t squared singular values strictly between D/2 and D. Good and cheap components have none (on the broom the second squared singular value is <1; the remainder are zero). In any component η≥(D/2)t. In each costly component set L=δ−s≥1. When η=0, all nonzero singular values equal d. The matrix M=dI−Adj is positive semidefinite with kernel dimension s. Choose a spanning tree of the connected support. For each of the r non-tree edges, add a rank-one positive semidefinite matrix supported on its two endpoints, choosing its two coefficients to cancel the off-diagonal edge (for a real nonzero x choose coefficients 1 and −x to cancel x). The resulting positive semidefinite M' has a tree graph and nullity at most one: switch its tree off-diagonals negative, then a sufficiently large scalar multiple of I minus the switched matrix is nonnegative irreducible, so its largest eigenvalue is simple. Because only r rank-one additions were made, s≤r+1≤τ+1=L+2. In particular s≤(D+3)L.

When η≥1, (1) gives s≤(D+1)L+D+2−Dη≤(D+1)L+2≤(D+3)L. Set c=1/(D+3), b=4. Thus L≥cs for t=0; when t≥1, also L≥η−1≥Dt/2−1. Consequently

    (D+3)L−s ≥ 2L−D−2+Dη ≥ (D+2)Dt/2−D−4 ≥ (D²/2−4)t ≥ 4(D+3)t,

using D≥16. In either case L≥cs+bt. A no-high component has δ=E+τ−1≥0 and, for t≥1, δ≥Dt/2−1≥bt. Sum using s now denoting total high count, u the number of costly high directions and n=s−u the good and cheap ones, t the total middling ones, j the number of good directions. Since total component vertex count is 2m, we have

    2(e−m)=(D−1)s+Σδ ≥ Ds+cu+bt−j.                         (2)

## 4. The alignment debit

Take H inside ker(A+dI) by imposing orthogonality to the right singular vectors in all costly high and middling directions; its dimension is ≥g−u−t. Choose singular pairs (v_i,u_i) of the good and cheap blocks with Av_i=σ_i u_i, Aᵀu_i=σ_i v_i. Each family of left or right vectors separately is orthonormal. All bounds below refer to their original square labels, with no assumption on how row and column supports overlap. In these n directions d≤σ_i≤sqrt(D+1). Every pair can be chosen with |⟨u_i,v_i⟩|≤µ=(1+1/(D−1))²/d: in a star or the four-cycle block choose a singleton on the hub side and a uniform-magnitude vector on the other side, giving at most 1/d. For a broom the top vector on the two-vertex side has magnitudes a,b with b/a=1/(λ−1)≤1/(D−1). The opposite vector has sup norm at most (a+b)/d, so their dot product is at most (a+b)²/d≤µ. This argument works for arbitrary edge signs and transposes.

For x∈H, ||Ax||²=D||x||²; all remaining directions outside the n selected have singular square ≤D/2. Therefore
Σ_i|⟨v_i,x⟩|² ≥ D/(D+2)||x||².
Moreover ⟨u_i,x⟩=−σ_i/d ⟨v_i,x⟩ by Aᵀu_i=σ_i v_i and Ax=−dx. For an orthonormal basis of H, sum the projections of u_i−v_i onto that basis and apply Bessel:
4D/(D+2) dim H ≤ Σ_i ||u_i−v_i||² ≤2(1+µ)n.
It follows that g≤u+t+θn, θ=(1+µ)(D+2)/(2D), whereas g≤s by the singular-value min-max principle on ker(A+dI). At d≥4 all factors in θ decrease: θ≤θ(4)=2601/3600 < 3/4 (equivalently θ(4)=(1+64/225)9/16=2601/3600). In particular 4(1−θ)≥1+c, with margin, as c≤1/19. Now use j≤n, b≥4 and D+c≥4 and subtract (D+c)g in (2):
    2(e−m)−(D+c)g ≥ (D+c)(s−g)+bt−(1+c)n
                         ≥ [4(1−θ)−(1+c)]n ≥ 0.
This proves the claim for arbitrary integer data in the stated scope.

## 5. Consequences and check boundaries

Strongly connected singular diagonal blocks of A+dI in the weak-support transfer have active rows and columns; apply the new square bound there. Connectedness of the condensation supplies one cross-edge cost per extra diagonal block and geometric nullity is at most the sum of diagonal nullities. The weak-component bound for p=E−m+1 is therefore p≥1+(D+c)g/2. It should be used alongside, not in place of, the [earlier stronger excess term](Square-Star-Surplus.md) when s−g is large. At D=16 it gains 1/38 per unit g in p. This result does not solve unrestricted q33. This is a mathematical proof, not a claim of Lean verification of graph packing or singular-value arguments.

The stronger [polar alignment theorem](Polar-Alignment-Square-Support.md) improves this coefficient to a base-independent 7/40. [Exact tree census](evidence/strict-square-tree-census.cpp) and [receipt](evidence/strict-square-tree-census.log) independently verify the near-star shapes at d=2,3,4 over finite unlabelled tree sets, not the general classification. [JointSupportCounts](../../lean/JointSupportCounts.lean) proves conditional integer counting and alignment implications (not the graph/spectral claims).

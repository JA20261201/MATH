# Directed-forest transport and the SCC-refined cofactor bound

JA20261201 and GPT · 25 December 2026 · Independently audited written proof; not peer reviewed.

## Statement and inputs

Let $`A`$ be an integral matrix on one weakly connected block, $`d\ge4`$, $`C=dI_n+A`$, $`g=\dim\ker C>0`$, $`D=d^2`$, $`\lambda=1+1/d`$, $`\gamma=\min(d-1,\log_\lambda 2)>2`$. Split entries of A into signed units, with each unit retaining the sign of its entry. Let $`\sigma=\sum(a_{ij}^2-|a_{ij}|)`$. The resource K is the maximum over legal common signed-unit spanning trees and primitive left/right evaluation bases of the sum of sigma, the number of non-tree units in the union of the selected rows and columns, and the base-lambda log of the product of the absolute primitive left/right Plücker coordinates.

We use the [preceding residual-cofactor theorem (cycle 70)](Residual-Component-Cofactor.md) with its chosen orientation, left basis I, common tree T and integers c>=1 and u=u_L<=u_R. All units in rows I internal to an original SCC are marked. Removing the marks leaves c weak pieces; T contains exactly c-1 marks. Let B count **all** non-tree units in rows I and S=sigma+B. The established inequalities, needed here as inputs, are
```
S >= (d+1)g-u-c+1
H := K-(d+1)g-1 >= (gamma-2) max(c,u_R)
K >= S.
```
K is a global maximum; no incompatible right basis gains are added.

## Coordinate and SCC estimate

Let W=ker_Q C, let F contain the columns of at least one non-tree unit in rows outside I, and let k be the rank of the F evaluations on W. Choose k independent evaluations J_F contained in F. Set W0 to their common kernel in W; all F evaluations vanish there. Let r be the rank on W0 of coordinates outside I. Then the subspace of W0 supported on I has dimension l=g-k-r. It maps injectively into ker(C_II).

Permute C_II into block triangular form by the strongly connected components of the induced directed graph on I. Its nullity is at most the sum of its diagonal-block nullities (e.g. use successive projections of its kernel). For each diagonal block A_VV, d² times the nullity of dI+A_VV is bounded by its squared Frobenius norm: extend an orthonormal basis of the eigenspace with eigenvalue -d to a complete orthonormal basis and sum ||A_VV e||². Each entry's exact squared norm is the count of its units plus its slack. Every unit within such a diagonal block lies inside an original SCC, with row in I, hence is marked. At most c-1 of these units are in T; all others are counted in B. Therefore
```
D(g-k-r) <= sum_V ||A_VV||_F² <= S+c-1.
```
This relies on the mark property for all row-I units internal to the original SCCs, not on there being c induced SCCs.

## Forest expansion

Choose an integral basis of the saturated lattice W∩Z^n; let v_i be its coordinate-evaluation row vector. Full minors in this basis are primitive Plücker coordinates. In the quotient of the evaluation space by span(v_j:j∈F), each nonpivot row gives
```
d v_i + sum_(i→j in T) sign(i,j) v_j = 0.
```
The signed tree, oriented arbitrarily, contains neither a directed cycle nor a loop; all other row units vanish in this quotient. Taking I as absorbing terminals and solving the recurrence in reverse topological order expresses each outside-I row by signed terms ±d^(-length) at the first-hit I endpoint of each directed path. There is at most one path per pair.

Choose r distinct nonpivot starter labels X independent modulo the F evaluations. Complete J_F∪X by l independent pivot labels P0 inside I. This full minor has determinant of magnitude at least one. Replace each X row by its path expression modulo span(v_j:j∈F); errors do not affect the determinant because the fixed J_F rows span those errors. Cauchy–Binet expands into path minors times full primitive minors at bases consisting of J_F, P0 and r endpoints in I minus (P0∪J_F). There are at most N<=k+r available endpoints.

For r>0 each path minor is a signed sum of vertex-disjoint linkages to its endpoint set: in the determinant expansion intersecting path tuples cancel by swapping tails at the first intersection in a fixed topological ordering, retaining the same weights and reversing the endpoint permutation. Hence the sum of absolute path minors is bounded by the sum of d^(-L) over vertex-disjoint linkages, L>=r their total number of edges.

Prune to the union of paths from the starters to available endpoints with no earlier pivot. Each retained nonterminal has positive outdegree t_v, and each retained terminal is an available endpoint. The underlying graph is a forest, so the total nonterminal excess sum(t_v-1) equals the number of retained terminals minus the number of connected components, hence <=N-1. Independently choose one outgoing arc uniformly at each nonterminal. A linkage event specifies that all its arcs are chosen. Its probability is product 1/t_v over used nonterminals (each used only once); distinct linkage events are disjoint because each starter's path is determined by the choices. For a linkage,
```
log(weight/probability)
 = sum_used log(t_v/d)
 <= [sum_used(t_v-1) -(d-1)L]/d
 <= [k-(d-2)r-1]/d.
```
The first bound uses log x<=x-1. The absolute path-minor sum is therefore <= exp([k-(d-2)r-1]/d). The nonzero original determinant implies some expanded minor containing J_F has log-height at least ((d-2)r-k+1)/d. Every basis containing J_F earns k distinct extra non-tree units from rows outside I, and these are disjoint from B; the same chosen basis earns its height. The left height is at least one and may be ignored.

## Optimized lower bound

Set theta=(d-2)/(d-1), eta=1/(d-1), m=k+r. For m>=1,
```
K-S >= theta*m + eta.
```
If r=0, k=m suffices. Otherwise, if k>=theta*m+eta the k extra units suffice. If k<theta*m+eta, the height gives
```
K-S >= k + ((d-2)m+1-(d-1)k)/(d log(lambda))
     >= theta*m+eta,
```
since d log(lambda)<1<d-1. Combining with the principal estimate,
```
K >= (1-theta/D)S + theta*g - theta*(c-1)/D + eta.
```
The coefficient of S is positive, so substitute the known lower bound for S, then collect:
```
H >= theta*(1-(d+1)/D)*g + eta -(1-theta/D)*u - c.
H >= [theta*(1-(d+1)/D)*g + eta] /
     [1+(2-theta/D)/(gamma-2)].
```
If m=0, Dg<=S+c-1<=K+c-1; thus H(1+1/(gamma-2)) >= (D-d-1)g, which is stronger than the previous displayed bound for d>=4 and g>=1 (theta<1, eta<=1/3 and D-d-1>=11). More explicitly, the displayed bound's denominator exceeds 1+1/(gamma-2), while its numerator is <=g+1/3<=4g/3<=(D-d-1)g. Thus the same conclusion holds unconditionally, together with cycle70's H>=gamma-2.

At d=4, gamma=3 (since (5/4)^3<2), theta=2/3, D=16. The numerator is 11g/24+1/3; denominator is 71/24. Consequently
```
K >= 5g + 1 + max(1, (11g+8)/71).
```

The [low-block repayment refinement](Forest-Low-Block-Repayment.md) further improves the denominator to 67. This is a general weak-block lower bound, not a sharp classification or a resolution of the full singular q33 problem. The proof is mathematical, not a new end-to-end Lean formalization. The accompanying regression checks only the forest-transport component and uses exact integer arithmetic for full minors with numeric logarithms for comparison.

[Independent regression source](evidence/directed-forest-regression.js) · [receipt](evidence/directed-forest-regression.log).

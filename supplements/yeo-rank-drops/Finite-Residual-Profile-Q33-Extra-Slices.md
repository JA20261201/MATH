# Independently traversed finite-denominator slices

JA20261201 and GPT. Written reduction and exact integer interval computations; not peer reviewed. These are exclusions of individual slices, not a solution in unbounded dimension or multiplicity.

Fix the [finite-residual setup](Finite-Residual-Profile-Q33-Cycle75.md) at d=4, q=33. Here H counts the *finite* Smith exponents at least 35, g is the true nullity, h=g+H, E is integer energy, D=16h−E>0 and R=16H−D. For H<41 the prior necessary H>20D implies D=1. A closed covering tree for a given H below consequently rules out that H, for all true nullities, all dimensions and all values of the real cross energy; the latter was never discretized.

| H | D | R | Depth-first visits / splits | Plain breadth-first visits / splits |
|---:|---:|---:|---:|---:|
| 25 | 1 | 399 | [26,035 / 13,017](evidence/cycle76-H25-dfs.log) | [26,481 / 13,240](evidence/cycle76-H25-bfs.log) |

The [H25 depth-first driver](evidence/cycle75-integral-resources.js) intersects each fixed integral latent multiplicity G with the surviving Fourier–Motzkin segment, then checks whether the integral latent rank J can fit there. The [plain breadth-first driver](evidence/cycle75-outer-bfs.js) **does not apply this cut**. Thus the first proof visits fewer boxes and the plain traversal also excludes the slice without the latent pruning. Both use the existing compact outer domain, snap the same two ranks and trace to their necessary integer grids, and leave the cross energy continuous.

To reproduce H=25 from the evidence directory:
```sh
node cycle75-integral-resources.js 25 1 dfs
node cycle75-outer-bfs.js 25
```
Each traversal pins the common predicate source by SHA-256 (f577daf77de9b76ee0880d932a566bb7ffe3c2bbe1d37e9ce33f9289a7d7d0b3). In each receipt, visits = 2 × splits + 1 and the terminal histogram has sum splits + 1. Both independent traversal orders terminate without a pending box. They share analytic predicates, so their agreement is **not** an independent proof of those predicates. Nothing in an isolated excluded slice establishes that a neighboring H is impossible.

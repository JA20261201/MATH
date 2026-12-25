# Retain every nontrivial low mode: the quarter-unit surplus

JA20261201 and GPT · 25 December 2026 · Independently reviewed written proof; not peer reviewed.

Let A be an active, square integral matrix, d≥4 integral, D=d², e=||A||²_F and g=dim ker(A+dI). With the support classification and embedded polar trace estimate (T1)–(T2) in the [classification](Strict-Square-Support-Packing.md) and [embedded trace note](Polar-Alignment-Square-Support.md), one obtains the following uniform strengthening:

    2(e−m) ≥ (D+1/4)g.

This section replaces the coarse middling cutoff of the 7/40 proof. There is no imposed upper bound on singular values of the arbitrary blocks.

## Alignment weights without a middling cutoff

Partition the costly components (L=η+τ−1≥1) by the ordinary support graph, into trees and those having a cycle. Weighted trees can have τ>0; the tree packing result uses their actual graph, not the condition τ=0. Take the subspace H of ker(A+dI) orthogonal to any chosen set of costly high right vectors (this costs at most their number in dimension). All remaining singular directions with σ>1 are retained, not only those with σ≥d. Since ||Ax||²=D||x||² on H and all other non-discarded singular squares are ≤1, the same Bessel calculation as (T3) proves

    dim H ≤ Σ_ret a(σ_i)||u_i−v_i||²,
    a(σ)=(σ²−1)/[(D−1)(1+σ/d)²].

For a high direction (σ≥d),
    4a(σ)−1 ≤ [(D+1)/(2D(D−1))] · (σ²−D) ≤ (4/45)(σ²−D).
Indeed the ratio of 4a−1 to σ²−D, with R=σ/d, simplifies to
[(3D+1)R+D+3]/[D(D−1)(R+1)³], decreasing for R≥1. For low directions (1<σ<d),
    4a(σ) ≤ (4/45)σ²;     if σ²≤2, then 4a(σ) ≤ (3/40)σ².
For fixed σ>1 the ratio decreases with d because its denominator includes (1−1/d²)(d+σ)². At d=4 the ratio is (4/15)(1−1/σ²)/(1+σ/4)²; its derivative has the sign of −(σ³−2σ−4), so the maximum occurs at σ=2, yielding 4/45. Below sqrt(2), the ratio is at most its value 2/[15(1+sqrt(2)/4)²]<3/40.

Consequently one costly block with all its high directions retained contributes at most
    (25/32)s+(23/48)η+τ/8+(4/45)η.
This uses (T2) on the high leading terms (1/4)||u_i−v_i||²; the total high excess energy plus the total low energy is exactly η, and ||u_i−v_i||²≤4. If all its high directions were discarded instead, count their dimension as s and its retained low contribution is at most (4/45)η, or (3/40)η when η≤2 since then every low singular square is ≤2. Good directions still cost at most 5/8 each (σ=d); cheap at most θ=2601/3600 as in the companion since z=D−1≥D/2. A no-high block has total alignment contribution at most (8/45)δ: at E=1 there are no retained modes; otherwise δ=E+τ−1≥E/2.

## Ledger

Write S=g+(S−g) for the total number of high singular directions, with S−g≥0 by min-max. Use two bounds on S−g: in the first discard every costly high vector; in the second discard just the high vectors of the costly *trees*. Keep all low directions >1 in both bounds. Multiply the first by 46/21 and the second by 8/7; their weights sum to λ=10/3. In writing W=2(e−m)=DS−j+Σ_cost L+Σ_no-high δ, j is the number of good directions. Since λ≤D+1/4, it suffices to show this ledger covers (1+1/4) for every good direction and 1/4 for every other high direction. More explicitly the ledger on the left of this comparison is λ(S−g)+Σ_cost L+Σ_no-high δ.

* On good blocks the dimension credit is λ(1−5/8)=5/4. On cheap blocks λ(1−θ)>1/4.
* On a costly cyclic block the dimension credit from retaining the highs is (8/7)(1−25/32)s=s/4. Its accompanying debit is no more than aη+bτ, with a=8/27+(8/7)(23/48), b=(8/7)(1/8). Here τ≥1, η≤L and L≥1; because a≥b, aη+bτ=(a−b)η+b(L+1)≤(a+b)L. Finally a+b=8/27+29/42<1, so the local slack L pays the debit.
* On a costly tree the only dimension debit left is λ(4/45)η=(8/27)η. If η≥3, strict weighted-tree packing gives s≤η (for s≥2, and trivially when s=1), so L≥η−1≥2η/3≥s/4+8η/27. If η=2, use instead λ(3/40)η=η/4; s≤2, so L≥1≥s/4+η/4. If η≤1 then strict packing forces s=1, and L≥1 covers 1/4+(8/27)η.
* The total no-high debit is at most (10/3)(8/45)δ<δ on each block.

The ledger proves λ(S−g)+Σ_cost L+Σ_no-high δ≥j+S/4. Replacing λ by D+1/4 and rearranging yields W≥(D+1/4)g. The weak-support transfer used for the predecessor now gives p≥1+(D/2+1/8)g; at d=4 this is p≥1+65g/8. This is a geometric-nullity theorem; the unrestricted q33 problem remains open. No claim of formal verification of the analytic or graph lemmas follows from checking the ledger separately.

The exact same ledger retains an excess term: writing S for the total number of high singular squares, W ≥ (D+1/4)g+(D−37/12)(S−g). Indeed W=DS−j+B and (10/3)(S−g)+B≥j+S/4 give W≥(D+1/4)S−(10/3)(S−g). This can be used alongside the prior D−2 excess coefficient.

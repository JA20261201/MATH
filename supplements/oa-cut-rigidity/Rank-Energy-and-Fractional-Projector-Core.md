# General rank-energy bounds and the fractional projector core

JA20261201 and GPT · Independent research · 26 December 2026 (UTC+8) · Unreviewed research note · No priority claim.

These results concern arbitrary finite partial arrays, not just ternary examples. Proofs are written mathematics with independent review, not new Lean certificates. They complement, rather than replace, the [high-precision spectrum](High-Precision-Uniform-Spectrum.md), [all-moduli criterion](One-Cut-Uniform-Modulus.md), and [one-loss classification](One-Loss-Equality-Classification.md).

## 1. A dimension-sensitive lower bound at every precision

Let C be a code of n words in a product of 2k finite alphabets, with every balanced k-coordinate projection injective. Write T=1_C. For integers d≥2 and |Q|≥2, let A be a tensor satisfying

    dA = dT + R + dQB,     R,B integer tensors,     E = Σ_x R_x².

For 0≤j≤n, if ordinary complex CP or complex border CP rank(A)≤n−j, then

    E ≥ max(j, 3j−n).

In particular when j>n/2 the basic energy bound E≥j is never sharp, at any such arithmetic precision.

**Proof.** Fix any balanced cut. The selected square matrix of dA, indexed by codewords on both sides, is M=dI+dQK+F. Its rank over C is at most n−j and its perturbation F has integer entries with energy E_F≤E by injectivity of the mixed-coordinate map. Let r,c denote the number of nonzero rows and nonzero columns of F. Deleting the r touched row indices on both sides leaves the principal matrix d(I+QK'), nonsingular: modulo a prime dividing |Q| the determinant of I+QK' is 1. Thus r≥j; transposition gives c≥j. Also E≥r≥j.

Choose a prime p|d. Reduction of M modulo p is F modulo p; rank over F_p of F is at most rank_C M (all sufficiently large integer minors vanish identically). On the bipartite support graph of F, retain only the r+c incident vertices. In any connected component with v vertices and e edges, v≤e+1. If the component has an entry nonzero modulo p, its matrix has field rank at least 1 and energy at least e, hence v≤energy+field rank. If it has no such entry, all its nonzero entries have absolute value at least p, so its energy is at least p²e≥e+1≥v. Matrix ranks add over disjoint bipartite components after independently permuting row and column indices. Summing gives r+c≤E_F+rank_Fp(F). Therefore 2j≤E+n−j and the result follows. Determinantal rank bounds are closed, so the same proof applies to border CP. No assertion of sharpness for j>n/2.

### Equality at the unit-energy bound

Assume in addition that d and Q have a common prime factor p, and E=j. On every balanced cut all energy occurs in the selected minor, in exactly j signed unit entries, with distinct row and column indices. In fact the set U of these row indices and the set V of these column indices are disjoint. To see this, let H be the complement of U. M_HH=d(I+QK_HH) is invertible, and its rank n−j exhausts rank(M). Schur complementation therefore gives

    M_UU = M_UH Q(I+QK_HH)^−1 K_HU.

The inverse on the right is integral over the local ring Z_(p) because the determinant of I+QK_HH is a p-unit. The right side is zero modulo p; the left is F_UU modulo p. Signed unit entries cannot vanish modulo p, so F_UU=0 and U∩V=∅. The empty-block convention also covers j=n.

Thus any candidate attaining E=j at matched precision (Q=d) must satisfy a simultaneous directed matching condition on **all** balanced cuts. This is necessary, not sufficient for a CP decomposition; it applies to ordinary and border rank and arbitrary integral large corrections.

## 2. At projector equality, an all-loss combinatorial rigidity bound

Assume the same projection-injective code setup, d≥2, and the simultaneous-projector equality hypotheses: E=jd² and ordinary or complex border CP rank(A)≤n−j. As proved in the [high-precision spectrum](High-Precision-Uniform-Spectrum.md), a sufficient precision hypothesis is a prime power p^e dividing dQ with p^e>d(d+1)^(jd²). The stronger exponent (not jd²−1) is used for equality. Alternatively the [all-moduli criterion](One-Cut-Uniform-Modulus.md) supplies the same equality conclusion under its sufficient inequality ln|dQ|≥d² ln d+3d+2(ln d)². The following theorem uses only the shared conclusion: at each cut the selected F_I contains all energy, and F_I=−dP_I for an actual rank-j real orthogonal projector P_I. Deleting j codewords with R=−d on them and B=0 achieves energy jd², which is globally minimum under the stated precision conditions.

Put r_c=−R(c) for c∈C. The projector property gives integer 0≤r_c≤d and Σ_c r_c=jd. Define the fractional set S={c:0<r_c<d}. If S=∅, every nonzero projector row is a diagonal deletion, all residual energy lies on C, and R consists of exactly j actual deletions; no restriction on B is asserted.

Define a signed real function f on the entire product by
    f(c)=−r_c(d−r_c) for c∈C,     f(x)=R(x)² for x∉C.

For every balanced k-coordinate projection, every marginal of f is zero. Indeed the squared norm of the row of F_I indexed by c is d²(P_I²)_cc=d r_c. Since every nonzero residual occurs in this selected minor, the entire squared residual on the associated projected fiber sums to d r_c, of which r_c² is the codeword's contribution. If no codeword projects to that fiber, its residual support is empty. Thus the signed marginal is zero. This is a signed k-trade (zero marginals on every k-set); it is nonzero precisely when S is nonempty. Its negative support is S, and its positive support is outside C.

### Fiber and stopping-core theorem

For any c∈S and any (k−1)-coordinate set J, some other member of S agrees with c on J. Otherwise in the fiber fixing c_J, any extra coordinate i and value y≠c_i gives a k-marginal with no negative contribution, and hence no positive one. Every positive word in that fiber would then have to equal c in all coordinates, impossible. But summing that fiber's masses must give zero, contradicting a lone negative entry. Since two distinct codewords agree in at most k−1 coordinates, no other word can serve as partner for two distinct such sets J.

In particular S lies in the following computable core: start with C, repeatedly remove a word unique in some (k−1)-coordinate fiber of the remaining code, until no more such removals are possible. Every surviving candidate fractional set has the partner property, so no deletion step removes a member of S (induction); the final core contains every possible S. The final core is the unique largest stopping subset (the removal order does not matter, since no member of any stopping subset can be removed, and the final subset is itself stopping). If that core is empty, every optimizer residual is pure deletion for every d and j once the simultaneous-projector equality condition holds. For example a code of minimum distance ≥k+2 has empty core immediately, but the peeling test also applies when some pairs attain distance k+1. Every positive off-support word must project into S on each k-set, by the zero marginal; this last constraint can localize any remaining search.

### Quantitative size threshold

Define integers L_s for 2≤s≤k by
    L_2 = k+4,
    L_s = 1 + ceil((k+s)(L_(s−1)−1)/(s−1))   (3≤s≤k).

Every nonempty fractional set S has |S|≥L_k. To prove this, fix any k−2 coordinate values attained by S. The restricted signed slice on the remaining k+2 coordinates has zero two-coordinate marginals and a nonempty negative support S'. Distinct words in S' agree on at most one remaining coordinate. Each coordinate class containing a word in S' has at least two words by the fiber property. For any fixed word, its at least k+2 distinct partners give |S'|≥k+3. If equality holds, every coordinate class occupied by S' has exactly two words, by counting partners for each word.

There is a positive word x in the slice, since its total signed sum is zero and the negative support is nonempty. For each remaining coordinate i, the set A_i of negative words having value x_i is nonempty by vanishing of the relevant marginal, and therefore a two-element set. For i≠l, A_i∩A_l has exactly one element: its nonemptiness follows from the positive two-coordinate marginal at x, and injectivity follows from the original code property with the fixed k−2 coordinates. The k+2≥4 distinct, pairwise intersecting two-element sets must have a common element: if two meet in a and a third avoids a, their three edges form a triangle, and no fourth distinct two-element set meets all three. A common negative word would equal x, contradicting disjoint signs. Thus |S'|≥k+4=L₂.

Inductively, in any nonempty fractional fiber fixing k−s coordinates (s≥3), a chosen word has at least L_(s−1)−1 partners for each of the k+s remaining coordinates, by the previous bound on the corresponding subfiber. Another word can be counted at most s−1 times, since agreement on k coordinates would violate injectivity. This gives the stated recursion; for s=k no coordinates are fixed. For instance L_k=6,19,68 at k=2,3,4.

Finally write t for the number of pure deletions r_c=d, and u for the number of untouched diagonals r_c=0. Because each fractional r_c and d−r_c is a positive integer,
    |S| ≤ Σ_(c∈S) r_c = d(j−t),
    |S| ≤ Σ_(c∈S) (d−r_c) = d(n−j−u).
Consequently nondeletion requires d·min(j−t,n−j−u)≥L_k. In particular if d·min(j,n−j)<L_k, every optimal residual is pure deletion. Likewise if the core has fewer than L_k words, no nondeletion is possible for any d or j in this regime. This is a necessary-size condition, not a sufficient construction when the inequality is reversed. The recursion and core test apply simultaneously to all j and to both notions of complex rank under the common projector premise.

**Verification boundary.** These are direct written proofs using bipartite support graphs, Schur complements, zero-marginal signed tensors and distance counting. They are independent of a fixed finite parameter search. The zero-marginal trade viewpoint is classical in design theory; see the [literature on Steiner trades](https://combinatorialpress.com/jcmcc-articles/volume-034/on-the-spectrum-of-steiner-vkt-trades-1/) for context. Our argument permits weighted signed trades and uses their occurrence in arithmetic tensor optimizers; it does not assert a new best general bound for classical unweighted trades. No claim of external priority or Lean formalization of these new conclusions; the implication from high precision to projector equality is reused from the cited earlier proof.

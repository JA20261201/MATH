# A dimension-independent surplus from matching, determinant and polar alignment

JA20261201 and GPT · 25 December 2026 · Independently reviewed written proof; not peer reviewed.

**Theorem.** Under the square, active, integral hypotheses of the [companion square-support theorem](Strict-Square-Support-Packing.md), for every integer d≥4, D=d² and actual geometric multiplicity g of −d,

    2(e−m) ≥ (D+7/40)g.

This improvement, independent of the base d, uses the already-proved classification of good (δ=s−1) and cheap (δ=s) high components in the [companion note](Strict-Square-Support-Packing.md). It does not rely on the numerical 1/(D+3) surplus itself, nor on the special tree case of the PSD multiplicity estimate.

## Local overlap estimate for the remaining components

Embed the row and column spaces of each rectangular support component B into the original common m-dimensional coordinate space by zero extension; these embeddings need not agree. The diagonal weight below means only entries for which the original square coordinate labels agree, not diagonal slots from independently reordering rows and columns. Write E for local energy, s≥1 for the number of squared singular values ≥D, k for the number of positive squared singular values <D and η=E−Ds. Let τ=E+1−v for the v vertices. A costly component has L=η+τ−1≥1, so η+τ≤2L.

**1. Small singular-value ranks.** The product of all positive squared singular values of B is an integer ≥1, namely the absolute lowest nonzero coefficient of its integral Gram characteristic polynomial. For its large eigenvalues, ln λ≤ln D+(λ−D)/D; for its k positive small ones, their total is at most η and their log sum at most k ln(η/k) by concavity. Consequently for k>0 (hence η>0),
    k ln(k/η) ≤ s ln D+η/D.
Since y ln y−y ln 16 ≥−16/exp(1), this implies
    k ≤ s log₄ d+(13/6)η ≤ (d/4)s+(13/6)η.                 (T1)
The same estimate holds for k=0. For the displayed constants, (16/exp(1)+1/16)/ln16 < 13/6. One elementary rational check uses exp(1)>19/7 (Taylor up to seventh order) and ln2>69/100 (four positive terms of 2 atanh(1/3)): (16·7/19+1/16)/(4·69/100)<13/6. For d≥4, ln d/ln4 ≤d/4 by equality at four and the derivative bound.

**2. Absolute diagonal and signed polar trace.** Write r for the graph's cycle rank. A maximum matching of its support extends to a spanning tree because a matching is a forest. On this tree signed nonzero weights do not affect the rank being its maximum matching size: matching upper-bounds all nonzero minors, and a square minor supported on a largest matching has a unique determinant monomial (two perfect matchings would form an alternating cycle). Adding the r missing entries changes rank by at most r. Thus the original matching size is at most rk B+r. The original diagonal entries selected inside the component give a matching, even when the two label embeddings differ. Their total absolute weight is at most rk B+r+Σ_edges(|a|−1)≤rk B+τ, using τ=r+Σ_edges(a²−1).

Use singular pairs (v_i,u_i) with Bv_i=σ_i u_i. Under the original-label embeddings, tr B means the trace of the zero-extended m-by-m component, equal to Σ_i σ_i⟨u_i,v_i⟩. Subtract the high contribution, bound low Σσ_i≤sqrt(kη), and use Σ_high(σ_i/d−1)≤η/(2D) to obtain
    |Σ_high⟨u_i,v_i⟩| ≤ (s+k+τ)/d+sqrt(kη)/d+η/(2D)
                        ≤ (9/16)s+(23/24)η+τ/4.             (T2)
Indeed sqrt(kη)≤k/4+η; insert (T1), d≥4 and D≥16. The s coefficient is 1/4+5/16 and the η coefficient is 65/96+1/4+1/32=23/24. The absolute value is of the sum and does not demand that individual pairs have small overlap.

## A weighted version of the alignment argument

Take z=D/2. Call the singular directions in the open interval D−z<σ²<D middling. To obtain one bound discard all costly high right vectors as well as all middling right vectors, by restricting the −d-eigenspace to their orthogonal complement H. For a second bound discard only the middling right vectors. In either case every right direction which has not been discarded or designated retained-high has squared singular value ≤D−z. Every x∈H therefore satisfies

    ||x||² ≤ Σ_ret [1+(σ_i²−D)/z] |⟨v_i,x⟩|².

The codimension paid in the original eigenspace is at most the number of discarded vectors. Since ⟨u_i,x⟩=−(σ_i/d)⟨v_i,x⟩, summing over an orthonormal basis of H and applying Bessel bounds dim H by

    Σ_ret [1+(σ_i²−D)/z] ||u_i−v_i||²/(1+σ_i/d)².           (T3)

All the summands are nonnegative. Their total over retained high vectors in a costly block is at most
    s/2−(Σ_high⟨u_i,v_i⟩)/2+η/z
       ≤ (25/32)s+(29/48)η+τ/8.                             (T4)
Indeed (1+σ_i/d)²≥4, ||u_i−v_i||²≤4, and Σ_high(σ_i²−D)≤η. Apply (T2). Crucially (T3) imposes no common cap on costly large singular values.

On a good star σ_i=d and |⟨u_i,v_i⟩|≤1/d, so its contribution in (T3) is ≤5/8. In a cheap component every high singular square is ≤D+1, and the companion classification supplies a choice of pairs with |⟨u_i,v_i⟩|≤(1+1/(D−1))²/d. Its contribution per direction is ≤(1+2/D)[1+(1+1/(D−1))²/d]/2≤θ=2601/3600. Neither good nor cheap has a middling singular direction.

## Combining two dimension inequalities

Let j be the total number of good directions, b the total number of cheap directions, u the total number of costly high directions, and S=j+b+u. Write T for the number of middling directions in no-high components, and t_i for the number in each costly component i. No-high components of positive middling count have δ=E+τ−1≥7t (otherwise δ≥0). Thus for W=2(e−m),
    W ≥ DS + Σ_cost L_i − j +7 T.                            (T5)

The two applications of (T3), counting the dimensions discarded in each case, now say
    S−g ≥ (3/8)j+(1−θ)b−T−Σ_i t_i,                         (I)
    S−g ≥ (3/8)j+(1−θ)b+(7/32)u−T−Σ_i[t_i+(29/48)η_i+τ_i/8]. (II)
Moreover S−g≥0 by singular-value min-max. Multiply (I) by 7/3 and (II) by 4/5, adding to obtain a bound on (47/15)(S−g). The local debit in each costly block is at most L_i: for t_i=0,
    (4/5)[(29/48)η_i+τ_i/8] ≤ (29/60)(η_i+τ_i) ≤ (29/30)L_i.
For t_i≥1 we have t_i≤η_i/8 and η_i+τ_i≥8, and therefore
    (47/15)t_i+(4/5)[(29/48)η_i+τ_i/8]
      ≤ (47/120+29/60)(η_i+τ_i)=(7/8)(η_i+τ_i)≤L_i.
Similarly (47/15)T≤7T. Finally, setting c=7/40,
    (47/15)(3/8)=1+c,   (47/15)(1−θ)≥c,   (4/5)(7/32)=c.
Thus the combined dimension lower bound, plus the two debit budgets, gives
    (D+c)(S−g)+Σ_i L_i+7T ≥ (1+c)j+c b+c u
using D+c≥47/15. Subtract cS from the two sides and apply (T5), giving W≥(D+c)g as claimed.

As before, adding the strongly connected singular-block bounds inside a weak component and accounting for condensation edges yields p≥1+(D+7/40)g/2. At d=4 the support contribution rises from 8 to 8+7/80 per unit of geometric nullity. For large s−g use previous excess bounds alongside this one, not instead of them. The unrestricted q33 question remains open.

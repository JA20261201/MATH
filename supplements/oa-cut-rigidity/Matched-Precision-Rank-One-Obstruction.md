# A rank-one impossibility theorem at matched or stronger prime-power congruence

**Status.** Ordinary mathematical proof, not peer reviewed. This theorem complements the genuine weak-congruence rank-one constructions in [Positional-Rank-One](Positional-Rank-One.md) and [TwoWord-Rank-Saving](TwoWord-Rank-Saving.md). It is a lower bound of two, or an obstruction to one-product replacements; it does not prove full deletion-optimality or rule out general CP decompositions with more terms.

## Statement

Let a code C of length 2k, k>=2, have the property that every k coordinates determine a codeword. Let C have at least two words, T its 0-1 indicator, p a prime, and d=p^b, Q=p^q with integers q>=b>=1. Suppose

```math
S=dA=dT+R+dQ B,\qquad R,B\in\mathbb Z^{\text{entries}},\qquad E=\sum_x R_x^2<d^2 .
```

Then A cannot have complex CP rank at most one. More generally, one cannot save rank by taking any subset of at least two of the original coordinate rank-one summands, replacing that subset by a single arbitrary rank-one tensor, and leaving the other summands unchanged, under this modulus and budget. Both statements also exclude complex border rank one: that locus is closed by the rank-one tensor equations. The bound is uniform in alphabet size and order.

## 1. Restricting to a mixed cube

For the first statement, take any two distinct words u,v in C. They differ in D>=k+1>=3 sites, and agree elsewhere. The mixed cube takes either u_i or v_i on each differing site and the common symbol on each fixed site. Every such mixed word agrees with u or v on at least k of the 2k coordinates: the total number of agreements with u and v is at least 2k. Hence no third codeword lies in the cube.

Restricting each coordinate vector in a rank-one CP tensor gives a rank-at-most-one tensor on the binary D-cube. For the replacement statement, choose both words from the subset being replaced. Because there are no other codewords in the cube, all remaining unchanged coordinate atoms vanish on it. The same problem on the cube follows either way.

In that cube denote the endpoints by 0^D and 1^D, and set

```math
U=d\mathbf 1_{\{0^D,1^D\}}+R .
```

The total residual energy on the cube is still <d². Let M=dQ>=d². Then the integer rank-at-most-one tensor S is entrywise congruent to U modulo M, so every rank-one flattening minor of U is a multiple of M. The endpoint entries of U satisfy

```math
x=d+r_0,\qquad y=d+r_1,\qquad 0<x,y<2d
```

as |r_0|,|r_1|<d. S at each endpoint is nonzero because neither x nor y is a multiple of M (M>=2d, since Q>=2). In particular each restricted rank-one vector has nonzero entries at both symbols, so S is nonzero at every mixed cube word.

## 2. Complementary hybrid products

Let w be any nonendpoint cube word and let w' be its bitwise complement. By a bipartite flattening in which the 0 and 1 positions of w are separated, the determinant using endpoints and these two hybrids gives

```math
xy-r_w r_{w'}\equiv0\pmod M .
```

This determinant cannot be zero. Otherwise r_w r_{w'}=xy>0, so the four distinct residual coordinates already cost at least

```math
(x-d)^2+(y-d)^2+r_w^2+r_{w'}^2
\ge (x-d)^2+(y-d)^2+2xy
=(x+y-d)^2+d^2,
```

a contradiction. Also |r_w r_{w'}|<d²/2, so the integer multiple of M is positive. From the expansion xy=d²+d(r_0+r_1)+r_0r_1, its upper bound is

```math
xy-r_w r_{w'}<\left(\tfrac32+\sqrt2\right)d^2<3d^2 .
```

Here |r_0+r_1|<sqrt(2)d and |r_0r_1|+|r_w r_{w'}|<d²/2 by the energy bound. Thus all these determinants are positive multiples cM with c in {1,2}. In fact the same c occurs for every complementary pair: their values lie in the same open interval (xy-d²/2,xy+d²/2), of length d²<=M. Consequently all complementary hybrid products have the same value e=xy-cM.

## 3. The zero-product case is impossible

Suppose e=0. Then xy=cM. If q>b then M>=2d² and the preceding strict bound gives c=1. A positive proper divisor of the prime power M that is strictly less than 2d must be at most d, so x,y<=d, a contradiction.

If q=b, then M=d². If c=1, the same divisor observation gives x=y=d. If c=2 and p=2, apply it to the prime power 2d², again impossible. If c=2 and p is odd, divisors of 2d² have the form p^a or 2p^a. A divisor <2d cannot exceed d: a pure p-power is at most d, and a factor twice a p-power must have a<=b-1, so 2p^a<=2d/p<d. It follows that c=2 is impossible for every p. The only remaining case is q=b, c=1, x=y=d.

In that case S's endpoint p-valuations are both b, since S is integral and congruent to d modulo d². Every complementary hybrid pair contains a zero residual and consequently at least one member's actual S-entry is divisible by d². For rank-one S, the products of the two endpoint entries and of every complementary pair agree exactly. Their valuations thus sum to 2b, forcing the two valuations in each hybrid pair to be exactly 0 and 2b. Each singleton hybrid (one coordinate changed from 0^D) therefore differs in valuation from the starting endpoint by +b or -b. Because D>=3, two singleton steps have the same sign. Rank one gives the 2-subset's valuation as b plus these two steps, either 3b or -b. This is impossible: a 2-subset is a hybrid since D>=3, and all hybrid valuations are 0 or 2b. This excludes the zero-product case.

## 4. The nonzero-product case: local face equations

Now e!=0, so all hybrids have nonzero U-entries. Both endpoints were already positive; thus all U-entries are nonzero. We prove that every two-dimensional face of U has determinant zero. A face containing neither endpoint uses four distinct residual coordinates only. Its determinant has absolute value at most half the total of those four squared residuals, strictly less than d²/2 and hence less than M. Being a multiple of M, it is zero.

Consider three distinct axes incident to endpoint 0^D. Let a,b,c be the three singleton U-entries on these axes, and let A,B,C be the doubleton entries corresponding to axis pairs {2,3}, {1,3}, {1,2} respectively. The three face determinants at x are xA-bc, xB-ac, xC-ab. We show that these are either simultaneously zero or all nonzero.

* If D=3, complementary products give aA=bB=cC=e. Multiplying the three determinants by a,b,c respectively yields the same quantity xe-abc. None of these multipliers is zero.

* If D>=4, the three opposite faces of this 3-dimensional subcube contain neither endpoint. Let J be its tripleton U-entry; the zero determinants give aJ=BC, bJ=AC, cJ=AB. Since all entries are nonzero, they imply A/(bc)=B/(ac)=C/(ab). Substituting this common ratio into the three face determinants establishes the claim.

The case with all three determinants nonzero is excluded by the energy. Put U_2=sqrt(A²+B²+C²) and U_1=sqrt(a²+b²+c²). All six cells are distinct off-support coordinates. The Euclidean norm of the three determinants is at most

```math
(d+|r_0|)U_2+\sqrt{a^2b^2+a^2c^2+b^2c^2}
\le dU_2+\frac{r_0^2+U_2^2}{2}+\frac{U_1^2}{\sqrt3}
<\left(1+\frac1{\sqrt3}\right)d^2<\sqrt3 M .
```

The second inequality is the triangle inequality followed by 2ab<=a²+b² and three times the sum of pairwise products of nonnegative numbers being at most their squared sum. For the strict inequality, U_2<d and r_0²+U_2²+U_1²<d². If all three determinants were nonzero multiples of M their norm would instead be at least sqrt(3)M.

Hence the three face determinants at x vanish. Every face at x belongs to some 3-axis subcube because D>=3. Reversing every bit gives the same proof at y. No two-dimensional face can contain both endpoints since they differ in D>=3 axes. Therefore all two-dimensional face equations of U hold exactly.

As every U-entry is nonzero, these local equations make U itself rank one over the rationals/reals: along a fixed coordinate direction, the ratio of its bit-1 value to its bit-0 value is independent of the other bits, since changing any one other bit leaves the ratio unchanged by a face equation. The hypercube of those other bits is connected. Multiplying these fixed ratios from 0^D yields an explicit single-product decomposition of U throughout the cube. But this would make every complementary determinant xy-r_w r_{w'} zero, in contradiction to Section 2. The nonzero-product case is excluded.

This proves the theorem. It needs neither code completeness nor a bound on the positive divisible correction. The obstruction applies at and above matched precision; it gives no contradiction to the genuine weak-congruence pair and positional examples because their modulus lies below d², invalidating the face-norm step. The original grid/CP model still permits the known six-term OLS3 construction under matched precision: its cancellation genuinely mixes several rank-one terms and not just one replacement product.

## Verification and scope

The proof is algebraic; exact finite checks in the companion program corroborate the modular complement and face-norm consequences on integer residual arrays at small d but are not the proof. An unsuccessful restricted modular search is not evidence for a general CP-rank lower bound. This result concerns only the rank-one locus/one-product merging. The matched six-term construction in [OLS3-Exact-Rank](../../OLS3-Exact-Rank.md) and the high-precision conclusions should be distinguished.

## Corollary: cancellation is necessary for low-energy rank saving

The local cube theorem gives an architecture-wide obstruction. More generally, using the independent valuation proof in [Matched-Precision-Pair-Dichotomy](Matched-Precision-Pair-Dichotomy.md), assume only prime-power d=p^b, b>=1, and nonzero Q divisible by d. Suppose A has a CP decomposition into r nonzero rank-one tensors with **pairwise disjoint supports**. The support of each such tensor is the Cartesian product of the supports of its factor vectors. If a codeword is outside their union, then the corresponding entry of A is zero; its integer residual obeys R_w=-d-dQB_w, so |R_w|>=d. Under E<d², no codeword can be missing.

If a single rank-one term's support contains two distinct codewords, it contains their entire mixed binary cube. Because supports are pairwise disjoint, on that cube the tensor A equals this term, and its scaled entries are integers by the original total grid condition. Thus the local cube obstruction applies to that one product, forcing cube energy >=d². This again contradicts E<d². Every term can therefore cover at most one codeword, proving r>=|C|. Consequently any lower-rank admissible decomposition below the deletion budget must use overlap between the supports of its rank-one terms, even if their individual coefficients are complex and not assumed to be integral. This is a statement about disjoint supports, not a general CP lower bound of |C|.

Without assuming E<d², the same argument gives the additional weaker but unconditional energy estimate
```math
E\ge d^2\left(\#\{\text{missing codewords}\}
   +\#\{\text{terms containing at least two codewords in their supports}\}\right).
```
For each multi-codeword term choose just one pair. Its cube lies within that term's support and therefore is disjoint from the cubes selected in other terms and from all missing codewords. Each selected cube costs at least d², and the missing cells each cost at least d². One cannot infer a cost proportional to the number of pairs within a single term from this argument: their mixed cubes might intersect.

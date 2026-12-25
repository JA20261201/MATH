# Five exceptional directions with a pure nilpotent quotient at arbitrary reserve

JA20261201 and GPT · Written proof and independently replayed exact arithmetic, not peer reviewed.

**Theorem.** Fix d=4 and capped excess precision q=32. Let A be an integral square matrix whose off-diagonal support digraph is strongly connected. Suppose −4 is semisimple of multiplicity five, and every other eigenvalue is zero. Then its finite Smith excess S for 4I+A is at most 2R+1, at **every** reserve R=‖A‖²_F−80. Here S sums min(32,max(0,ν₂(s)−2)) over the nonzero Smith factors s. Zero Smith factors are omitted from S. This is a local theorem, not a proof for arbitrary five-null blocks or the full ninth drop. Written proof with exact arithmetic, not Lean or peer review.

### Short scalar reduction

At R=0, equality in the Frobenius eigenspace bound gives A=−4P with P an orthogonal projection. Its finite excess vanishes (4I+A)²=4(4I+A). More generally if the zero-primary is semisimple, A(A+4I)=0 and the finite torsion of 4I+A is killed by 4. Assume R≥1 and S≥2R+2. Let j be the number of positive finite excesses, j₂ the number ≥2, c the number of nontrivial zero chains, w=‖A‖²_F−rank A, r=R+75−w the sum of their ranks, L the nonnegative 2-adic glue length and G the product of positive Gram roots. The general finite packet and glue inequalities of [the local argument](Triple-Null-Full-Length.md), [actual packet](Bordered-Cross-Layer-and-Nil-Packet.md) and [glue calculation](Pure-Glue-Gram-Transfer.md) give, with m=V=0, g=5 and x=2,

    w ≤ 74−max(0,c−j),           2w−138 ≤ L,
    L ≥ max(0,5+j−c,10−2c+j+j₂),     G ≥ (c+1)²4ᴸ.

For clarity: the packet yields S≤2[r−(c−j)₊]; the compact torsion quotient beyond the two mod-four layers yields 2g+S≤L+2r. Dropping e≥0 gives the displayed glue lower estimates; each primitive radical has squared height ≥c+1 by the no-coordinate-axis argument on a nontrivial strong block. Geometric/arithmetic radicals are as in the linked glue proof, not necessarily the full kernels of A or Aᵀ.

The existing [Gram barriers](Four-Kernel-Gram-Barriers.md) and [old five-factor auxiliary](Five-Factor-Gram-Resultant.md) give w≥5s+b lnG separately for (s,b)=(13.144298219,.579930), (13.184094164,.548958), (13.23645,.4591). The first bound at G=4¹¹ already exceeds 74, so L≤10 and, for c≤6, j≤L+c−5≤11. When c≤6, the small [exact calculation](evidence/pure-five-all-reserve.py) first sets j₂=0 and finds j≤3 in every remaining tuple. Since S≥4, necessarily j₂≥1. Repeating with that lower bound gives precisely

    (c,j,w,L) = (4,1,71,4), (5,1,70,2),
                (6,1,69,0), (6,1,69,1),
                (6,2,69,1), (6,2,70,2), (6,3,70,2).

An entry here denotes a necessary numerical condition, not an example.

### The single-excess cases

For j=1, c+w=75. Its sole positive finite excess supplies a cyclic torsion element of order 2^(2R+4) (or greater). Quotient the saturated exceptional eigenspace; the torsion embeds in the nilpotent-quotient group and the nil annihilator implies the largest nil chain has rank t≥R+1. Since all other c−1 chains have rank ≥1, t≤r−c+1=R+1. All remaining nontrivial chains have rank one, and t≥2, so the maximum is unique. The integral terminal matrix T=(4I+A)A^t has rank one. The terminal transfer from [the small-reserve proof](Four-Null-Small-Reserve.md), equivalently the [rank-one torsion transfer](Terminal-Chain-Obstruction.md), forces gcd(T)≥4: the kernel of its torsion map is killed by 4^t, while the source contains order 4^(t+1). On the exceptional orthogonal quotient the t adjacent strictly lower kernel-layer maps have sum of squared norms bounded by R−‖U‖². Thus

    4 ≤ ‖T‖_F ≤ √(16+‖U‖²) ((R−‖U‖²)/t)^(t/2) ≤ 4(R/t)^(t/2) < 4.

The penultimate inequality is monotonicity in ‖U‖², since R<16t.

### The seven-column packet and the joint norm–angle estimate

In the three other rows c=6. If w=69,L=1 the middle Gram auxiliary gives 196≤G<324, and if w=70,L=2 it gives 784≤G<1600. The product of the two primitive radicals' squared heights is ≤G/4ᴸ. One of those heights is at most eight in the first case or nine in the second. Transpose if necessary. For a primitive integer rank-six radical with no coordinate axis, at least seven Plücker coordinates are nonzero; therefore one is ±1. In its corresponding coordinate chart [I|D], every row of D is nonzero. If rank D≥2 there are at least five distinct double exchanges, so squared height ≥1+6+5=12. If rank D=1 with multiple nonzero columns, squared height ≥1+12. Thus D has one nonzero column, whose six entries must all be ±1 (one of absolute size ≥2 gives height ≥10). This signed-sum-zero radical forces seven signed-equal columns; their support is a proper subset since rank A=5+r≥5+c>7.

Here is a uniform norm estimate that uses the relation between length and direction, not independent bounds on the two. Let f be the five-linear-factor auxiliary of [the cross-energy proof](Five-Linear-Cross-Energy.md). With B=w−5f(16)−.579930 lnG, the two lower bounds on G give B<.42. Positive Gram roots μ₁≥⋯ have μ₅≥16. Convexity of f above 1, f′(16)>.95, and f≥.60 ln⁺ give for t=.95 Σᵢ₌₁⁵(μᵢ−16):

    0≤t<.42,   .60 ln⁺ μ₆ ≤ B−t.

The nonzero lower roots are covered including μ=1 with zero cost. In the orthogonal exceptional splitting A=[−4I,U;0,Y], Ky Fan on AAᵀ gives ‖U‖²≤t/.95 (operator norm suffices). For λ>μ₆, λ<16, taking the Schur complement of the upper left block of AᵀA−λI gives ‖Y‖²≤λ(1+‖U‖²/(16−λ)). Split t into intervals [0,.14],[.14,.28],[.28,.42]. The three verified triples (δ,β,λ), where ‖U‖≤δ, ‖Y‖≤β, are (.39,1.43,2.014), (.55,1.28,1.595), (.67,1.15,1.264).

For any unit vector e with squared block norms p²,u², expansion of ‖Ae‖²+3⟨e,Ae⟩ bounds it above by

    4p²+5δpu+(δ²+β²+3β)u².

The coefficient 5 uses the **same** cross term in the norm and the angle, namely −8+3=−5. For all three pairs, 3[7−(δ²+β²+3β)]>(5δ/2)², giving the strict bound 7. Let e be the signed unit mean on the packet, Ae=√7 v for its integral common signed column v. By μ₁≤16+.42/.95, ‖v‖²=1 or 2 (nonzero by strong connectivity). For squared norm 2 the bound implies 14+3⟨e,Ae⟩<7; this is impossible since the signed coordinate sum of v is ≥−2. For squared norm 1 the sum must be negative. Therefore v is a coordinate unit supported inside the packet; this proper set of seven indices is closed under outgoing column support, violating strong connectivity. This proves the assertion for c≤6.

### All larger chain counts

Now let c≥7. The preceding inequalities give G≥64·4ᴸ and L≥2w−138. At w≤68, the five-linear Gram inequality already excludes G≥64. At w=71 it excludes 64·4⁴, and each increment of w adds at least .579930 ln 16>1 to this lower cost. Therefore w∈{69,70}.

If w=70, L≥2 and G<1600 imply c≤8, and one of the radical heights is H≤9. Its graph chart has one nonzero column and all entries ±1 as above (c=7 or 8), giving k=c+1≥8 equal signed columns. Since G≥64·16=1024, B<.42. The strict joint bound 7 rules out this packet just as before: if ‖v‖²=1, negativity puts its unique unit coordinate inside the packet, and if ‖v‖²=2 then k‖v‖²+3⟨e,Ae⟩≥2k−6≥10.

If w=69, we have G<289, one radical height H≤16, and B<.87 from G≥64. In this wider budget the same quadratic-form argument gives the uniform bound ‖Ae‖²+3⟨e,Ae⟩<8. For reproducibility split t into 12 equal subintervals of [0,.87]. For subinterval [l,u], choose δ with .95δ²≥u and λ>1 such that either .60 ln λ>.87−l or f(λ)>.87−l and f′(λ)>0; convexity on (1,∞) suffices in the second case. Set β²≥λ(1+δ²/(16−λ)); the exact script checks 4(8−δ²−β²−3β)>(5δ/2)² in each subinterval. In particular μ₁≤16+.87/.95<17.

The radical chart [I|D] exists since at least c+1 nonzero minors have squared sum H≤16<4(c+1). Let b be its signed integer weight vector if D has rank one with only one nonzero column. Then the columns on c+1 indices are bᵢv for one integral v, with Σ bᵢ²=H. For e=b/√H on those indices, Ae=√H v and ⟨e,Ae⟩=Σ bᵢvᵢ. If H≥9, then μ₁<17<2H forces ‖v‖²=1. The strict joint bound 8 implies this sum is negative, which makes the packet closed. If H=8, necessarily c=7 and b consists of eight signs; ‖v‖²=2 would give 16−6>8, and squared norm one works as before.

It remains to justify what happens when D does not have the preceding form. Rank one with more than one nonzero column costs H≥1+2c, forcing c=7, H≥15. The seven pivot rows must be equal up to sign (a coefficient or primitive entry of absolute value ≥2 would violate H≤16); hence their seven corresponding columns are equal up to sign. For rank at least two, each row beyond a chosen independent pair is independent of at least one member of that pair (equivalently count all pairs of distinct row directions). In general there are at least c−1 independent pairs. Thus H≥1+c+(c−1)=2c, forcing c=7 or 8 and H≥14. There cannot be three distinct row directions: at least 2c−3 independent pairs then exceed H−1−c. Two classes of sizes a,c−a with 2≤a≤c−2 would give at least 2(c−2) independent pairs, again too many. Therefore the classes have sizes c−1 and one. Since H already pays 2c and H≤16, no entry can have square ≥4 (which costs at least three extra). If the common primitive direction of the large class had ≥2 nonzero entries, the c−1 duplicated rows would add at least c−1 further units of squared height, impossible. Thus those c−1 rows are coordinate units up to sign; together with their single common nonpivot column they yield c signed-equal columns, at least seven. In both of these remaining cases G≥4ᴸH²≥196 (take H to be the smaller of the two radical heights), so B<.42 and the strict joint bound 7 rules out the ≥7 signed-equal columns. This proves the claim for every c.

### Consequence for a whole matrix

In a block triangular SCC presentation each diagonal block is an invariant subquotient over Q. Its zero-primary module is a subquotient of the global zero-primary (primary decomposition is exact). The i-th Weyr number dim N^(i−1)M/N^i M decreases under quotients by surjectivity; for submodules use duality and equality of the Weyr profiles of N and its transpose. Thus c_core≤c_global at i=2. For a global semisimple −4 multiplicity five with pure zero complement, a five-null SCC therefore satisfies the proved bound. If it exists, all other SCCs are nonsingular; if it does not, at most one SCC has nullity four, all others have nullity ≤3. The established local full-length and four-null +1 bounds combined with [exact SCC composition](SCC-Primary-Composition.md) give global clipped length ≤2E+1. In particular at E=143 this is 287, less than the 288 needed for nine high Smith factors. The two pure E143 profiles with (r₁,r₂)=(65,60),(66,60) of the exceptional quotient have c=5,6 and are both excluded. This says nothing by itself about its mixed nonzero residual profiles.


[Exact source](evidence/pure-five-all-reserve.py) · [receipt](evidence/pure-five-all-reserve.log) · [independent rational replay](evidence/pure-five-independent.py) · [receipt](evidence/pure-five-independent.log). The independent checks reproduce the seven low-c profiles and independently verify the all-c packet classification and norm-angle inequalities. See [audit](evidence/cycle83-independent-audit.md).

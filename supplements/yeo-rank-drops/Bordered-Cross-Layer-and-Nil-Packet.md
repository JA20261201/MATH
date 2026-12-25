# A bordered kernel pairing and a residual packet for mixed Jordan chains

JA20261201 and GPT. Written mathematics; no priority, peer review, or end-to-end Lean verification is claimed. These are necessary shape tests for arbitrary integral matrices, not standalone assertions of a global rank-drop threshold.

## One layer after the shift

Let A be any square integral matrix, b≥1, d=2ᵇ, C=A+dI, z=nullity over ℚ of A, and g=nullity over ℚ of C. Let j count **finite** Smith valuations of C strictly exceeding b, and e count **finite** Smith valuations of A at least b. Let W and Z be the primitive right and left integral kernels of A. The integral dot pairing f:W→Zᵛ has rational nullity c and h **nonzero** invariant factors divisible by two, so the binary nullity of f is c+h. In Jordan language c=dim(ker A ∩ im A) counts the zero-primary Jordan chains of length at least two. Then

    |(g+j) − (c+h)| ≤ e.                                           (1)

Work over ℤ₂. Choose integral unimodular Smith multipliers P,Q for A, ordering its diagonal as D₁,D₂,0, with finite valuations <b in D₁ and ≥b in D₂; D₂ has size e, the zero block size z. Write U=PQ; the matrix of C in these bases is diag(D₁,D₂,0)+dU. The z×z corner of U is the matrix of the dot pairing of the last rows of P with the last columns of Q, integral bases of Z and W. In the low block T=D₁+dU₁₁=D₁(I+D₁⁻¹dU₁₁), the second factor is unimodular and congruent to I modulo two. Hence T retains exactly the valuations of D₁, and 2^(b−1)T⁻¹ is integral. The off-diagonal blocks are multiples of d, so triangular elimination multipliers are integral; the resulting correction to the complementary block is a multiple of 2^(b+1). Empty D₁ requires no elimination. After removing T, divide the whole complementary block by d and reduce modulo two. One obtains an (e+z)×(e+z) binary matrix whose bottom-right corner is precisely f mod 2. Its nullity is g+j: unit factors of this reduced matrix before reduction correspond exactly to original finite valuation b; true zeros and original valuations >b are all counted in the nullity. Bordering a square block by e rows and e columns raises its rank by 0 to 2e. Its nullity changes by at most e, proving both signs of (1). In particular this extends the [odd-Smith cross-kernel test](Paired-Kernels-Double-Null.md): e=0 suffices, even if A has nonzero Smith entries of positive valuation <b.

Let D be the order of Tor(coker f), B the sum of min(b,ν) over **nonzero** Smith entries of A, and L=B+v₂(D). Then h≤v₂(D) (each counted factor uses at least one bit) and be≤B. In particular a lower bound for use *before* eliminating kernel parameters is

    L ≥ B + max(0, g+j−c−e) ≥ max(B, g+j−c + B−floor(B/b)).        (2)

No congruence or parity relationship between the invariant factors of A and f is presumed. Under the no-coordinate-axis hypotheses on the rational radicals of f in the [glue–Gram bound](Pure-Glue-Gram-Transfer.md), the positive Gram product G of A satisfies

    √G ≥ 2^L(c+1) ≥ (c+1)2^max(0,g+j−c).

The latter bound on its own can be substantially weaker than keeping (2). Restricting to a strong active block is one sufficient way to meet the no-axis hypothesis; (1) itself does not require strong support, a Gram bound, or a semisimple shift kernel.

## Extra chains cost an actual residual group, not just a determinant

For the following statement assume that the −d primary is semisimple (the hypothesis used for injection). Let q≥b. Let S be the sum of min(q,(ν−b)₊) over the finite Smith factors of C. Write J₀ for the rank on the rational generalized-zero primary. Let ℓ₁≥ℓ₂≥… be the sizes of its Jordan blocks, padded by zero. The nilpotent primary is unaltered by quotienting out the −d eigenspace. In the residual nonzero-primary quotient let p be the monic characteristic polynomial of A after removing t and t+d factors, u=v₂|p(−d)|, and α=v₂|p(0)|, with the empty product allowed. There exists a **single** subquotient H of the residual 2-primary cokernel with exponent at most 2^q and

    log₂|H| ≥ S−b Σ_(i≤j)(ℓᵢ−1)₊ ≥ S−bJ₀+b(c−j)₊.                (3)

Thus if the right side is ≥D₀≥0, an integer, one may use D₀ in both u≥D₀ and α≥ b floor(D₀/q)+min(b,D₀ mod q). A gain obtained solely from an independent determinant estimate cannot be substituted in this last inequality.

Proof: Tor(coker C) injects into coker C′ on the integral quotient by the saturated −d eigenspace: if a torsion representative in imℚ C becomes C times an integral class modulo ker C, the difference belongs to kerℚ C ∩ imℚ C=0. On the quotient the saturated generalized-zero lattice gives an exact 2-primary sequence with nil subgroup G₀=coker₂(dI+N) and residual quotient G″, as in the [original group construction](Norm-Aware-Truncated-Torsion.md). Take the subgroup F of the injected group consisting of precisely j cyclic summands of exponents min(b+q,ν) for the j high finite factors (subgroups in the cyclic factors, not quotient lifts). Then log₂|dF|=S. K=F∩G₀ is generated by at most j elements and injects into G₀. H=dF/dK is a quotient of F/K⊆G″ via multiplication by d, not necessarily a subgroup of G″. It has exponent ≤2^q and log₂|H|=S−log₂|dK|.

For every k≤dim N, the sum of the largest k Smith valuations of dI+N is at most b Σ_(i≤k)ℓᵢ. Indeed the gcd over ℚ[X] of its (dim N−k)-minors with d replaced by X equals the monic power X^(dim N−Σ_(i≤k)ℓᵢ), from the nilpotent rational Jordan blocks. It divides each such integral polynomial in ℤ[X]. Evaluating at d bounds the complementary determinantal divisor below; subtract from the total valuation b dim N. For k=0 use the empty sum. Now choose k equal to the number of exponents of K strictly above b. It is at most j. Subgroup injection gives componentwise domination of descending Smith exponents (equivalently compare all layers of their order-two socles). Hence log₂|dK| is at most b Σ_(i≤k)(ℓᵢ−1) ≤ b Σ_(i≤j)(ℓᵢ−1)₊. Each nontrivial zero chain past slot j contributes at least one to the omitted tail of J₀=Σ(ℓᵢ−1)₊; this proves (3). Finally H is a subquotient of G″, so its length ≤u, and the sum of its bottom b layers is ≤the corresponding layers of G″, which agree with those of coker₂ A″ modulo d and are ≤α. For given length at least D₀ and exponent at most 2^q, packing cyclic exponents into full q-slots first minimizes the bottom b layers, giving the stated α bound. This uses q≥b.

Together (1)–(3) couple opposite effects of the *same* c: too few nontrivial nilpotent chains require extra Gram volume, whereas chains beyond j cannot furnish capped excess without a genuinely larger residual packet. This extends the [earlier mixed packing and low-surplus pure-nil chain estimate](Packed-Double-Null.md), building on the [primary-profile majorization](Polynomial-Filters-and-Primary-Profiles.md).

Both directions of (1) are sharp for every b: diag(d,1) has e=1, c=h=0 and g+j=1; the two-by-two matrix with only its upper-right entry d nonzero has e=1, c=1, h=0, g+j=0. An [integer check](evidence/bordered-cross-and-packet.py) tests (1) for all 6,561 two-by-two matrices with entries from −4 through 4 at each b=1,2,3, and checks the two residual valuation consequences of (3) for mixed nil-chain examples at multiple precisions ([receipt](evidence/bordered-cross-and-packet.log)). These controls test the formulas and do not constitute a formal proof.

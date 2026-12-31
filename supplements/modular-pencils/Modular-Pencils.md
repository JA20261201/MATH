# Exact congruence-lift ranks of regular 2×2 matrix pencils

Research note — written proof, not peer reviewed or Lean-formalized. This is a separate application of elementary rational/p-adic factor approximation, distinct from the four-slot weighted CRT results. The matrix-pencil rank criterion and square classes are classical; the statement here is the minimum over **every integral congruent lift**, with explicit prime-power conditions. No priority claim.

## 1. Local-global rank for fixed residues, with no height bound

For an integral d-way tensor T and integer Q≥2, put

    ρ_Q(T) = min { rank_QQ(X) : X integral, X ≡ T (mod Q) }.

For p^ν exactly dividing Q, let ρ_p,ν(T) be the minimum CP rank over Q_p of a tensor X_p with entries in Z_p and X_p≡T mod p^ν. Then

    ρ_Q(T) = max_{p^ν || Q} ρ_p,ν(T).

Proof: a rational decomposition maps to each Q_p, giving ≥. Conversely, set r equal to the maximum. At each p choose a local length-r decomposition, pad with zero factors, and write its factors v_{p,j,k}∈Q_p^{n_k}. Choose e_p≥0 so that all coordinates are in p^{−e_p}Z_p and put D=∏_{p|Q}p^{e_p}. In each coordinate choose integral factors w_{j,k} by CRT satisfying w_{j,k}≡D v_{p,j,k} mod p^{ν+d e_p}. Multiplication and addition preserve these congruences. Hence Y=∑_j ⊗_k w_{j,k}≡D^d T mod p^{ν+d e_p} at every p|Q. In particular D^d divides Y entrywise and X=Y/D^d is integral, congruent to T modulo Q. Its displayed rational decomposition has length r. No constraints on height were imposed. This argument uses only elementary CRT and finite-precision approximation of factor coordinates. It does not equate rational rank with complex rank or complex border rank.

## 2. All moduli: regular two-by-two pencils

Let T have integral 2×2 slices M_0,M_1 and assume gcd(det M_0,Q)=1. For each p^ν||Q, form N=M_0^{-1}M_1 mod p^ν. Set t≤ν to be the largest integer for which N is scalar modulo p^t. If t=ν, this local prime is good. Otherwise m=ν−t≥1 and modulo p^m define

    H = p^{-t}(N-N_11 I) = [[0,b],[c,d]],

so at least one of b,c,d is a p-unit. Division here means division of the indicated residues after cancellation, not inversion of p. Call the local prime good according to the following explicit rules:

* p odd: d²+4bc is a square in Z/p^m Z (zero allowed).
* p=2, d odd: bc is even.
* p=2, d even, m=1: always good.
* p=2, d even, m≥2: (d/2)²+bc is a square in Z/2^m Z (zero allowed). This expression is well-defined: changing d by 2^m changes its divided square by a multiple of 2^m for m≥2.

**Theorem.** The least rational CP rank of an integral lift is 2 if every prime is good and 3 otherwise. For the identical congruence class, the least complex ordinary and complex border ranks are always 2. Thus the local rational obstruction does not imply a complex-rank obstruction.

Example: take M_0=I_2, M_1=[[0,1],[2,0]], and Q a multiple of 3. The residue discriminant 8 is nonsquare mod 3; every rational lift has rank at least 3, attained, while the literal pencil already has complex rank 2. For Q=7 the two roots split mod 7, hence a rational rank-2 integral lift exists. At Q=2, M_1=[[0,1],[1,1]] gives bc odd and d odd, so all rational lifts have rank 3 although their minimum complex rank is 2; the mod-2 value of the discriminant alone would miss this obstruction.

## 3. Proof of the local rules

For any field K of characteristic zero and invertible first slice M, strip M from both slices. The CP rank of (I,N) is 2 iff N is diagonalizable over K. Indeed a two-term representation of the invertible first slice forces both left/right factor lists to be bases and both first-slice coefficients nonzero. Normalizing the first slice to I shows N is similar to a diagonal matrix. Conversely simultaneous diagonal form provides two terms.

Every such pencil has K-rank ≤3: scalar N has rank 2; a nonscalar N has a cyclic vector and is similar to [[0,−δ],[1,τ]], where δ=det N, τ=tr N. The resulting bilinear evaluation (sI+tN)(u,v)^T is computed from exactly three scalar products A=su, B=tv, C=(s+t)(u+v), with outputs A−δB and C−A+(τ−1)B. This is a three-term CP decomposition. The first slice gives rank≥2.

At any prime p|Q, every local lift has first slice invertible in Z_p, and normalization gives all possible N lifting its residue (fix M and choose second slice MN). Scalar depth t<ν is stable. For a nonscalar N subtract its actual (1,1) entry and divide by p^t; the resulting primitive [[0,b'],[c',d']] has the specified residues and diagonalizes iff its discriminant Δ'=(d')²+4b'c' is a nonzero square in Q_p. If t=ν, one can choose a scalar or a split diagonal lift. When t<ν, the normalized lift is nonscalar; repeated eigenvalue cannot be diagonalizable. Adding the scalar and multiplying by p^t preserve the diagonalizability test.

For odd p, a nonzero mod-p^m square value of Δ has even valuation, with square unit mod p, so every representative of that residue is a nonzero p-adic square. If Δ≡0 mod p^m, one of b,c must be a unit (otherwise d is a unit and Δ≠0 mod p). Fix that unit and d, choose an integer r≠0 divisible by p^m, then solve the other entry by c'=(r²-d²)/(4b) or the symmetric formula. It is p-integral and congruent to its target; Δ'=r². Conversely every p-adic square integral Δ' reduces to a square mod p^m.

For p=2 and d odd the discriminant is odd. Every lift has Δ'≡1+4bc mod 8 since an odd square is 1 mod 8. The standard criterion for odd squares in Z_2 is residue 1 mod 8. This proves both directions. For d even, at least one of b,c is odd. Then Δ'/4=(d'/2)²+b'c' and is a square iff Δ' is. At m≥2 its residue mod 2^m is fixed; at m=1 it is some residue mod 2, necessarily a square. Necessity for m≥2 follows from reduction. Sufficiency for all m is explicit: choose even representative d, odd representative of the unit among b,c, and a nonzero integer r with r²≡(d/2)²+bc mod 2^m; solve the other entry by c'=(r²-(d/2)²)/b, or interchange b,c. This uses division by an odd number only, yields p-integral congruent entries, and gives nonzero square Δ'=4r². Thus there is no unverified p=2 assumption.

The local minima are exactly 2 or 3 by the field-rank proof, and §1 gives the claimed global rational classification. Over C, retain the original integral M_0, which is invertible. For an integer parameter k replace M_1 by M_1+Qk M_0 diag(1,−1). The normalized discriminant is a nonzero quadratic polynomial in k (leading coefficient 4Q²). Select k from 0,1,2 not a root, giving distinct complex eigenvalues and an integral rank-two lift. Every lift has first slice invertible since its determinant retains a unit residue. This also bounds complex border rank below by two, hence both minima equal two.

## 4. Different invertible slice choices at different primes

The stated condition can be relaxed to a regular pencil modulo each p|Q: some F_p-linear combination of M_0,M_1 is invertible, possibly a different combination for each prime. Choose such nonzero coefficient pairs mod p and use CRT to obtain one integer pair (a,b) with these reductions. No prime dividing Q divides gcd(a,b); divide by this gcd, which is a unit at all relevant primes, to make the pair primitive. Complete it to an integral unimodular two-by-two matrix on the slice axis. Its inverse is integral, so the change gives a bijection between integral congruence classes and preserves rank over Q, Q_p and C. The transformed first slice satisfies the hypothesis of §2. For a binary homogeneous quadratic over a finite field F_p the determinant polynomial is nonzero iff it has a nonzero evaluation somewhere on P¹(F_p): a nonzero degree-two homogeneous form has at most two projective roots and p+1≥3. Thus it suffices for the determinant polynomial to be nonzero modulo each p. Local scalar-depth computation can be done using different invertible first slices without affecting the local minimum.

## 5. Scope, examples and reproducibility

The congruence conditions are completely local and the construction permits unbounded corrections, unlike critical-height problems. They do not classify pencils whose determinant polynomial vanishes identically modulo at least one prime dividing Q, or rational border rank defined in a nonstandard topology. For the lower-rank method, standard field pencil results are related to Grigoriev–Ja'Ja'; see “An algorithm for the non-identifiability of rank-3 tensors”, https://doi.org/10.1007/s40574-023-00352-0 (regular-pencils discussion), and David Ganz, https://hexagonmath.org/pdf/2612.09258v1#page=56 (comparison of rational pencil rank and arithmetic complexity). These are adjacent references, not evidence establishing novelty for this classification. Search exact congruence-lift / p-adic-pencil combinations before any priority claim.

The companion checker tests the residue cases, exact rational square-producing lifts and two finite special families. The proof, not the diagnostic count, is the universal argument. An independent reviewer rechecked the general p-adic gluing, the p=2 depth and square-class cases, the field rank 3 upper and the rational/complex separation.

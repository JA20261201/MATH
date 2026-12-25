# A prime-power/composite dichotomy for pair replacement at matched precision

Independent written mathematics, not Lean-verified and not peer reviewed. This is a necessary bound for a specific (but unrestricted-coefficient) rank-saving mechanism, not a lower bound on every CP decomposition of a full OA. The composite construction is a genuine CP-rank upper witness in the original arithmetic model.

## Setup

Let C be a projection-injective code of length 2k, k≥2, and T its indicator. Fix two codewords u,v; their Hamming distance D≥k+1≥3. The mixed binary cube consists of words obtained by choosing the u-symbol or v-symbol in every differing mode and the common symbol in every other mode. No third codeword belongs to that cube: a mixed word agrees with u or v in at least k of the total 2k positions, so the injective projection identifies it with that endpoint.

Consider a pair replacement
  A = T−e_u−e_v + S/d,
where S is any integral tensor of complex CP rank at most one (no a priori support or coefficient-height bound). Assume A=T+QB+R/d, B,R integral, d positive integer. For each cube vertex x, identify the subset J⊆[D] where the v-symbol is chosen; on that cube
  S_J ≡ d·(1_{J=∅}+1_{J=[D]})+R_J mod dQ.
Writing E=Σ_all_words R_x², we ask whether E<d² is possible. Restrictions of S to the cube remain rank at most one, and any 2×2 rectangle obtained by assigning two disjoint nonempty groups of varying coordinates to opposite sides is an actual rank-one flattening minor. Thus its determinant vanishes identically before reduction.

## Prime-power grid: cost at least d² at matched or higher divisible precision

**Theorem.** If d=p^b for a prime p and integer b≥1, and d|Q with Q≠0, then any such pair replacement has E≥d². In particular the earlier two-atom positional rank-one mechanism cannot save energy below the deletion cost at matched prime-power precision d=Q. The minimum over this class is exactly d²: simply keep one of the two atoms with S=d e_u and delete the other.

*Proof.* Suppose E<d². As d² divides dQ, we may use congruences modulo d². Define the real scaled residue tensor on the cube
  U_J = d·(1_{J=∅}+1_{J=[D]})+R_J.
Its two endpoint values s0=U_∅ and sf=U_[D] lie strictly between 0 and 2d, since each |R_J|<d. Hence each actual S endpoint (integral and congruent modulo d² to this positive value) is nonzero and has p-adic valuation at most b. Indeed p^(b+1)≥2d and b<2b, so valuation of its residue is faithfully inherited. Every mixed cube entry is nonzero because the rank-one factor representation must use nonzero values at all endpoint symbols. Rank-one products for complementary subsets give
  S_J S_[D∖J] = S_∅ S_[D].
Thus all cube entry valuations are nonnegative integers and each complementary pair sums to L≤2b.

**Case 1: L=2b.** Both endpoint valuations equal b, and their positive representatives s0,sf∈(0,2d) divisible by d must equal d (zero endpoint residuals). For a proper nonempty J, if the valuation of S_J is at least b, then R_J is divisible by d via congruence, and |R_J|<d forces R_J=0. It follows S_J divisible by d² and its valuation is at least 2b. In each complementary off pair at least one valuation is at least b, so the two values are precisely {0,2b}. The valuation function on cube vertices is affine-additive: because S endpoints and all local factors are nonzero, S_J/S_∅ is the product of singleton ratios S_{i}/S_∅ for i∈J. All ratios are rational numbers since S has integer entries. Hence valuation equals b+Σ_{i∈J}η_i, with η_i=±b from the singleton vertices, and Σ_iη_i=0 from the far endpoint. This is impossible for D≥3: among D signs two are equal, so their two-element subset has valuation −b or 3b (a proper nonempty subset), contradicting its required value 0 or 2b.

**Case 2: L<2b.** Every off cube entry has valuation≤L<2b because its complementary entry is integral. Consequently every off residual R_J is nonzero (a zero residual would make S_J divisible by d²).

Normalize U/d. Write a=U_∅/d=1+e (e=R_∅/d), and for proper nonempty subsets write w_J=R_J/d. All these off values w_J are nonzero. Total square residual energy divided by d² is less than 1.

Every rectangle with four off entries has determinant zero over the reals: its determinant is an integer by the congruence of U to S mod d², and its absolute value is at most half the squared Frobenius norm of its four entries, hence less than 1/2. In particular, for any triple distinct i,j,l, put s_i=w_{i}, s_j=w_{j}, s_l=w_{l} and t_ij=w_{ij}, t_il=w_{il}, t_jl=w_{jl}. The rectangle obtained by varying coordinate i and comparing columns {j},{l} gives s_j t_il=s_l t_ij; varying coordinate j similarly gives s_i t_jl=s_l t_ij. Thus the three ratios t_ij/(s_i s_j), t_il/(s_i s_l), t_jl/(s_j s_l) are one common nonzero scalar.

Each of the three origin rectangles has actual normalized determinant
  Δ_ij = a t_ij−s_i s_j,
  Δ_il = a t_il−s_i s_l,
  Δ_jl = a t_jl−s_j s_l,
an integer by the congruence. All three are zero simultaneously, or all are nonzero, by the common ratio and the fact that singles are nonzero. We exclude the latter. Put T2=t_ij²+t_il²+t_jl² and S2=s_i²+s_j²+s_l². These six distinct off coordinates and the origin give e²+T2+S2<1. The triangle inequality, Cauchy-Schwarz and Σ_{pairs}|s_i s_j|≤S2 give
  Σ_{pairs}|Δ_ij| ≤ (1+|e|)√(3T2)+S2
                   ≤ √3 (1+(1−S2)/2)+S2
                   ≤ √3+1 <3.
Here √T2≤1 and |e|√T2≤(e²+T2)/2; the expression linear in S2 is increasing on [0,1]. This contradicts three nonzero integers each of modulus at least one. Therefore every pair determinant is zero, since any pair is contained in a triple (D≥3). Exactly the same argument, exchanging endpoints, makes every corresponding far-end pair determinant zero.

We recover the full rank-one factorization of U/d over the reals. Origin pair identities give w_{ij}=s_i s_j/a. For any proper subset J of size at least three, choose distinct i,j∈J and let K=J∖{i,j}, nonempty. All four cube entries K, K∪{i}, K∪{j}, J are off, and their real determinant is zero. Inducting on |J| therefore gives
  w_J = (∏_{i∈J} s_i) / a^(|J|−1).
Every entry used as divisor is nonzero. Finally let f=U_[D]/d. For distinct i,j, the far-end pair determinant equals zero:
  f w_[D∖{i,j}] = w_[D∖{i}] w_[D∖{j}].
Since D≥3, the term on the left multiplying f is nonzero and off. Substituting the established factorization shows f=∏_i s_i/a^(D−1). Thus U/d is an actual real rank-one tensor on the full cube, including both endpoints.

Take a balanced or unbalanced split of the varying coordinates into any two nonempty groups. The selected 2×2 flattening on the two endpoint restrictions is rank one for U/d and the identity for the two-point target. A unit vector in the nullspace of the former is mapped to itself by the identity, so the squared Frobenius error of this selected matrix is at least one (extend the vector to an orthonormal basis). This contradicts total E/d²<1. Both cases impossible. QED.

**Scope.** Only the congruence modulo d² and actual rank-one cube identities were needed, so this result does not assume a particular positional lift and also allows S with arbitrary integer entries off the cube. It excludes low-energy replacement of two atoms by one at matched prime-power precision, not arbitrary collective changes to the tensor. It is independent of the stronger general matrix lower bounds at higher prime precision.

## Composite grids: infinite actual matched-precision saving family

**Theorem.** For every integer a≥2 take b=a+1 and d=Q=ab. For any projection-injective code C with n≥2 and every integer 1≤j≤floor(n/2), there is an admissible tensor of CP rank at most n−j and integer residual energy exactly j(2d+1)<jd². This includes complete index-one orthogonal arrays. For fixed j, the energy divided by jd² tends to zero as d grows along these composite grids.

*Proof for one pair.* The modulus dQ=d²=a²b². Since gcd(a,b)=1, choose integers l,m with
  a^{2(D−1)} l ≡ 1 mod b²,
  b^{2(D−1)} m ≡ 1 mod a²,
using the ordinary multiplicative inverses (e.g. least positive residue representatives). Define the integer rank-one tensor S by delta factors on the common symbols and zero on all unused symbols. On D−1 varying coordinates use two-symbol coefficients (a²,b²); on the last use (a² l,b² m). Then the two endpoint entries are
  S_∅=a^{2D}l ≡a² mod a²b²,
  S_[D]=b^{2D}m ≡b² mod a²b².
Every mixed offword entry contains both a² and b² as factors, so is zero modulo d². Taking R_∅=a²−d=−a and R_[D]=b²−d=b, R=0 elsewhere, we have integral B=(S−d e_u−d e_v−R)/(dQ), including all coordinates off the cube (where the numerator vanishes). The pair replacement has CP decomposition of length n−1 and energy a²+b²=2d+1<d² since d≥6. No exact rank claim is made: it might be even lower.

*Disjoint pairs.* Select j disjoint pairs of codewords and apply the same construction with common d,Q (the factors l,m may depend on their distances). Delete the 2j original coordinate atoms and add j integer rank-one atoms divided by d. Congruence residuals are supported only on the disjoint endpoints, so they add with exactly the stated energy; correction tensors add integrally even if their mixed cubes overlap. This gives a genuine rank-at-most n−j lift as claimed.

For the explicit full ternary order-four OA C={(i,j,i+j,i+2j):i,j∈F_3}, choose u=(0,0,0,0), v=(0,1,1,2), D=3, a=2,b=3,d=Q=6. One can take factors (16,9),(4,9),(4,9) on the varying modes. The endpoints are 256≡4 and 729≡9 mod36; all offwords are multiples of36. The residuals −2,+3 give E=13<36 and a concrete tensor of CP rank at most eight. The exact test script checks this as well as disjoint-pair versions for a range of a values.

**Meaning and caveats.** The prime-power restriction is necessary for the stated deletion-optimal pair theorem. The composite construction gives arbitrarily cheap rank savings at matched precision for whole code classes, not merely feasible matrix profiles. It uses Chinese remainder arithmetic (coprime prime-power components can choose different endpoint behavior), and unrestricted integral divisible corrections. It does not produce a rank-saving example at matched prime-power precision, nor assert the global spectrum or novelty of Chinese remainder methods.

**Stronger rank-one scope.** The prime-power proof used only that the restriction of S to the cube of the chosen two codewords has rank at most one and is congruent there to the two-point target plus R. It therefore proves two additional statements verbatim. First, if |C|≥2, no admissible A itself has CP rank at most one under E<d² (take S=dA). Second, replacing *any* subset of at least two original coordinate atoms by one arbitrary rank-one S/d, leaving the other atoms unchanged, cannot achieve E<d²: choose any two words among the merged subset and restrict to their cube, which contains no third original word. The other atoms vanish there. These two statements also cover border rank one, whose locus equals the closed rank-at-most-one locus defined by flattening minors. They do not imply CP lower bounds higher than two on arbitrary lifts.

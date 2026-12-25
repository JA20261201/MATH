# Dimension-free precision criterion and a rigidity condition for optimal residuals

JA20261201 and GPT · Independent research, unreviewed preprint.
Independent ordinary mathematical proof, not Lean formalized or peer reviewed.

## Setup and exact all-order spectrum under enhanced precision

Let k≥2 and C be a finite code of length 2k whose projection onto any k coordinates is injective (in particular, minimum Hamming distance at least k+1 suffices). The coordinate alphabets may differ, and the code may be full or partial. Let n=|C| and T its indicator. Fix a positive integer d and integer Q, and consider complex tensors A in the arithmetic model
  dA=dT+R+dQB,  R,B integral.
Write E=Σ_x R_x². Suppose p is a prime, e≥0, p^e divides W=dQ, and
  p^e > d(d+1)^E.                                             (1)

Then for every balanced cut I its selected code-indexed minor, before multiplication by d, has rank at least
  n−floor(E/d²).
In particular CP rank(A) and complex border CP rank(A) are at least this number.

*Proof.* The mixed-coordinate map from ordered codeword pairs is injective, and the selected minor of T is the identity. The scaled minor of A is
  S+W K,  S=d I_n+F,
for integral K and F the residual entries at the selected mixed words. Its squared Frobenius energy E_I=Σ F_ab²≤E.

We first prove that rank(S+WK)≥rank(S). Form the undirected graph on codeword indices, putting an edge between distinct indices i,j when F_ij or F_ji is nonzero. Its components make S block diagonal. For each component with energy E_c (including all its diagonal residuals) and size n_c, n_c≤E_c+1: a connected graph on n_c vertices has at least n_c−1 distinct edges, each charged by a distinct nonzero integer entry. This includes isolated zero-energy vertices. Let r_c denote the rank of S_c. Choose an invertible square subminor M_c of size r_c, allowing the empty minor if r_c=0. Hadamard's inequality and the row absolute-sum bound give
  1≤|det M_c|≤∏_{selected rows i}(d+Σ_j|F_ij|).
For a nonnegative integer u, 1+u/d≤(1+1/d)^u by the binomial theorem, and |F_ij|≤F_ij². It follows that
  |det M_c|≤d^{r_c}(1+1/d)^{E_c}≤d(d+1)^{E_c}≤d(d+1)^E.
Select the corresponding rows and columns simultaneously in S and S+WK. The unperturbed selected square matrix M is block diagonal with blocks M_c (ordering rows and columns separately if necessary); its size is Σ r_c=rank(S). Although the product determinant may have high p-adic valuation, the valuation of each individual block determinant is less than e by (1). The adjugate formula shows every entry of W M_c^{-1} is in p Z_(p) (the rationals with denominator prime to p, multiplied by p). Thus W M^{-1}K' lies entrywise in p Z_(p), for any corresponding correction submatrix K'. Its sum with the identity has determinant 1 modulo p, so is nonsingular over Q. Since M is invertible, M+W K' is nonsingular, proving rank(S+WK)≥rank(S). The argument holds also when every block rank is zero.

Now S is a real matrix. If its nullity is l, take an orthonormal real basis v_1,...,v_l of ker S and extend to the full real vector space. Then F v_i=−d v_i for 1≤i≤l. Frobenius invariance under orthogonal basis changes gives
  E_I=||F||_F²≥Σ_{i≤l}||Fv_i||²=d² l.
Therefore rank(S)≥n−floor(E_I/d²)≥n−floor(E/d²). Since any CP decomposition of length r bounds every selected matrix rank by r, the ordinary CP bound follows. The complex determinantal variety of matrices of rank≤r is closed, so the same lower bound applies to complex border CP rank. QED.

In particular for j=1,...,n the following sufficient criterion is independent of n, order, and alphabet size:
  p^e | dQ,   p^e > d(d+1)^(j d²−1).                          (2)
If a CP or complex border CP rank reduction of at least j had E<jd², then (1) would hold because E is integral. This contradicts the bound above. Conversely deleting j support cells by setting R=−d on them and zero elsewhere, B=0, gives energy jd² and a tensor of exact CP and border CP rank n−j: use its coordinate decomposition and selected identity minor. Thus the minimum energy is exactly jd² under (2). For all j≤J≤n, one modulus satisfying (2) at J suffices for the entire spectrum up to J. This trades arithmetic precision for uniformity of distance, and can apply even to full orthogonal arrays where single-cell visibility is identically one. It is a sufficient condition only; no assertion of a sharp modulus threshold, and no bound at a fixed matched-grid precision is implied.

## Equality rigidity and nondeletion obstructions

Assume the slightly stronger threshold p^e>d(d+1)^(jd²), and suppose an admissible A has E=jd² and ordinary or complex border CP rank at most n−j. At every balanced cut, rank(S+WK)≤n−j while the argument above proves rank(S)≥n−j. Thus nullity(S)=j and equality holds in E_I≥jd². In particular E_I=E, so every nonzero residual coordinate occurs in every cut. The orthonormal basis proof of Frobenius inequality at equality shows F vanishes on the orthogonal complement of ker S and is scalar −d on that kernel:
  F_I = −d P_I,
where P_I is an actual real orthogonal projector of rank j for each selected minor. All cuts share their diagonal residuals R_c (c∈C). Therefore trace gives
  Σ_{c∈C} (−R_c)=jd,  −R_c≥0.
Let C'={c∈C:R_c<0}. A projector with zero diagonal entry has zero row and column there, since P_ii=||P e_i||². Consequently any off-code word x with R_x≠0 must splice two distinct members of C' in every balanced cut. In other words it has full visibility relative to the active code C'. Each active diagonal is an integer of magnitude at least one, so |C'|≤jd.

This is a necessary condition on R, not a sufficient condition on the CP rank of the resulting tensor; it places no uniqueness claim on the correction B. It has the following independent consequences.

* If every coordinate alphabet has at most k symbols, no off residual can have full visibility by the previous full-visibility alphabet obstruction (Visibility-Code-Rate-Bridge.md). Thus every F_I is diagonal, and a diagonal projector has entries zero or one. Hence R consists of j actual deletions, even though the original visibility upper bound may be weaker than 1/d² in this finite dimension.
* More generally, any off residual of full visibility on C' must be assigned to at least one distinct ordered endpoint pair at every balanced cut. A fixed pair contributes at most C(k−1,floor((k−1)/2)) cuts: there are at most k−1 common agreement positions and admissible cuts choose a prescribed-size subset thereof. Therefore if
  jd(jd−1) C(k−1,floor((k−1)/2)) < C(2k,k),
nondeletion is impossible regardless of alphabet. This also proves pure deletion for fixed j,d and sufficiently high order under the precision condition.
* At j=1 there is a stronger structural obstruction. Each P_I has rank one, so its (a,b) entry is nonzero precisely when both a,b∈C'. Consequently for each balanced cut, X={x:R_x≠0} is exactly the Cartesian product of the projected sets of C' on the two halves. In particular X is closed under splicing at every balanced cut. For any coordinate i there exist two balanced cuts S,T with S∩T={i}: take one cut containing i, then take i and k−1 coordinates outside it. For x,y∈X, first splice y on S and x elsewhere, then splice the result on T and x elsewhere. This replaces only coordinate i of x by y_i, so X is closed under single-coordinate replacements. It follows X=∏_i X_i, where X_i is its nonempty coordinate value set, since arbitrary choices can be assembled one coordinate at a time. As the k-projection of C' is bijective onto the corresponding projection of X, every product ∏_{i∈I}|X_i| for |I|=k equals |C'|. Swapping a single coordinate in I shows all |X_i| have one common value h', and |C'|=(h')^k. Thus C' itself is an index-one strength-k array over these subalphabets. If h'=1, then X=C' contains one word and the residual is pure deletion. If h'>1, fix any k−2 coordinates of C' (arbitrary fixed symbol values) and remove them. The remaining array has (h')² rows and k+2 coordinates, every two-coordinate projection bijective. The space of centered real functions on its rows has dimension (h')²−1. For each coordinate the centered functions depending only on that coordinate form a subspace of dimension h'−1; pairwise projection bijectivity makes these k+2 subspaces mutually orthogonal. Hence (k+2)(h'−1)≤(h')²−1, so h'≥k+1. Therefore nondeletion at j=1 requires d≥|C'|≥(k+1)^k. In particular, if d<(k+1)^k, the unique form of any optimal one-loss residual is deletion of a single support cell. The cell itself may vary. This equality argument alone only supplies a necessary condition; the next section constructs actual nondeletion witnesses.

The determinant bound, Hadamard inequality, and the real Frobenius rank inequality are standard. The graph-local argument gives a precision criterion independent of support size even with arbitrary integral corrections; the equality argument makes the simultaneous flattenings impose shared projector geometry. Neither statement claims an optimal arithmetic threshold or a new general result about real orthogonal projectors in isolation.

## A genuine dense optimizer and sharpness of the one-loss obstruction at k=2

The preceding projector profile alone does not imply attainable rank loss. The following separate Fourier construction supplies actual admissible tensors and proves that pure-deletion classification cannot extend to arbitrary d.

Let h be a prime power for which a linear MDS code C of length 2k and dimension k exists over F_h, for example h≥2k−1 using evaluations at 2k distinct projective coordinates of polynomials of degree at most k−1, with infinity evaluation equal to the coefficient of z^(k−1). Then n=h^k, and every projection onto k coordinates is a linear bijection. Equip F_h with a nontrivial additive character χ, e.g. χ(u)=exp(2πi Tr(u)/p) for characteristic p. Use the normalized one-coordinate Fourier matrix h^(−1/2)χ(uv) (with either consistent sign convention), which is invertible by additive character orthogonality. Its tensor product over 2k coordinates gives
  𝓕(T)(y) = h^(−k) Σ_{c∈C} χ(Σ_i c_i y_i) = 1_{C^⊥}(y).
Indeed the sum of a nontrivial character on C is zero (translation by an element on which it is nontrivial), and the sum of the trivial character is |C|=h^k. Here C^⊥ consists equivalently of linear dot-product orthogonal codewords: if a dot product is nonzero, scalar multiplication of c yields a nontrivial character value. The dual also has dimension k and projection-injective onto any k coordinates: if a dual word vanishes on k positions, its remaining support lies in some set I of k positions; projection C→F_h^I is surjective, and orthogonality to C therefore forces all those remaining dual entries to be zero.

Let J be the all-ones tensor on F_h^{2k}. Its transform is h^k δ_0=n δ_0, since each one-coordinate all-ones vector transforms to sqrt(h) at zero and zero elsewhere. Thus for
  A=T−J/n,
the Fourier transform is exactly 1_{C^⊥∖{0}}. Invertible changes of coordinates separately in each tensor mode preserve ordinary and complex border CP ranks. The transformed tensor has CP rank exactly n−1, and its border rank is the same: use the coordinate decomposition and the selected identity minor. Consequently A has both ranks exactly n−1.

For any positive integer d divisible by n, set B=0 and R=−(d/n)J. This is an admissible integral residual at any correction modulus Q and has
  Σ_x R_x²=h^(2k)(d/n)²=d².
It is nonzero at every word, not only codewords. Under the high-precision criterion (2) it is a genuine dense minimizer of the one-loss energy. In fact it satisfies the arithmetic lift independently of Q; no high-precision bound is necessary for the construction itself, only for proving minimality. At d=n all the grid residual entries equal −1. At k=2,h=3 choose C={(a,b,a+b,a+2b): a,b∈F_3}, n=d=9. The threshold d≥(k+1)^k just proved is attained: A has exact CP rank eight and E=81. This does not assert sharpness of that d threshold for every k, since the required arrays might not exist at h=k+1.

More generally, suppose a larger projection-injective code contains such a linear full subarray C' on per-coordinate subalphabets, labelled by F_h via coordinatewise injections. Extend J' (its product-alphabet all-ones tensor) by zero outside that subalphabet product. Then the same construction applied to 1_{C'} and padded by zero, plus the coordinate atoms of C∖C', shows
  A=T−J'/|C'|
has ordinary CP rank at most |C|−1, with E=d² when d is divisible by |C'|. The high-precision theorem proves exactness under (2). For the embedded subarray no new algebraic hypothesis is imposed on the ambient code; it need only contain the indicated subarray, and padding cannot increase the CP decomposition length.

The Fourier/dual-code identity and extended Reed–Solomon (projective polynomial evaluation) construction are standard. The contribution here is an exact dense residual witness in the two-error arithmetic model, showing that the projector equality obstructions have a genuine CP-theoretic alternative to deletion. No priority claim is made for elementary Fourier identities.

Classical source context: I. S. Reed and G. Solomon, [Polynomial Codes Over Certain Finite Fields](https://doi.org/10.1137/0108018), 1960, introduces polynomial evaluation codes; F. J. MacWilliams, [A Theorem on the Distribution of Weights in a Systematic Code](https://doi.org/10.1002/j.1538-7305.1963.tb04003.x), 1963, is foundational dual-code Fourier context. The exact character identity and projective extension used above have been proved directly here. Supplementary exact checks: [check_fourier.py](new-evidence/check_fourier.py) verifies every balanced projection and character sum for (h,k)=(3,2),(5,3), and the integer grid energy; these checks corroborate the algebraic proof.

### Multiple Fourier deletions with genuine integer residuals

The same argument works with any subset S⊆C^⊥ of size j in place of the single zero word. Namely put
  A=T−𝓕^{-1}(1_S).
It has exact ordinary and complex border CP rank n−j, because its transform is precisely the remaining dual code indicator. The inverse Fourier correction at a coordinate x is
  U(x)=n^{-1} Σ_{y∈S} χ(−Σ_i x_i y_i).
When the right-hand side is real and dU(x) is integral at every coordinate, choose R=−dU and B=0. Unitarity (Parseval) gives E=d²Σ_x|U(x)|²=jd², so this achieves the exact minimum under (2). Here are three concrete integrality mechanisms:

1. In characteristic 2 the chosen additive character takes values ±1, so all S qualify whenever n|d, for every j. For example there are suitable linear MDS codes over F_{2^m} whenever 2^m≥2k−1.
2. In characteristic p>2, take S stable under multiplication by every nonzero element of the prime field F_p. Each nonzero scalar orbit contributes to the character sum either p−1 (for a zero trace pairing) or −1 (otherwise), and the possible zero word contributes 1. Thus n|d again suffices; possible j are unions of these orbit sizes p−1 and the singleton zero. This does not assert integer residuals for arbitrary S in odd characteristic.
3. If S is an additive subgroup of C^⊥ of size j, then its finite character sum equals j exactly on its additive annihilator S^⊥ (under the trace pairing) and zero elsewhere. Hence U=(j/n)1_{S^⊥}, which is real and gives integral R under the weaker divisibility n|dj. The annihilator has size h^(2k)/j=n²/j, so the energy is also directly (dj/n)²(n²/j)=jd². For 1≤j<n this annihilator strictly contains the original code (which has n points), and the residual includes genuinely off-support coordinates. For instance for the ternary k=2 example take any one-dimensional linear subspace of the dual, j=3, d=3. The annihilator consists of 27 words, R=−1 on all 27, and rank is exactly six (ordinary and complex border); energy 27. This lower d does not contradict the d≥(k+1)^k necessary condition for the one-loss case j=1. For j=n the entire dual is deleted and A=0, giving pure deletion.

These are actual admissible CP witnesses at every correction modulus, not just matrix-projector profiles. Their global optimality is asserted only in a range where the energy lower bound applies.

[Exact Fourier replay](new-evidence/check_fourier.log) includes the ternary subgroup loss j=3 and all sixteen deletion sizes plus zero in the four-element-field example; exact projector identities also hold on all six ternary cuts. These are actual CP constructions justified by the transform proof, and the entire high-precision determinant and projector/Fourier analysis is ordinary mathematics, not a Lean claim.

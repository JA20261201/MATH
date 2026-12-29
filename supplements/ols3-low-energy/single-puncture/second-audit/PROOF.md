# Exact punctured OLS3 thresholds at every integer modulus

**Independent recovered research certificate, not peer-reviewed.** Rebuilt after the original cloud scratch was lost. The previous frozen archive named OLS3-punctured-uniform-thresholds-private.zip had recorded SHA-256 40a85d1ab75799e61ae24115281b3b40d4f78733db9d2445776b5f2c1dd2b1c8. These are newly reconstructed bytes and fresh exact computations, not a byte-for-byte recovery of that archive. The mathematical certificate is self-contained.

## Statements and scope

Take a,b,c,d in {0,1,2}, with T_abcd=1 exactly when c≡a+b and d≡a+2b (mod 3), and otherwise 0. Index the 81 coordinates by 27a+9b+3c+d. For target S and integer Q≥2, consider integer tensors

    X = R + Q S + Q² B,             E(R) = Σ R_i².

There is no bound on B.

For every Q≥2 and every deleted codeword p, if S=T−e_p and E(R)≤3, then complex border CP rank(X)≥6. At energy budget 4 the minimum ordinary and complex border CP ranks are both exactly 5. Thus the least residual energy allowing rank≤5 is four.

For every Q≥2 and every pair of distinct codewords p,q, if S=T−e_p−e_q and E(R)≤3 then complex border CP rank(X)≥5. At budget 4 the minimum ordinary and complex border ranks are both exactly 4. Thus the least residual energy allowing rank≤4 is four.

All the upper constructions are completely real; all the lower bounds hold even in complex border rank. Hence the same minima hold for ordinary real rank and real Euclidean border rank. These statements do not assert a full-target general-modulus classification or any world-priority claim.

## 1. Reduction to finitely many signed support profiles

The four linear forms a,b,a+b,a+2b represent all four one-dimensional directions in the dual plane over F3. Invertible affine transformations of the parameter plane act on the four forms by slot permutation, nonzero scaling modulo3, and independent coordinate translation. The resulting action preserves the grid equation, integer energies and both rank types. It is transitive on ordered distinct pairs: translate the first to the required origin, then map a nonzero difference vector to another by an invertible linear map. For the one-deletion lower proof, normalize the deletion to flat index 0. For the two-deletion lower proof normalize it to 31=(1,0,1,1) and 62=(2,0,2,2).

Use the three balanced cuts (a,b)|(c,d), (a,c)|(b,d), (a,d)|(b,c). Label each row and column by the unique codeword sharing its two coordinates, with the codeword indexed by 3a+b. Thus the cut of the unpunctured T is the identity. The cut of S is the diagonal projection P with 8 ones for one deletion or 7 ones for two; each actual lift cut is Y=M+QP+Q²C with the residual cut M and an unknown integer matrix C. Matrix rank of any integer matrix is the same over the rationals and complex numbers. On complex border rank≤r every balanced cut has rank≤r, since its (r+1)-minors are polynomials vanishing on all tensors of CP rank≤r.

For any prime dividing the integer modulus Q, the matrix P+QC has an identity minor of order rank(P) modulo that prime. This implies its rational rank is at least rank(P); rank subadditivity applied to Y−M gives rank(M)≥rank(P)−r. In the cases (one deletion,r=5) and (two deletions,r=4), therefore rank M≥3. When E(R)≤3 there are at most three nonzero entries, necessarily ±1, so each residual cut M must be a signed partial permutation matrix having exactly three pairs of distinct row and column indices. Denote its sets of used row and column labels by I,J, each of size three.

Independently permute rows and columns and multiply rows by signs to put M into a leading I_3 with zero elsewhere. In the trailing block the corresponding part of P has one signed unit position for every surviving codeword label outside I∪J. If in the one-deletion case it had at least three such positions, attach their three rows and columns to the leading three constant pivots. Dividing the last three rows of the selected 6×6 integer matrix by Q gives, modulo Q, a block lower triangular matrix with diagonal blocks I_3 and a signed permutation matrix. Its determinant is ±1 modulo Q, nonzero for *every integer Q≥2*, including composites. This is impossible when rank Y≤5. The two-deletion case is identical with two appended positions, a 5×5 minor, and rank Y≤4.

Consequently I and J jointly contain at least six surviving codeword labels, and at most six labels in total. Hence all six are distinct and nondeleted in every cut. Each residual coordinate can match a deleted codeword in at most one slot; otherwise the matching pair of coordinates would force a forbidden deleted row or column label in some balanced cut.

The three necessary cut gates are now pure exact support conditions, independent of the signs:
- One deletion 0: 48 allowed cells. All triples go through 17,296→1,248→192→8 candidates. The eight *labelled* triples, not already orbit-compressed values, are (13,46,61), (16,38,66), (17,34,78), (22,39,59), (23,51,73), (26,32,65), (35,37,48), (58,69,74).
- Two deletions 31,62: 27 allowed cells. All triples go through 2,925→96→10→2 candidates: (16,38,66), (23,51,73).

The rebuilt script exhausts those restricted support subsets by an explicit inverse of the relevant 2×2 matrix over F3, not by a presumed candidate list. It verifies the asserted counts and all lists. For each surviving support it tests all eight assignments of signs. There are respectively 64 and 16 signed inputs.

## 2. Integer secant pencil excludes all remaining signed inputs

Fix an omitted tensor slot. Let H be the tensor product of the other three three-dimensional vector spaces; its dimension is 27. For h equal to each of these observed slots, take the balanced flattening into the other two observed spaces, tensor it with the identity on observed slot h, and regroup outputs in H. The result F_h is a 27×27 map. Define the integer-coefficient linear pencil

    K(X)(u0,u1,u2)=(F0(X)u0−F1(X)u1,F1(X)u1−F2(X)u2).

The matrix dimensions are 54×81. On a nonzero simple tensor every image of F_h is a 3-dimensional subspace of H, and all three contain the same nonzero simple product of the observed factors. The difference map on the external direct sum of these images has rank at most 9−1=8. Thus rank K(X)≤8r for actual CP rank≤r, by linearity and subadditivity of matrix rank. Its minors are polynomials, so this also holds for complex border CP rank≤r. No sufficiency of the pencil is assumed.

For each of the finite signed residuals in §1, omit its constant slot (listed and checked by the script). Write A=K(R), L=K(S), so

    K(X)=A+QL+Q² K(B).

Exact integer row/column operations (swaps, signs, integral multiples) carry A to diag(I_24,0), and are applied simultaneously to L. The derivative trailing block has 18 unit pivots for all 64 one-deletion profiles, or 10 unit pivots for all 16 two-deletion profiles. Transform the derivative block by integral operations within trailing rows and columns only; this preserves the leading constant identity. Select the resulting 42×42 or 34×34 minor. Divide its final 18 or10 rows by Q. All entries are integers, and modulo Q the determinant is the determinant of the block lower triangular matrix with both diagonal blocks identity. It equals 1 modulo Q, hence is nonzero for *all* integer Q≥2 regardless of B.

Thus rank K(X)≥42>5·8 in the one-deletion case and rank K(X)≥34>4·8 in the two-deletion case, contradictions.

### Independent original-minor checking

The verifier does not rely solely on the unit-pivot code's row operations. It records original row/column permutations and reconstructs the selected original 24×24 submatrix A00. Exact Bareiss determinant computation verifies |det A00|=1, checks that its computed rational inverse is integral, and checks both inverse products exactly. With U=A00^−1 A01 and V=A10 A00^−1, it checks A11=V A01. Thus integral left/right triangular block changes take A to diag(A00,0).

For L partitioned into the original reordered blocks Lij, the transformed trailing derivative is

    D = L11 − V L01 − L10 U + V L00 U .

The specified 18×18 or10×10 submatrix of D has determinant ±1, again by exact Bareiss computation. These are explicit integer unit minors after *integral* transformations; no inverse of a nonunit modulo Q was used. After dividing trailing rows by Q the selected minor of the true K(X) is nonzero modulo Q for every Q≥2. The newly generated JSON records every chart and every verified determinant sign. This dual check reconstructs certificates rather than relying on numerical rank or finite-modulus sampling.

## 3. Rank at budget four, directly by cuts

One deletion: if complex border rank≤4 at budget E≤4, then rank(P)=8 and rank(M)≥4. A cell of magnitude2 would use the whole energy budget and give rank(M)≤1, so exactly four signed unit cells occupying distinct rows and columns are required. By the same argument as §1, even one surviving P unit outside their used row/column labels produces, after dividing the fifth row by Q, a unit 5×5 determinant. Thus their eight row/column labels are distinct and nondeleted. Every occupied cell has at most one zero. On the same 48 allowed cells, four-subset enumeration gives the exact counts 194,580→456→14→0. Therefore complex border rank≥5.

Two deletions: if complex border rank≤3 at budget E≤4 then rank(P)=7 forces rank(M)≥4, hence M again is a four-cell signed partial permutation. Its four constant pivots alone produce a 4×4 minor of X of determinant ±1 modulo Q, contradiction.

These prove the rank bounds at budget four directly, without assuming any additional full-target theorem.

## 4. Uniform real upper bounds, all integer moduli

This upper construction was obtained separately by the uniform-quartic research lead. It is included to make the combined threshold result logically complete and independently checked by the rebuilt script.

Delete words 0 and 62. In the rank-four free commutative algebra over Z having basis 1,B,A,AB and relations A²=Q², B²−B+1=Q², let λ extract the coefficient of A. Use factors indexed by the four original ternary slots:

| slot | 0 | 1 | 2 |
|---|---|---|---|
| a | Q(B−1) | 1 | A |
| b | QA | 1 | B |
| c | Q | 1 | A(B−1) |
| d | −QB | 1 | −AB |

The tensor W_abcd=λ(v0(a)v1(b)v2(c)v3(d)) has integer entries. In the algebra reduced modulo Q², A²=0 and B²=B−1. The separate truncated-ring calculation checks on all81 entries that

    W ≡ −e_43+e_50−e_52+e_67 + Q(T−e_0−e_62) (mod Q²).

The signed residual has energy4. The script computes in the formal first-order ring (constant and coefficient of Q), so this congruence is an identity for every integer modulus, not evidence from sampled values. Terms using two or more zero labels automatically vanish modulo Q².

The quadratics in A and B have two distinct real roots each, namely ±Q and (1±√(4Q²−3))/2 for Q≥2. The evaluation map over R identifies the algebra with R^4; λ is a real linear combination of the four evaluations. Its weights at pairs (α,β) are (β−1)/(2α(2β−1)), as follows directly from the product Lagrange basis. Consequently W is a sum of four actual real simple tensors. Add Qe_62 to W to obtain the single-deletion target T−e_0 with the same energy and rank≤5; affine transformations transfer to any requested one or two deletions. Combining §§1–3 proves the exact thresholds.

## 5. Reproducibility and boundary

Run python3 -I replay.py. The standard-library script builds the two support censuses, the E4 four-subset census, all 64+16 signed unit-pivot charts, the independent Schur/Bareiss certificates, and the complete 81-entry upper construction's truncated-ring identities. It regenerates unit_certificates.json. Tests are exact arithmetic and the proof quantifies over all B and all Q≥2. They do not verify CP sufficiency of cuts and do not count as Lean kernel declarations or human peer review.

**中文。** 对任意整数模数 Q≥2，OLS3 删除一个码字后要达到普通实复秩／相应边界秩至多5，删除两个码字后要达到至多4，最小整数残差能量都恰为4。能量≤3 时分别有复边界秩≥6、≥5；预算4 时最小秩分别5、4。证明的关键是三个平衡展开的单位主元迫使残差三格，所有六个行列标签互异且非删。单删48允许格筛得8种标号支撑，全部64符号的线性铅笔具有24+18单位主元；双删27允许格筛得2种支撑，全部16符号具有24+10。真实秩分别≥42、≥34，违反边界秩给出的40、32上界。原始子式的 Bareiss 行列式和整系数 Schur 补独立复算。能量4 的直接更低秩排除和实四维代数统一构造均在报告中。本包是云工作区事故后的新字节重建及新验证，旧包哈希仅为历史记录；未公开发表。

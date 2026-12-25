# Full local length inequality for double-null strong blocks

JA20261201 and GPT · Computer-assisted proof with two independent exact integer outer-envelope implementations; not peer reviewed or end-to-end Lean formalized.

**Theorem.** Let A be any nontrivial integral principal strong block (strongly connected directed off-diagonal support), C=4I+A, and let the true nullity of C be exactly two. Put E=||A||²_F, R=E−32. If S_q is the sum of capped excesses min(q,(ν−2)₊) of all **finite** 2-adic Smith valuations ν of C, then
```
 S_q ≤ qR/16              (q=32,33).
```
This is the whole local full-length bound, not just a bound on the number of high factors. It includes unequal nilpotent chains and mixed residual eigenvalues.

**Compositional consequence at ideal precision.** For a general integral square A, suppose each singular principal block on the strong components of its directed support has geometric nullity **at most two**. Inter-component couplings can be arbitrary. Then the minimum energy for k rank drops is 16k at every n≥k and q≥32 in this class. The unrestricted conjecture, in particular strongly connected blocks with at least three null directions, is not settled by this theorem.

## 1. Reduction to the final finite outer envelope

The [prior double-null envelope](Double-Null-Envelope.md) excludes w≥35 and gives w≥28, where w=E−rank A. On every potential failure the −4 primary is semisimple of multiplicity two. The [paired-kernel proof](Paired-Kernels-Double-Null.md) and [two-sided glue proof](Double-Null-Glue.md) close w=28,29. The [packed envelope](Packed-Double-Null.md) closes w=34 at both precisions. The new test below covers w=30,31,32,33. An independent verifier also closes w=34 using the stronger bounds with the old trace/head-Gram checks. A separate [w30 proof and replay](W30-Joint-Glue-Gram-Exclusion.md) gives an additional route for that stratum.

Suppose S_q>qR/16. Use p=E−n+1, z=w+1−p=nullity A, j the number of finite valuations of C above two, and put
```
 18≤p≤w+1, 1≤j≤13, 1≤R<16j,
 x=1+floor((q−32)R/16), S_q≥2R+x,
 r=rank A−2=R+30−w.
```
All these bounds follow from the previous cofactor, Gram and capped length constraints. R=0 is impossible in a failure because A is then minus four times an orthogonal projection and C²=4C; its finite torsion is killed by four. Let m count all nonzero residual eigenvalues (excluding the exceptional −4 pair), J=r−m be the nilpotent rank, and c the number of nontrivial nilpotent chains. Then c=0 iff J=0; otherwise 1≤c≤min(J,z). The previous group bound S_q≤2J+V, where V is the exact valuation at −4 of the residual characteristic polynomial, gives
```
 D=2m+2(w−30)+x ≤ V.
```
Since w≥30 and x≥1, m=0 is impossible. Thus r>0 and 1≤m≤min(r,R); the latter follows from Schur and the arithmetic mean of squared moduli on the nonzero integral eigenvalue orbits. The packet of residual length at least D has exponent at most 2^q, so its bottom two layers require
```
 α≥a = 2 floor(D/q)+min(2,D mod q),
```
where α is the residual polynomial valuation at zero. For the considered range D≥3, hence a≥2. We intentionally do **not** fold a determinant-only improvement to V into this packet floor.

## 2. Joint Gram lower bound using the actual residual valuation

Let P be the product of the positive squared singular values of A. Write B for the finite clipped Smith content of A through two layers, and D_pair for the torsion order of the integral pairing between left and right zero kernels. Let L=B+v₂(D_pair). The [mixed glue–Gram](Pure-Glue-Gram-Transfer.md) inequality gives
```
 S_q + O ≤ 2J+V−4+L,    P≥(c+1)²4^L,
```
where O≥0 is the overflow above the clipping precision. Consequently L≥D+4−V. Independently, the [bordered cross-layer theorem](Bordered-Cross-Layer-and-Nil-Packet.md) gives 2+j≤c+h+e, where h is the number of positive valuations of the zero-kernel pairing and e the count of nonzero Smith entries of A divisible by four. We have h≤v₂(D_pair) and B≥2e. Also C≡A mod 4 implies e≥e₀=max(0,2+j−z). Therefore
```
 L ≥ B+h ≥ 2+j−c+e ≥ 2+j−c+e₀.
```
Together with the old maximal-minor bound this yields the **single** joint necessary Gram lower bound
```
 Lmin=max(0,D+4−V,2+j−c+e₀),
 P≥Pstar=max((z+1)²16^e₀,(c+1)²4^Lmin).
```
No independence of the two glue costs is claimed; take their maximum, not their sum. The radical volume argument applies to both sides because every row and column of the strong block is nonzero.

## 3. Exact outer exhaustion (no unknown matrices enumerated)

For w=30..33 in a failure, r=R+30−w>0 implies R/r≤4<16. Hence the [two-root singular-value cap](Double-Null-Envelope.md) gives
```
 Pstar r^r ≤ 256 R^r.
```
Schur and the valuation at zero imply R≥sum of residual squared moduli ≥m·4^(a/m), equivalently R^m≥4^a m^m. The retained Gram/orbit bound from [Packed Double Null](Packed-Double-Null.md) sets
```
 Bspec=w−2F(16)−0.4591 ln(Pstar),
 x/2≤Bspec+30−w,
 1.08 a ln2≤Bspec,
 V≤2.074(m+Bspec)−1.16 a ln2.
```
The cofactor inequality is also unchanged: 32−x/2>1+p+0.161(12−p)+max(j,z−2), since p≥18 and the exact coefficient log₄(5/4)<0.161. The total capacity requires 2R+x≤qj. The script first bounds V from above using the old lower Gram bound P₀=(z+1)²16^e₀, before applying its V-dependent Pstar. Replacing F(16) by the certified lower 13.23645 and using lower rational logarithms only **increases** the orbit budget and weakens every rejection. The logarithm uses the positive atanh series after integer binary normalization to [1,2); all arithmetic, powers and ceilings are exact. The division by r never uses r=0.

[Primary exact exhaustion](evidence/double-null-final-envelope.py) · [receipt](evidence/double-null-final-envelope.log) enumerates (R,p,j,m,V,c) from these finite necessary ranges. It leaves **zero** profiles for every w=30..33 and both q32 and q33, even without the prior analytic trace or three-level head-Gram tests. [Independent alternative loop and integer-scaled logic](evidence/cycle77-double-cross-audit.py) · [receipt](evidence/cycle77-double-cross-audit.log) instead enumerates actual L=0..8 (exhaustive for 30≤w≤34 by P≤256(1+(w−30)/r)^r≤256e⁴<4⁸), obtains lower logarithms via integer bit lengths, and likewise rejects all profiles; for w34 it additionally applies the old trace/head-Gram tests. These two codes differ in loops and logarithm bounds, but reuse the same established analytic inequalities. They do not enumerate actual matrices or constitute an end-to-end proof assistant replay.

Combined with the prior four stratum exclusions in §1, this proves the stated local full-length inequality.

## 4. Exact composition at precision 32

For a whole matrix, order strong components so C is block upper triangular. At cutoff 34 define L(C)=Σ_i[min(ν_i,34)−min(ν_i,2)], with zeros given valuation infinity. By the [kernel-count composition lemma](SCC-Primary-Composition.md#1-truncated-2-adic-length-and-composition), including arbitrary inter-component entries,
```
 L(C) ≤ Σ L(C_i) + 2 Σ_{i<j} ||A_ij||²_F.
```
Nonsingular blocks satisfy L(C_i)≤2||A_i||²_F by the previously proved local nonsingular result. Singly singular blocks do so by the [single-null theorem](Single-Null-SCC-Ideal.md). For doubly singular blocks the theorem above at q=32 gives L(C_i)=64+S_32≤64+2R_i=2||A_i||²_F. Thus L(C)≤2E. Each factor of valuation at least 34 contributes 32, so 16h≤E. Higher precisions cannot increase h. The error with k diagonal entries −4 and all other entries zero attains energy 16k and satisfies the assumed blockwise-nullity class for every n≥k. This establishes the compositional consequence. In fact the normalized full length L_q(C)/q is nonincreasing for q>0, since each clipped finite excess divided by q is nonincreasing and each free contribution divided by q is one. Therefore L_q(C)≤qE/16 throughout this class for every q≥32, not just at the two checked precisions.

**Scope correction (Round 78).** The preceding theorem also applies to every whole matrix of geometric nullity at most two. Indeed, for any fixed diagonal block $`C_i`$, write the block upper triangular matrix as a sum of a matrix supported on the earlier block rows, one supported on the later block columns, and the remaining copy of $`C_i`$. Their ranks sum to at most $`n-n_i+\mathrm{rank}(C_i)`$, giving $`\dim\ker C\ge\dim\ker C_i`$. Triangular coupling can reduce the **sum** of nullities but never below their maximum. This corrects the overly restrictive caveat in the initial version; the unrestricted problem remains open.

In particular any unrestricted counterexample at q≥32 must contain a singular strong block of true nullity at least three which itself violates the local full-length bound L32≤2E_i. The mere presence of a higher-nullity block is not enough. [Conditional arithmetic and finite-list aggregation](../../lean/Cycle77DoubleNull.lean) · [compiler/kernel receipt](evidence/Cycle77DoubleNull.log) verify the six final arithmetic/list steps, not the analytic inequalities, Smith decomposition, or the integer outer enumeration.

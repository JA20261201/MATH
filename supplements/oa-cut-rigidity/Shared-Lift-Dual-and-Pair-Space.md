# Shared arithmetic lifts: dual consistency and a CP-specific obstruction

> **28 December follow-up:** the [unmatched CRT/contact laws](Mixed-Precision-CRT-and-Contact-Inequality.md) and [partial-valuation third-loss lower bound seven](Partial-Valuation-Third-Loss-Seven.md) now strengthen the previously known mixed-precision bounds. The matched optimum is unchanged. The new results are written and exact-certificate checked, not yet Lean-formalized.

> **Update (28 December 2026):** the [matched energy-four endpoint](Matched-Third-Loss-Exact-Four.md) is now settled for every integer d=Q≥2, ordinary and border CP. Any statements below describing the matched optimum as open record this earlier research stage. Restricted-family and lower-bound statements remain unchanged.

JA20261201 and GPT · 27 December 2026 · Independent written mathematics and exact computational evidence; not Lean-formalized or human peer-reviewed. No priority claim.

## Results and current scope

- A reusable finite-place compatibility test for shared integral lifts uses fixed Smith bases, independently of the unknown low-rank decomposition.
- At matched precision d=Q=2, the 42 support orbits passing individually optimized balanced cuts shrink to 18 when a common correction modulo 8 is required. This is necessary, not sufficient.
- If some prime p satisfies 0 < v_p(d) < v_p(Q), a third rank loss requires energy at least **5**, for every code tensor with an injective projection to each half of a balanced cut (ordinary and border complex CP separately). This is a written lower bound, not a claimed exact minimum.
- Balanced matrix cuts alone cannot exclude energy four at matched precision: a uniform perturbation of the previous fold gives genuine common lifts with all cuts of rank at most six. At d=Q=2, a genuine CP-sensitive pair-space test excludes **all 54 members of this particular literal fold perturbation family**, for ordinary and border CP. It does not exclude arbitrary lifts or settle the original optimum.

The earlier canonical ordinary CP lower bound 4 was already fully formalized in [CanonicalMatchedThird](lean437/current/CanonicalMatchedThird.lean); the exact proof-source revision passed [all five CI jobs](https://github.com/JA20261201/MATH/actions/runs/51999739401). This new note is written mathematics and independent exact checks, not part of that Lean receipt.

## 1. A shared-lift test independent of the unknown correction

Let A₀ be an integral square matrix, p prime, m≥1, and h the number of its nonzero Smith factors with valuation strictly less than m. Write A=A₀+p^m B with B integral. Choose integral unimodular Smith transformations U,V independently of B, putting the h low-valuation factors first. Over the p-adic integers the transformed matrix is

    U A V = [ D+p^m X,  p^m Y;
              p^m Z,    p^m(H+W) ],

where D is the leading diagonal Smith block and X,Y,Z,W are the blocks of UBV. Since the valuations of the diagonal entries of D are at most m−1, p^(m−1) D⁻¹ is integral over the p-adic integers. The leading block is invertible over the p-adic field: I+p^m D⁻¹X reduces to the identity modulo p. Its inverse has denominators with valuation at most m−1.

The exact lower Schur complement, divided by p^m, is H+W−p^m Z(D+p^m X)⁻¹Y. The last term vanishes modulo p, proving

    rank_Q A >= h + rank_Fp((H+W) mod p).

Here Q in rank_Q denotes the rational field, not the modulus. In particular if rank A≤h, the residual block must vanish modulo p; if a rank target is r>h, its rank must be at most r−h.

Equivalently, use lifted left and right kernels uᵀA₀=0 mod p^m, A₀v=0 mod p^m. In the saturated case each pair must satisfy

    (uᵀ B v) mod p = −(uᵀ A₀ v / p^m) mod p.

In the Smith coordinates the leading entries of the lifted test vectors are divisible by p^(m−v_p(D_ii)). Their leading-block product divided by p^m vanishes modulo p. The leading coordinates reduce to zero and the trailing coordinates are arbitrary; the equation is exactly the bilinear form of the residual block. Lifted kernel reductions have dimension n−h on each side and give independent coordinates on this block. All pair equations use the same physical B mod p across every tensor cut. Any linear dependence of the physical outer-product tests must be satisfied by the right hand sides. An incompatible dependence rules out every such integral lift. Closed matrix-rank constraints apply to border CP as well.

The work was motivated by the fixed-test, elimination-of-nuisance-variables strategy of OpenAI's [December 25 release](https://github.com/openai/math/blob/main/history.md#december-25-2026), particularly [Synthetic arithmetic cohomology I](https://github.com/openai/math/tree/main/preprints/Synthetic-arithmetic-cohomology-I-Construction-and-Riemann-Roch-December-25-2026). This is a transfer of proof strategy, not an application of any numerical or cohomological theorem in those papers. The official collection has mixed verification status.

## 2. Exact finite gate at energy four

Use the canonical tensor T(a,b,c,e)=1 precisely when c=a+b, e=2a+b over the field of three elements. At d=Q=2 set 2A=2T+R+4B. A scaled energy of four means a single ±2 entry (impossible by a rank-one update to an invertible diagonal-plus-lift matrix), or four ±1 entries.

In each balanced cut order row and column labels by their codeword in lexicographic (a,b) order, so T is identity. Apply the [single-cut classification](Matched-Third-Loss-Upper-and-Four-Unit-Cuts.md) first. There are 1,663,740 unordered four-cell supports, of which 13,320 satisfy the three individual support criteria. For the symmetry reduction, enumerate axis permutations and independently multiply symbols by 1 or 2, retaining the 48 linear maps preserving the code; translate by its 9 codewords. The verifier checks 432 distinct maps and a disjoint partition into 42 orbits. It tests all 16 signs per representative.

For each binary w (512 choices), find a lift w+2t in the kernel modulo 4 by a table of A₀t mod 2. Form lifted bases on both sides of each cut. In a saturated cut h=6, require the 3×3 residual bit matrix zero. In a deficient cut h=5, require the 4×4 bit matrix to have rank at most one: zero or one of 225 nonzero outer products. There is at most one deficient cut among the tested orbit representatives. Solve the resulting affine equations for the same 81 physical bits of B by exact binary Gaussian elimination.

Result: 672 signed representatives tested, 288 survive; 18 support orbits, 4,896 raw supports, 78,336 signed supports. Every surviving orbit accepts all 16 signs for this necessary test. This finite gate applies equally when v₂(d)=v₂(Q)=1, because dQ=4 mod 8 and d=±2 mod 8 (in the negative case negate the whole matrix, swapping residual signs). No higher-modulus solvability follows.

For a hand-checkable negative control take positive R on 0001, 0002, 0121, 1102. Each cut separately passes the support criterion. The following lifted vector pairs have both kernel conditions modulo 4; their cuts have six Smith factors of valuation <2. A physical mask uses bit 27a+9b+3c+e.

| Cut | u | v | Mask (hex) | RHS bit |
| --- | --- | --- | --- | --- |
| 03/12 | 022210010 | 000100020 | 800000040000000 | 1 |
| 03/12 | 000200010 | 000100020 | 800000000000000 | 1 |
| 02/13 | 200100100 | 100200000 | 1000000040000000 | 1 |
| 01/23 | 020000100 | 100010020 | 1040000000000000 | 0 |
| 01/23 | 020000100 | 100002000 | 40000000000000 | 0 |

The masks XOR to zero and RHS bits XOR to one. Hence no common integral correction can give all three ranks at most six, despite each cut individually allowing it. This certificate was found by direct enumeration of lifted kernels; the lead independently found a different four-equation certificate. No claim is made that the remaining supports yield integral solutions.

## 3. Symbolic stronger lower bound for strictly intermediate valuation

Assume 0<b=v_p(d)<q=v_p(Q), d≥2, |Q|≥2. For any n×n integral matrix M=d(I+QB)+R of energy at most four, we show rank M>n−3. For n<3 the rank target is impossible.

Since I+QB is invertible (determinant one mod p), rank loss three requires rank R≥3. A single ±2, or at most two unit entries, cannot do this. With three or four unit entries and rank≥3, the bipartite support is a forest: a cycle would require all four edges and yield rank≤2. Hence every nonzero minor is ±1, because every minor in a forest has at most one matching. In particular a maximal minor is a p-unit. The [first-order rank inequality and structural classification](Matched-Third-Loss-Upper-and-Four-Unit-Cuts.md#2-a-first-order-rank-obstruction-for-arbitrary-residuals-with-a-saturated-minor) apply for any common prime divisor; the necessity argument does not require Q=d. Rank≤n−3 forces rank-three square-zero disjoint support, or a rank-four partial permutation with row and column label overlap at most one. For three unit entries the matching must have disjoint labels, by the same square-rank inequality.

In the rank-three square-zero case the primitive image and primitive kernel split integrally: choose Z^n=im R⊕K⊕V with ker R=im R⊕K, so R maps V isomorphically onto im R. Thus R is conjugate over Z to three nilpotent Jordan blocks J₂ and zeros. In the rank-four case, the signed partial permutation consists of disjoint length-one chains, or one loop and three disjoint edges, or one length-two chain and two disjoint edges; chain signs normalize by conjugation.

Work modulo p^(b+q), where dQB vanishes. The Smith factors of dI+J₂ are 1,d²; those of dI+J₃ are 1,1,d³ (unit superdiagonal minors and determinant). An isolated index contributes d and a loop contributes d±1, a unit. Since 2b<b+q, all factors except possibly the single final factor of a size-three block survive modulo p^(b+q). The image over the quotient ring requires at least n−1 generators, by its decomposition into nonzero cyclic ideals (or reduction of the image modulo p times itself). A matrix of rational rank at most n−3 has at most n−3 nonzero integer Smith factors, so its quotient image cannot need so many generators. Contradiction.

For an injective-half-projection code with n words, select the code-indexed identity minor. Its residual energy is at most the total tensor energy, and a CP or border CP rank≤n−3 implies its matrix rank≤n−3. Consequently E≥5 throughout this regime, with no alphabet or ambient-order restriction beyond the stated projection condition. This is a repo-local extension of the four-unit classification: for example d=2,Q=4 fails the [large prime-power threshold](High-Precision-Uniform-Spectrum.md) and the existing [higher-order intermediate theorem](Intermediate-Precision-Spectrum.md) assumes k≥3. External novelty has not been established.

## 4. An explicit limit of balanced cuts, and a test that resolves their false positives

Let D, U, W denote the sums of trailing triples (t,t,t), (t,t+1,t+2), (t,t+2,t+1) respectively, each t ranging over the three symbols, cyclically. Thus T=e₀⊗D+e₁⊗U+e₂⊗W. For any trailing coordinate tensor E_ijk, either sign, and every matched Q=d≥2, set

    A=(e0+e1/d) ⊗ (D+dU) + e2 ⊗ (W ± E_ijk/d).
    B=e0 ⊗ U,  R=e1 ⊗ D ± e2 ⊗ E_ijk.

Direct expansion gives dA=dT+R+d²B; energy is exactly four, with four distinct signed unit entries. The first-mode space lies in the two-dimensional span of e₀+e₁/d and e₂. Every balanced cut places that factor on one side with a three-dimensional factor, hence its rank is at most six. This is simply a perturbation of the known energy-three fold, not a claim of a new CP decomposition. It proves that even all exact common balanced-cut rank constraints together cannot establish nonattainment of energy four.

To use additional CP geometry, when all three cut ranks are exactly six let U_ij be the row space in the two trailing factors of the corresponding cut (leading and remaining factor on the other side). Define the subspace J of the three trailing factors by intersecting the extensions U_12⊗C³, U_13⊗C³, U_23⊗C³, with factors permuted back to canonical order. If A admits six CP terms then each pair row space is spanned by the corresponding six pair products (rank exactly six). Every trailing triple product belongs to J, and those six products are independent: the six paired products are independent and each is tensored with its own nonzero singleton vector, so contraction by pair dual functionals proves independence. Thus dim J≥6. For border rank≤6 approximate by rank≤6 tensors; the nonzero six-minors at the limit imply the three cut ranks are eventually six. Their row spaces converge on constant-rank Grassmann charts; dimension of the intersection is upper semicontinuous (the rank of the stacked annihilator equations cannot jump up at the limit). Hence dim J≥6 also for border rank.

For d=2, test all 54 choices (27 E_ijk and two signs) of the explicit family above. All their cut ranks are exactly six. Compute each U_ij via rational nullspace of the 9×9 cut matrix; extend each annihilator vector by the three coordinate choices of the remaining symbol, stack them as rows of an integer matrix L on the 27 trailing indices. Then dim J=27−rank L. Exact BigInt elimination (integer cross-multiplication and row gcd normalization) gives 12 with dim J=2 and 42 with dim J=4. Thus all 54 literal tensors have ordinary and border complex CP rank≥7. The prior energy-three fold returns dimension four; the known energy-six genuine six-product completion returns dimension ten. The independent verifier also checks all cut ranks and the nullspace identities. This is a specific family exclusion, not the general energy-four problem.

## Reproduction and next decision

Run `node supplements/oa-cut-rigidity/new-evidence/check_shared_lift_mod8.js` from the root. The standalone verifier uses exact JS integers/BigInt, checks the 432-map partition and entire sign gate, a negative control and a five-equation certificate, several instances of the explicit fold, all 54 pair-space dimensions and the two independent control tensors. The lead independently implemented mod-8 elimination, lifted-kernel enumeration, and fraction-free rational checks; the root reran its own lifted-kernel and exact pair-space code. The symbolic bounds were independently audited. This note and script are not Lean proofs.

**Research decision:** continue the original field but cease spending research cycles on balanced-cut-only screens. Seek a genuine six-term witness or a uniform CP/pair-space obstruction that applies to *arbitrary common integer corrections*, not only the literal fold. At matched d=2, energy 4,5,6 still remain possible. Separately, formalize the mixed-valuation lower bound and the exact CP-specific proof interface on the existing pinned Lean 4.37.1 toolchain. No new paper release or claim of priority.


**Follow-up:** [Fixed tensor-rank obstruction](Tensor-Lift-Obstruction-Energy-Four.md) replaces the literal fold restriction with a universal linear-map bound and exact certificates that exclude arbitrary integer corrections on twelve of the eighteen shared-lift surviving support orbits. Six remain unresolved. See the linked standalone replay; not Lean-formalized.

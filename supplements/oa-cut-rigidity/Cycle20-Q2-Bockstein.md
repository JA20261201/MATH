# The exact low-precision transition for the negative ternary OA swap

JA20261201 and GPT · Cycle 20. Written proof with independently recomputable finite certificates. Not peer reviewed. This is a theorem about **one fixed residual class**, not the global optimum over all ternary OA residuals.

## Statement

Work in four copies of the complex vector space with basis indexed by `0,1,2`. For indices below only, arithmetic is in `F₃`. The orthogonal array has words `(x,y,2x−y,x−y)`. In its negative swap of fourth letters zero and one, set

- `A_t=(t,t,t)`, `B_t=(t+1,t,t+2)`, `C_t=(t+2,t,t+1)`;
- `Z[A_t,0]=Z[B_t,1]=1`, `Z[A_t,1]=Z[B_t,0]=−1`, `Z[C_t,2]=2`; all other entries are zero.

For each positive integer `Q`, take **all** integral arrays `X=Z+2Q L` without a height bound on `L`. The minima of complex ordinary CP rank and of complex border rank are equal:

| Q | minimum over integral lifts |
|---|---:|
| 1 | **4** |
| every integer ≥2 | **7** |

At `Q=2`, every lift with all three balanced cuts of rank six has triple-image dimension at most **four**, sharp at `X=Z`. Checking only those three balanced flattenings would miss this. The earlier [triple-image test and arbitrary-lift proof](Ternary-Prolongation-Obstruction.md) covered `Q≥3`, but its fixed minor did not handle `Q=2`. Precisely the two missing endpoints are proved below.

## Q = 1: both bounds are attained at four

Permute the three alphabets by `i=x, j=y+2, k=z+1`. The six triples of types `A,B` are then the permutations of `012`. In the permitted residue class choose the array with entry 1 on these six triples at both fourth letters 0 and 1 and zero elsewhere: the negative entries have changed by 2, and the three singleton 2's disappeared. This is the product of `e₀+e₁` with the positive three-letter permanent tensor `D`. Its four-term identity over the rationals is

    D = (1/4) Σ_{s,t ∈ {−1,1}} st (e₀+s e₁+t e₂)^{⊗3}.

Indeed the sign sum retains exactly one occurrence apiece of the symbols 1 and 2 and hence one of 0.

For the lower bound, contract **any** integral lift with the coordinate functional at fourth letter 0. In the translated basis its three-tensor `S` reduces modulo 2 to the alternating symbol `ε_{ijk}` (the signs coincide modulo 2). Take the Koszul flattening `Φ_S: A⊗B* → Λ²A⊗C`: on an elementary tensor multiply its first factor exteriorly and evaluate its second factor by the dual input. A decomposable three-tensor contributes rank at most two, since exterior multiplication by a fixed vector in dimension three has rank at most two. Therefore `rank Φ_S ≤ 2 · border_rank(S)`, by closedness of matrix-rank upper bounds. Contraction cannot increase border rank.

In characteristic two identify each exterior basis pair with its missing letter `h`. On a matrix `Y=(y_{iℓ})` the `(h,k)` output is
`Σ_{i,j,ℓ} ε_{ijh} ε_{jℓk} y_{iℓ} = y_{kh} + [h=k]tr(Y)`.
Its kernel consists exactly of scalar multiples of the identity (including `I`, since `3=1 mod 2`); its rank is eight. Equivalently, deleting the row and column labelled `(2,2)` gives a nonsingular eight-by-eight minor mod 2. As the flattening entries depend integrally on the tensor, this minor is odd in every lift and hence nonzero over the complex numbers. This proves border rank at least four for every lift, not just for the one exhibited above.

## Q = 2: exact pair-image equations retain information modulo four

Write `X=Z+4L`. If any balanced cut has rank greater than six, the desired lower bound already holds. We show below all cuts have rank at least six. Suppose all three have rank exactly six. For a pair of the first three coordinates let `k` denote the omitted coordinate (positions numbered 0,1,2). Use the `9×6` matrix `U` consisting of columns `(l,0)` for `l=0,1,2` and columns `(l,2)` **divided by two**, where the column index lists the omitted letter then the fourth letter. The division is integral. Take the six pivot rows from the pair projections of the three `A_l` and the three `C(l)` indexed by `C(l)_k=l`, in that order. On these rows `H=U_piv≡I mod 2`; the columns are independent over the rationals. Under our rank-six assumption their span is the full complex pair image.

For each `a,u∈F₃`, put `P=A_a`, `N=B_t` with `N_k=a`; `W[k←l]` means replace coordinate `k` by `l`. Set `f(W)=L[W,2] mod 2`. With coefficient arithmetic in the ring of rationals with odd denominator, the true pair annihilator is the sum of its two distinguished coordinate rows minus the unique pivot correction making it annihilate `U`. Its correction coefficients are `(U_P+U_N)H⁻¹`, where the pair projections supply the row indices. Before multiplying by `H⁻¹`, these coefficients are zero mod 4 on columns `(l,0)` and equal to `2(f(P[k←l])+f(N[k←l]))` mod 4 on the divided columns. Since `H⁻¹≡I mod 2`, this description survives the multiplication. Tensoring each equation with the unused coordinate `u`, we obtain the following row of the triple-image system, modulo 4:

    v_{P[k←u]} + v_{N[k←u]}
      + 2 Σ_l (f(P[k←l])+f(N[k←l])) v_{C(l)[k←u]} = 0.     (1)

Each cut has three unused pair coordinates, one per `N`, each with independent unit coefficient in its equation. Thus the three incidence families give 27 equations defining exactly the triple intersection, not merely necessary equations for its component vectors. In particular (1) describes the reduction of a genuine rational linear system. Its order-two correction is **separately linear** in the input bits and the vector coordinates, with no dependence on the other 54 lift entries or on higher bits.

## Q = 2: divisibility constraints around the cycles

Modulo 2, (1) simply identifies the vertex values at the endpoints of each edge. There are ten connected components. The central `K₃,₃` has parts `000,111,222` and `021,102,210`. The next six components are triangles, named here by their smallest vertex:

| name | all vertices |
|---|---|
| 001 | 001,202,211 |
| 002 | 002,011,212 |
| 010 | 010,022,112 |
| 020 | 020,110,122 |
| 100 | 100,121,220 |
| 101 | 101,200,221 |

The other components are the isolates `012,120,201`. Let `t_U` be the one reduction bit per component. Sum the exact equations on the edges of a cycle, divide the resulting even coefficient row by two, then reduce modulo two. The base incidence contribution is the length of the cycle times its component bit, since each cycle vertex occurs twice. The correction is the sum of the order-two coefficients in (1) evaluated on the component bits. These are necessary equations on the reduction of **any** integral-at-two kernel vector. They are often called first Bockstein constraints; no spectral sequence is needed here.

Here is the compact coefficient certificate for this calculation. Put

    (a,b,c,d,e,g)=(f000,f021,f102,f111,f210,f222),    s=a+b+c+d+e+g

in `F₂`. The six triangle equations are exactly `t_U+s t_{π(U)}=0`, on **all ten columns**, with

    π=(001 100 010)(002 020 101).

In particular they have no isolate coefficients. On the three isolate columns `(012,120,201)`, the following four central-square rows have the displayed coefficients. Other coefficients on these rows are immaterial:

| left vertices | right vertices | isolate part of row |
|---|---|---|
| 000,111 | 021,102 | (a+b, c+d, a+b+c+d) |
| 000,111 | 021,210 | (a+b+d+e, a+e, b+d) |
| 000,222 | 021,102 | (a+b+c+g, b+g, a+c) |
| 000,222 | 021,210 | (a+b, a+b+e+g, e+g) |

Every entry follows by adding (1) on its three or four specified edges. For example, the triangle 001 has edges `211–202, 202–001, 001–211`; the six uncancelled `f`-terms multiply `t_100` and give precisely `s`. The [exact checker](check_cycle20_q2.py) also reconstructs the equations from the literal four-array by modular pivot inversion and verifies the displayed entries coefficientwise (constant plus all 81 basis lifts). This exhaustive linear-identity check does **not** assume a finite height bound on the lifts.

If `s=0`, the six triangle rows are independent. If `s=1`, their rank is four (two disjoint three-cycles). On the isolate columns the sum of the first and fourth square rows is then `(0,1,1)`. When `a+b=1` the first square row is independent of this; when `a+b=0` the first entries of the second and third rows differ by `s+a+b=1`, so at least one of these rows is independent of it. Hence in either case at least six independent linear constraints remain on the ten component bits.

To pass back to characteristic zero, let `R=ℤ_(2)` and let `K` be the kernel of the exact matrix over `R`. This submodule of a finite free module over a PID is free of rank equal to the rational nullity. It is saturated: if `2x∈K` for `x∈R²⁷`, then `x∈K`. Thus `K/2K` injects into `F₂²⁷`, and its dimension is the rational nullity. The constraints just proved imply this dimension is at most `10−6=4`. Rational and complex ranks of the integer/rational matrices agree.

## Concluding the border and upper bounds

Write `E_AB,E_AC,E_BC` for the three pair images. For any four-tensor of complex border rank ≤6 with all balanced flattenings of rank six, the intersection of their natural extensions inside `A⊗B⊗C` must have dimension ≥6: near a rank-six locus point, approximating ordinary decompositions have six independent pair products; their six independent triple products on ABC span a plane inside all three extended pair images. Taking a Grassmannian limit gives the same containment at the limit point (pair images converge on the fixed-rank stratum). This also holds for the algebraic definition of complex border rank by constructibility and equivalence of the two closures. Our bound ≤4 contradicts this necessary condition.

At zero lift, in the translated coordinates used above, let `Δ=Σe_i^{⊗3}`, `Ω=Σ ε_ijk e_i⊗e_j⊗e_k`, `J=(1,1,1)`, `U=(1,1,0)`, `V=(0,1,1)`, `W=(1,0,1)`. With fourth factor written first,

    Z = (e₀−e₁)⊗(Δ−Ω) + (2e₂−e₀+e₁)⊗Δ,
    Δ−Ω = J⊗J⊗J − U⊗V⊗W − V⊗W⊗U − W⊗U⊗V.

This is a seven-term ordinary decomposition. At this lift the signed edge equations kill the six odd triangles in characteristic zero, leaving one scalar on the central component and three unrestricted isolates; hence the dimension bound four is sharp. The cycle-19 proof for `Q≥3` and the new `Q=1,2` arguments together give the claimed full profile for this single signed class. No improvement to the **unrestricted** four-way OA optimum, or to larger alphabets, follows from this result.

**中文摘要。** 对固定的三元负号交换，允许整数提升任意大后，普通张量秩与复边界秩的最小值在 `Q=1` 均为 4，在每个 `Q≥2` 均为 7。关键是 `Q=2` 时，不能把三个矩阵切分当成彼此无关：它们必须来自同一个张量。把三个切分的方程按环相加、除以 2，再取奇偶，就得到原先只看模 2 时丢失的六条独立约束。`Q=1` 则真的变了：存在四项构造，而外代数给出对所有整数提升都有效的四项下界。这不是对全部残差最小秩的断言。

**Kernel-checked finite layer.** [Cycle20Q2Bockstein.lean](../../lean/Cycle20Q2Bockstein.lean) checks the ten cycle lengths, all displayed symbolic triangle and isolate coefficients as 27-bit linear forms, the two triangle kernel counts, rank-two independence among odd-parity isolate rows, the binary eight-by-eight permutation minor and the four-cube coefficient identity. The seven named statements compiled with Lean 4.37.1 and were replayed by its kernel checker (standard axioms only). The reasoning over the local ring, transfer back to complex ranks, and geometric border-rank argument above are **written proofs**, not Lean end-to-end results.

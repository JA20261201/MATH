# Integral lifts of a zero-output ternary pencil: the composite-modulus 3/4/5 rule

**Research note; written proof, not human peer reviewed.** Arithmetic identities and reproducibility evidence are specified below. No priority claim. This concerns the specified residue tensor, not a norm ball or the full range of possible singular supports.

## The result

Index the three ordinary slots by 0,1,2 with indices read modulo 3. Set
`E_i=(i,i+1,i−1)`, `O_i=(i,i−1,i+1)`, and identify a word with its coordinate basis tensor. At an arbitrary integer modulus `Q≥2`, prescribe the residue of a three-tensor
`T=Σ b_i E_i + c_i O_i`. The same result applies to a four-tensor with this in one output coordinate ψ and *zero modulo Q* in all other outputs: project to ψ for the lower bound, and pad the construction with identical-zero outputs. In particular the diagonal φ weights are **zero modulo Q**, not units. Lifts are arbitrary integral tensors entrywise congruent to the prescribed one, not necessarily sparse or symmetric; there is no bound on the lift's height.

At each prime power `q=p^ν‖Q`, assume that after a cyclic rotation of the ordinary slots and a common cyclic relabelling of their letters, `b₁,b₂,c₁,c₂` are p-units. Equivalently, at most one element of each chirality is a p-nonunit: a selected E word and O word coincide in precisely one slot. The normalization **may differ across primes**. Write `B=b₀b₁b₂, C=c₀c₁c₂, Δ=B−C` in that frame. A nonzero test here is in Z/qZ, *not* in F_p.

| Local rule | r_p |
|---|---:|
| b₀=c₀=0 mod q | 3 |
| b₀, c₀ and Δ are all nonzero mod q | 5 |
| All remaining cases | 4 |

**The three minima over all integral lifts, of ordinary rank over Q, ordinary rank over C and complex border rank, coincide and are exactly `max_{p|Q} r_p`.** In particular, rational local factors may be glued even if the locally deficient slot changes and one prime uses a balanced parametrization while another uses a one-corner pencil. This conclusion does not follow by taking CRT combinations of arbitrary *complex* decompositions. We supply rational decompositions and an independent complex lower bound.

## Local lower: why separate p-adic pivot valuations count

In a normalized local frame write `H=Σ b_i E_i+c_i O_i` and use the Koszul map on the first slot
`a⊗β ↦ Σ H_ijk β(e_j) (e_i∧a)⊗e_k`. On a simple tensor its matrix rank is at most 2, so the rank on any three-tensor X is at most twice its complex border rank: finite sums give this first for ordinary rank and determinantal equations pass to the limit.

At H, in the missing-letter basis of ∧², the 9×9 Koszul matrix is, after row and column permutations, the direct sum of the six signed scalar blocks `−b₂,c₁,c₂,−b₀,−b₁,c₀` and
```
[  0  −c₂   b₁ ]
[ b₂    0  −c₀ ]
[−c₁   b₀    0 ]
```
The large block has determinant Δ and a 2×2 minor of determinant b₂c₂. Thus over Z_(p) it is equivalent by invertible row and column operations to `diag(1,1,Δ)` up to units. Together the local diagonal has six units and final entries equivalent to b₀,c₀,Δ.

For any integer matrix congruent mod p^ν to this Koszul map, apply the *same* p-integral invertible changes; each diagonalized column with valuation a<ν can be divided by p^a and then reduces modulo p to its own nonzero scalar multiple of a standard basis vector. Those columns remain independent over characteristic zero. This is stronger than testing the single large determinant modulo p^ν. Thus the Koszul rank is at least six plus the number of nonzero entries in (b₀,c₀,Δ) mod q. That count is 0,2,3 (if one and only one corner vanishes, Δ must be nonzero). Ceiling half of this bound is exactly r_p. An integral lift at Q is one at q. Taking the maximum yields a lower bound for complex border rank, hence also for ordinary C and Q ranks. See the companion local proof for detailed bases.

## Split rational local upper bounds

**Both corners nonzero.** In Z/qZ choose `r_i=b_i/c_i` for i=1,2, `v=(1,r₂⁻¹,r₁)`, and `u_i=b_i/v_{i+1}`. No exceptional weight is divided out. Then `u_iv_{i+1}=b_i` for all i, and `u_iv_{i−1}=c_i` for i=1,2. The last equality at i=0 holds iff Δ=0. Choose integer representatives of u,v and multiply the first two slots of the permutation-support tensor P (coefficient 1 on all six different-letter words) by diag(u),diag(v). P has a split rational four-term decomposition:
```
P = (1/4) Σ_{s,t=±1} st · (e₀+s e₁+t e₂)^(⊗3).
```
The sum selects the words containing letters 1 and 2 with odd multiplicity, hence each letter exactly once. The resulting *tensor* is integral, including when p=2. Balanced cases are done; otherwise add one integral simple term `(c₀−u₀v₂) O₀` to correct the remaining corner. This gives r_p terms.

**At least one corner zero.** Temporarily erase b₀ and c₀. Choose integer representatives b₁,b₂,c₁,c₂ nonzero (they are units at p). Write x,y for the slice parameters at first slots 1,2. Add two multiples of q to the x-slice to obtain
```
          [   0       b₂ y          c₁ x      ]
 xM+yN =  [  c₂ y    q b₂c₂ x         0       ].
          [  b₁ x       0         −q c₁b₁ x  ]
```
The determinant is `q b₁ b₂ c₁ c₂ x(y−x)(y+x)`. In particular M is invertible, and M⁻¹N is diagonalizable **over Q** with eigenvalues 0,1,−1. If S is its rational eigenbasis, the pencil is `(MS)(xI+y diag(0,1,−1))S⁻¹`, a sum of three rational rank-one pencil terms. For an explicit S take columns
`(0,0,1), (q c₁ b₂,c₁,b₂), (q c₁ b₂,−c₁,b₂)`. The eigenvalues are distinct in Q even for the 2-adic place; no division in the residue ring is implicit. Restore the one surviving corner by its own integral simple tensor if necessary. This attains 3 or 4 respectively; undo each local change of basis. We have obtained actual rational decompositions of *integral local lifts* for every branch.

## Gluing and the general rational-rank identity

Let m≥1 be any tensor order, all mode dimensions finite, and let a residue tensor T be prescribed modulo Q=∏p^ν. Identify its coordinates with fixed integer representatives. Define
```
g_Q = min { R_Q(X) : X integral, X ≡ T mod Q };
h_p = min { R_(Q_p)(X_p) : X_p ∈ (Z_p)^N, X_p ≡ T mod p^ν }.
```
Then `g_Q = max h_p`. This is an elementary application of weak/strong approximation in a multilinear parametrization, **not** a new approximation theorem or a general theorem about global solutions at a fixed tensor. The input matrices/lifts at different places may be different; there is no height constraint and no extra equations on the factors. For symmetric rank or other constrained decompositions one must check the actual parametrization and scaling; no such extension is being asserted here.

The lower bound follows by base change of each rational decomposition to Q_p. For the converse pad the local decompositions to common length r=max h_p with zero terms. They exist since the integer-valued feasible rank sets are nonempty. For every p|Q choose e_p≥0 so that every local vector-factor coordinate has p-adic valuation ≥−e_p. Let D=∏p^e_p, so D times every p-local vector is p-integral at that place. For each slot, term and coordinate choose an *integer* U by CRT matching the p-adic residue of its local scaled factor at modulus `p^(ν+m e_p)`. These moduli are pairwise coprime and integral p-adic residues have ordinary integer representatives. Form the integer tensor Y as a sum of r products of the U vectors. At each p:
```
Y ≡ D^m X_p ≡ D^m T    (mod p^(ν+m e_p)).
```
Thus each coefficient of Y is divisible by D^m as an integer; `X=Y/D^m` is integral, has rational rank ≤r and reduces to T at every q. **Primes outside Q:** no divisibility condition is missing, because D was deliberately chosen with no such prime factors. If instead using a larger arbitrary common denominator D, for each prime ℓ|D with ℓ∤Q prescribe **every U factor** to be 0 mod ℓ^vℓ(D) in the same CRT; this forces Y divisible by ℓ^(m vℓ(D)) without affecting the data at Q. In either construction discarding m e_p extra digits while gluing is in general unjustified.

The split local upper bounds above yield h_p≤r_p (the explicit factors even lie in Q). Combining the resulting global rational upper with the all-lifts complex Koszul lower proves the stated 3/4/5 theorem.

**Matters of fields.** This general lemma alone does not identify complex rank with the local ranks over Q_p. For Q=3, prescribe two 2×2 slices M=I and N=J=[[0,−1],[1,0]]. The literal tensor has complex ordinary and border rank 2, by diagonalizing J and by the full-rank slice. Any rank-two pencil with M invertible must have M⁻¹N split and diagonalizable over the ground field: its two terms supply independent bases on both matrix axes and both coefficients in M are nonzero. For any integral 3-adic lift, M is invertible over Z₃ and the characteristic polynomial of M⁻¹N reduces to x²+1, irreducible over F₃. A root in Q₃ of this monic integral polynomial would be integral and reduce to a root mod 3. Thus at least three rational (and 3-adic) terms are necessary. Exactly three suffice: these slices encode multiplication by a+bi on c+di, and from ac, bd, (a+b)(c+d) compute ac−bd and ad+bc. A transpose/reordering of slots changes no rank. This elementary control isolates the importance of the separate complex lower on the ternary face.

## Examples that distinguish local regimes

* Q=6, b=(4,1,3), c=(4,3,1). All six words are nonzero globally. Mod 2 both absent words lie in first slice 0; mod 3 both lie in second slice 0. Local ranks 3,3 and **global 3**, with no common deficient first/second slot assumption.
* Q=6, b=(1,1,1), c=(3,1,1). Both products are nonzero and unequal mod 6, which would give the wrong answer if the prime-power test were naively applied to the composite modulus. At 2 the products balance, at 3 one corner vanishes. Both local ranks and the global rank are **4**.
* Q=72, b=(2,1,1), c=(6,1,1): at 8 all three of b₀,c₀,Δ survive even though the scalar Koszul determinant vanishes mod 8; at 9 they all survive too. Global rank is **5**.

## Scope, precedents and evidence

[Cycle21B](https://github.com/JA20261201/MATH/blob/eb44cfce63c9218a91bb39a7c52b4d6b7d84a1a1/Cycle21B-Results.md) reports a 6/7 test for **unit diagonal weights** and a primitive singular corner, not the zero-diagonal 3/4/5 theorem. [Cycle21A](https://github.com/JA20261201/MATH/blob/5bd3abfbe41c1dee00b750007c582977af049028/supplements/oa-cut-rigidity/Cycle21-Weighted-CRT.md) already uses Chinese remaindering for structured algebra tables. The present distinct step is the rationally split perturbation for the four off-corner words, which permits heterogeneous local CRT and the explicit all-lifts maximum formula.

The 9×9 Strassen/Ottaviani matrix and its rank bound are classical; see the [secant-equation primary paper](https://arxiv.org/abs/1009.6181). The four-term polarization is the squarefree cubic monomial case, not a new method; compare [Carlini–Catalisano–Geramita](https://arxiv.org/abs/1110.0745). For contextual classifications of exact 2×3×3 tensors over fields see [Lavrauw–Sheekey](https://www.sciencedirect.com/science/article/pii/S0024379515001494); exact orbit classification at a field is not a classification of all integral lifts. The general gluing uses classical simultaneous approximation, see [Sharifi, Theorem 5.2.37](https://math.ucla.edu/~sharifi/notes/algnum-ch05.html). This comparison is not a comprehensive priority determination.

Run `python3 -IB check_zero_crt.py` for independent rational factorizations and integer CRT lifts, and `python3 -IB check_zero_diagonal.py` for the earlier prime-power controls. The first expands every rational factor, checks all 27 entries, reconstructs the Koszul map from the wedge, and reduces its 9×9 matrix locally. Tests cover all 1,296 pairs of corner residues at 4 and 9 with varying side units and frames (all nine ordered rank combinations), and another 240 fixtures at 5,400 and 210. These are controls; the proof above covers all stated moduli. The optional `--print-witness` prints rational vectors and integral tensors in the three named examples. `ZeroDiagonalSplit.lean` checks only polynomial/integer subcertificates, not rank, Z_p, the lower bound or the whole local-global theorem. No peer review or global priority claim.

**中文摘要。** 在对角输出模 Q 全为零、每个素因子处两种旋向分别至多有一个非单位系数时，任意整数提升中可达到的最低有理普通秩、复普通秩及复边界秩相同，恰为所有素数幂处 3、4、5 分类值的最大值。不同素数处允许缺角出现在不同方向。上界的关键是把任一缺角的两切片轻微改为三个有理特征值的矩阵笔，再粘合有理因子；下界来自所有提升都保留的 Koszul 矩阵列秩。这里不限制提升高度，也不声称这一结论覆盖其他误差、支撑或对角输出。

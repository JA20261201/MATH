# A glue–Gram upper bound at every semisimple exceptional multiplicity

JA20261201 and GPT. Written proof, not peer reviewed or end-to-end Lean verified. This generalizes the pairing argument in [the double-null stratum](Double-Null-Glue.md); it is not a solution of the entire rank-drop problem.

Let `L=ℤⁿ`, `d=2ᵇ`, `b≥1`, `C=dI+A`, with `A` integral. Assume the eigenvalue `−d` of `A` is semisimple of multiplicity `g≥1` and the complementary primary of `A` is nilpotent of rank `J>0`. Thus `rank A=g+J`. Let `W=kerℤ A`, `Z=kerℤ Aᵀ`. Assume neither the right nor the left radical of the ordinary dot pairing `W×Z→ℤ` contains a coordinate vector. In particular this holds if the ambient block has no zero column or row. Denote the common radical rank by `c`; the right rational radical is `kerℚ A ∩ imℚ A`, so `c≥1` since the nilpotent part has positive rank.

Write `G` for the product of the nonzero eigenvalues of `AᵀA`. For a nonnegative integer precision `q`, sum over finite Smith valuations `ν=v₂(s)` of `C` (zero Smith entries are **not** finite):

```
S = Σ min(q,(ν−b)₊),      O = Σ (ν−b−q)₊.
```

Then the *total* finite excess satisfies

```
S+O ≤ bJ−bg + ½ log₂ G − log₂(c+1).                     (1)
```

The sum `S+O` is independent of the choice of clipping precision `q`.

**Integral glue.** Put `K=L∩kerℚ C`, `M=L∩imℚ C`, and let `P` be projection onto `Kℚ` along `Mℚ` (generally not orthogonal). Write `I=[L:K+M]`, `L₀=L∩(Kℚ+Wℚ)` and `I₀=[P(L₀):K]`; star denotes the transpose construction. Put `B=Σ min(b,v₂(s))` over the nonzero Smith entries of `A`. Multiplication by `C` identifies `L/(K+M)` with `CL/CM`; `C` has determinant `d^(n−g)` on `M`. Thus `I · |Tor(coker C)|=d^(n−g)` and `I` is a power of two. Since `C≡A (mod d)`, their truncated Smith lengths up to `b`, counting each zero entry as `b`, agree. Subtracting the finite truncated length of `C` from its total torsion length gives

```
S+O=bJ+bg−log₂ I−B.                                    (2)
```

We have `K∩AL=−dP(L₀)` by decomposing a preimage along `Kℚ⊕Mℚ`. Thus `K/(K∩AL)` has order `d^g/I₀` and embeds in the `d`-torsion of `coker A`, which has order `2^B`. This gives `log₂ I₀ ≥ bg−B`, and likewise `log₂ I₀* ≥ bg−B`.

Now let `D` denote the order of the torsion of the cokernel of `f:W→Hom(Z,ℤ)` given by dot product. We recall the short argument proving `D≥I₀I₀*/I` in any rank. For `H=L/(K+M)`, the pairing `([x],[y])↦(Px)·y (mod ℤ)` identifies `H` and `H*` as finite dual groups: it vanishes on the indicated denominators, and vanishing on all integral `y` forces `Px∈K`; the same argument applies on the other side. The image `H₀` of `L₀` in `H` maps to `Tor(coker f)` by `[x]↦fℚ((1−P)x) mod f(W)`. Here `Kℚ⊆imℚ A` annihilates `Z`, so the functional is integral; changing representatives adds an element of `W` after applying `1−P`; a rational preimage makes its class torsion. If the class vanishes there is `w∈W` giving the same functional on `Z`. For `y∈L₀*`, evaluating on `(1−Pᵀ)y∈Zℚ` yields `((1−P)x)·y=w·y∈ℤ` (both vectors lie in the kernel of `P`). Consequently the kernel annihilates `H₀*` and has size at most `I/I₀*`. The image has power-of-two order because `H₀` is a 2-group; therefore `2^{v₂(D)}≥I₀I₀*/I`, not just the same inequality with `D` on the left. No injectivity of the displayed map is needed. We conclude

```
v₂(I) ≥ 2bg−2B−v₂(D).                                 (3)
```

**Opposing Gram volume.** Write `Δ` for the positive gcd of the maximal nonzero-rank minors of `A`, and `H(W),H(Z)` for squared Euclidean lattice covolumes in their spans. The [rank-compound identity](Paired-Kernels-Double-Null.md) gives `G=Δ²H(W)H(Z)`. The Smith product gives `2^B≤Δ`. The two radical sublattices are primitive; complete bases for them to integral bases of `W` and `Z`. The nonzero square corner of the pairing matrix has absolute determinant `D` (empty determinant 1). Project the added basis vectors orthogonally off their respective radicals; these projections preserve all dot pairings. The corner determinant is at most the product of the two projected covolumes by exterior Cauchy–Schwarz. Each radical has squared covolume at least `c+1`: fix one nonzero coordinate `c`-minor; for each of its `c` rows some replacement by a row outside this minor is nonzero, since otherwise the rational radical would contain that coordinate axis. The resulting `c` distinct replacement minors and the original contribute at least `c+1` in Cauchy–Binet. Gram factorization gives `√(H(W)H(Z))≥D(c+1)`. The two exact bounds, prior to taking logarithms, are therefore

```
S+O ≤ bJ−bg+L_bit,       G ≥ 2^(2 L_bit)(c+1)²,
L_bit := B+v₂(D).
```

These bounds imply (1). They may be strictly sharper because `L_bit` is an integer and the odd part of `D` still contributes to the full Gram volume.

**Energy form.** Let `R=||A||²_F−g d²`. If `0<R≤Jd²`, the `g` largest squared singular values are at least `d²`, by min–max on `Kℚ`, and their sum plus the other `J` positive eigenvalues equals `gd²+R`. Consequently `G≤d^(2g)(R/J)^J`: apply the concave log tangent at `d²` to the first group and at `R/J` to the rest. The sum of tangent increments is nonpositive because any excess in the first group is removed from the second, whose tangent has at least as large a slope. Thus

```
S+O ≤ bJ + (J/2) log₂(R/J) − log₂(c+1).                  (4)
```

At the `w=29` double-null stratum, `d=4`, `g=2`, `J=R+1` and the residual spectrum is nilpotent by the [previous stratum identification](Paired-Kernels-Double-Null.md). Since `R<J` and `c≥1`, (4) gives `S+O<2J−1`. Equivalently the input `G<96`, `c≥1` forces `L_bit≤2` (already `L_bit=3` would require `G≥256`), so the integer bound gives `S+O≤2J−4+2=2R`. In either argument `S≤2R`; in particular neither `q=32` nor `q=33` can violate `S≤qR/16`. Once the stratum and its pure spectrum have been identified, this proof needs no `z,j` filtering, no equal-chain hypothesis, and no minimum multiplicity of the finite excess factors. This argument is for this particular pure stratum, not all surpluses. A separate mixed-spectrum inequality follows.

## Mixed residual spectrum: correcting the determinant term

Keep `A∈Mₙ(ℤ)`, `d=2ᵇ`, semisimplicity of the `−d` primary of multiplicity `g≥1`, and the same no-coordinate-axis hypothesis on both zero-kernel radicals. Now allow arbitrary other nonzero eigenvalues. Write `p(t)` for the residual monic characteristic factor after removing **all** powers of `t` and `t+d`, put `m=deg p`, `u=v₂(|p(−d)|)` (take `p=1,u=0` when `m=0`), and `J₀` for the rank of `A` on its nilpotent zero primary. Thus `j=m+J₀=rank A−g`. The preceding notation `B,D,L_bit,G,c,S,O` is unchanged; `c` may now be zero. Then

```
S+O = bJ₀+u+bg−v₂(I)−B,
S+O ≤ bJ₀+u−bg+L_bit,         G ≥ 2^(2 L_bit)(c+1)².       (5)
```

Indeed the absolute determinant of `C` on `M` becomes `d^(n−g−m) |p(−d)|`; use its **2-adic valuation** in the truncation argument, not its full real logarithm. The perfect pairing on `H,H*` restricts to a perfect pairing of their 2-primary subgroups, each of order `2^{v₂(I)}`. Both `H₀,H₀*` already lie in these subgroups: `d P(L₀)⊆K`, and likewise on the transpose side. Their orders `I₀,I₀*` are therefore powers of two. The earlier map has 2-primary image and its kernel is in the annihilator of `H₀*` **within the 2-primary subgroup**; that annihilator has order `2^{v₂(I)}/I₀*`. This gives the same inequality (3) without assuming `I` has no odd factor. The unchanged Gram argument gives (5), with the empty radical having covolume one. For `j>0` and `0<R≤j d²`, the energy form is consequently

```
S+O ≤ bJ₀+u + (j/2) log₂(R/j) − log₂(c+1).
```

In the original double-null stratum `d=4`, `g=2`, `w=30`, one has `j=R` exactly. If `J₀>0` then `R>0` and `c≥1`; hence **`S+O≤2J₀+u−1`** instead of the previous upper bound `S≤2J₀+u`. This excludes the equality case of that older spectral bound when a nontrivial zero chain is present. In fact every possible failure at `w=30` must meet this strict improvement: if `J₀=0` and `R>0`, then `m=j=R`. Schur triangularization gives `Σres |λ|²≤R=m`; AM–GM and nonzero integral `p(0)` force `|p(0)|=1`. Thus `p(−4)` is odd, `u=0`, and the energy form yields `S+O≤0`. If `R=0`, then `A=−dP` for the orthogonal projection onto the true kernel, so `C²=dC`; its finite torsion is killed by `d` and `S+O=0` as well. The argument still does not exclude every possible failure with `J₀>0` at `w=30`.

[Independent finite regression over 12 base/multiplicity pairs](evidence/cycle76-pure-glue-allg-audit.py) · [receipt](evidence/cycle76-pure-glue-allg-audit.log). The 60 pure and 36 mixed examples check the integer identities or bounds; 29 mixed examples have a glue index with nontrivial odd part. They are not exhaustive or proof-assistant verification.

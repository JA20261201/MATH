# A simultaneous rank obstruction for energy four

> **Update (28 December 2026):** the [matched energy-four endpoint](Matched-Third-Loss-Exact-Four.md) is now settled for every integer d=Q≥2, ordinary and border CP. Any statements below describing the matched optimum as open record this earlier research stage. Restricted-family and lower-bound statements remain unchanged.

**Summary.** In the canonical OLS3 tensor at matched precision two, twelve of the eighteen previously surviving four-unit residual support orbits cannot give complex border rank at most six (and therefore cannot give ordinary CP rank at most six), for *any* shared integer correction. Six orbits remain unresolved. The proof is written and supported by exact computation, not Lean formalization.

**中文摘要。** 当精度匹配且均为 2 时，在此前通过切面检验的 18 类四单位误差中，有 12 类对任意整数修正都不可能把边界秩降到 6 或以下。剩余 6 类不是已知构造。这是书面证明与精确计算，不是 Lean 证明。

Let T be the indicator of c=a+b, e=2a+b over F₃. The test tensor is X=2T+R+4B. Use cell number 27a+9b+3c+e. Exclusion for X also holds in the scope v₂(d)=v₂(Q)=1 for dT+R+dQB: modulo 8, dQ is 4, and d is ±2. A simultaneous negation exchanges signs already included in the check.

Fix one leading factor. For each of the three trailing slots k take Mₖ to be the balanced flattening whose row side is the two other trailing indices and whose column side is the leading and k indices. Write Gₖ=I₃⊗Mₖ, reordering the output into the same three-factor space in each case. Let H have block rows (G₀,−G₁,0) and (G₀,0,−G₂). On a nonzero product tensor, the three G images have dimension three and share the trailing triple product. The difference map on their direct sum therefore has rank at most eight. Linearity and subadditivity give rank H(X)≤48 for a sum of six products, and closed minors extend this to border rank ≤6.

For O=H(2T+R), select h unit or twice-unit Smith pivots over the 2-adics (the count below valuation two). In the retained pivot block P of a lift O+4H(B), P inverse has denominator dividing two over the 2-adic integers. Cross blocks vanish modulo four, so the Schur correction is zero modulo eight. The rank is at least h plus the binary rank of the remaining block after division by four. Computation modulo eight suffices: all row and column operations lift to unimodular operations over the 2-adics. If uᵀO and Ov vanish modulo four, the pairings uᵀ(O+4H(B))v/4 reduce modulo two to a compression of the same residual. Equivalently, their couplings to P are divisible by four and elimination against P changes these pairings by a multiple of eight before division.

The standalone checker starts by reproducing the prior 42→18 gate. For every one of sixteen sign choices in each excluded orbit it tests one of four certificates: (i) h≥49 on five supports; (ii) h=48 plus a nonzero constant one-by-one residual on five supports; (iii) h=46 plus a constant three-by-three identity on one support; (iv) h=47 plus a fixed sum of twenty binary two-by-two minors equal to one on one support. In (ii) and (iii), every coefficient of B is verified on all 81 unit tensors. In (iv) the sum is quadratic, so its restriction to Boolean variables is determined by its values on inputs of Hamming weight zero, one and two. All 53,152 evaluations over the sixteen signs equal one. These are obstructions to every integral B, not searches within a bounded box.

Coordinatewise symbol permutations preserve the rank hypotheses. Axis permutations permute the choices of leading factor and trailing slots; changing the reference image in a difference map amounts to an invertible change on the two output blocks. The orbit exclusions thus descend to every represented support. The remaining six represent 2,376 raw supports or 96 signed representatives. The separate single-site ±2 energy-four case is outside this four-unit enumeration and was addressed by the earlier shared-lift note. No global endpoint or priority claim follows.

## Exact sign transfer at matched precision two

For a coordinatewise diagonal sign operation D, one has

    D(2T+R+4B) = 2T+DR+4(DB+(DT−T)/2).

The correction stays integral and the operation is invertible. For each surviving support of four cells, the twelve local sign incidence vectors span F₂⁴: the script explicitly enumerates all twelve masks and checks their XOR span has size sixteen. Thus the 96 signed representatives collapse to six exact feasibility questions (ordinary or border CP) at d=Q=2, without imposing any restriction on integer B. With general v₂(d)=v₂(Q)=1 the congruence version holds 2-adically, but exact integral sign transfer need not hold when Q has an odd factor.

## Reproduction

From the root, run `node supplements/oa-cut-rigidity/new-evidence/check_tensor_lift_obstruction.js`. The earlier common-lift checker supplies the full orbit enumeration, and the new calculation verifies every sign-specific obstruction over all arbitrary integer corrections via finite algebraic certificates. The separate sign test checks the six residual support classes. These computations do not assert existence in the remaining cases or formalization in Lean.

**Follow-up:** [Exact 2-integral product count](Integral-Energy-Four-Exact-Rank.md) closes all six remaining cases under the restriction that every summand is a product of factors integral at 2, and supplies a seven-product integer lift. This restriction cannot be removed using cut saturation alone. The unrestricted ordinary and border CP problems remain open.

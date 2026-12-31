# Q=3 OLS3: joined nonzero five-minor theorem
## 三元精度的整数矩阵下界，Lean 4.37.1 + pinned Mathlib

Research supplement, not peer reviewed. This is an actual matrix theorem, not a finite case count or a supplied-Hadamard-interface theorem.

### Exact statements

For arbitrary integer matrices M,B of shape 9×9 define

    energy M = Σ_i Σ_j (M i j)^2
    lift3 M B i j = M i j + 3·[i=j] + 9·B i j.

Here energy is an integer and B is completely unrestricted. The top theorem in **TernaryMatrixBridge.lean** is:

    theorem ternary_five_minor_nonzero (M B : Mat9) (he : energy M ≤ 9) :
        ∃ (r c : Fin 5 ↪ Fin 9), ((lift3 M B).submatrix r c).det ≠ 0

The determinant is the actual Mathlib determinant of the chosen integer submatrix. The row and column coordinate maps r,c are injective. There is no supplied bound on rank, residual support, Smith basis, primitive kernel, Hadamard inequality, or existence of a residual minor.

The final module **TernaryFourFactor.lean** proves, for every characteristic-zero commutative ring K and all U of shape 9×4 and V of shape 4×9,

    (lift3 M B).map (Int.castRingHom K) ≠ U*V

under the same energy hypothesis. It also proves **ternary_lift_no_four_products**: no entrywise expansion into four products of four unary factors is possible after any balanced row/column coordinate grouping (the four coordinate projections are arbitrary functions Fin 9 → Fin 3). This is the actual factorization consequence of the nonzero determinant, not a postulated rank-to-minor inequality.

**Boundary:** the finite integer matrix lower bound and the displayed four-product obstruction are joined Lean theorems. For OLS3, reindexing a balanced cut by the nine codewords gives each pair projection a unique label, its target becomes I₉ and squared residual energy is unchanged. The same integral model thus applies to that tensor cut. The elementary reindexing of the concrete OA tensor and its identification with an ordinary tensor-rank definition are not in these five modules. For complex border rank, all five-minor equations vanish on each sum of at most four simple products, and the vanishing locus is closed; the nonzero determinant excludes membership in its closure. The same holds for Euclidean real border rank. This last geometric continuity implication is a **written** proof, not formalized here. The separate Q=3 five-term algebra witness provides the upper bound; it is not re-proved in these modules.

### Proof chain

1. **TernaryEnergy.lean** uses literal finite sums of integer squares. A nonzero row costs at least 1; an energy-one nonzero row has exactly one signed unit. With n≥4, a nonzero n×n determinant and energy≤n+3 allow such a unit row. Deleting that row and a column loses at least one energy unit. A three-row core of per-row energy≤2 has a zero in each row and entry magnitudes at most one; a 27-branch zero-position argument bounds the explicit three-by-three determinant expression by two. It also checks rectangle-energy accounting outside a selected row and column set.
2. **TernarySmallDet.lean** links these exact expressions to actual Mathlib determinants; row-cofactor expansion at each unit row preserves absolute determinant. The three-by-three case reduces to two-by-two after a unit row or to the bounded explicit core otherwise. The two-by-two bound uses elementary square inequalities. Consequently any integral 5×5 matrix of energy≤8 has determinant magnitude≤2, so a nonzero five-minor divisible by 3 costs≥9. This is a fully checked alternative to the written Hadamard argument.
3. **TernaryMinor.lean** works with actual lifts. If all lift five-minors vanish then the residual five-minors vanish mod 3. A nonzero residual five-minor therefore uses all nine allowed energy units inside its selected 5×5 rectangle S×D. The four outside-S rows of M are zero. Use these rows and matching columns plus i,j∈S. Divide the four outside rows of the selected lift minor by 3, which is integer-valued. The reduction mod3 has I₄ at its top left and a zero final-column top block. Expanding its last column proves 3 divides Mᵢⱼ. Since S and D intersect, an independent nonzero residual column all divisible by 3 consumes ≥9 energy on its own, with another nonzero column adding ≥1. Contradiction. This replaces the saturated-integer-kernel argument; no such theorem is assumed.
4. **TernaryMatrixBridge.lean** removes the existence premise on the residual five-minor. If all five-minors of both Y=lift3 and M vanish, then det(Y−M)=0 by alternating multilinearity in rows: each mixed-row determinant contains at least five rows from one of the source matrices; Laplace expansion through the remaining rows gives zero. But Y−M=3(I₉+3B), whose determinant is nonzero by reduction of the factor I₉+3B mod3 to I₉. This supplies a nonzero residual minor; composing with the previous result gives the unrestricted matrix theorem.
5. **TernaryFourFactor.lean** shows that selecting five rows and columns of U*V would leave a product of 5×4 and 4×5 factors. Pad them by a zero column and a zero row, respectively. The ordinary square determinant multiplication gives zero, contradicting the nonzero integer minor under the injective integer cast to K. Four CP products provide just such a factorization by multiplying each of the two pairs of unary factors. No geometric secant-closure inference is claimed by Lean.

### Version and verification

Lean **4.37.1**, kernel build commit **6be762c4573d467cf3159beda61a8e74cc269a36**.
Mathlib **v4.37.1**, pinned commit **58f6e1abecd1dd1ec62c854c5c1d0aa266502bc**. The existing recovered Mathlib cache was reused. Only 51 absent dependencies of Mathlib.LinearAlgebra.Matrix.Determinant.Basic were compiled in a private single-thread overlay, without installing another Mathlib, modifying the pinned shared cache, or touching external repositories. The cache and .olean files do not belong to the distributed research source.

From a Lean project's environment with this exact built Mathlib on LEAN_PATH, run:

    bash replay.sh

The script rebuilds the five modules with warnings as errors and runs the separate Lean checker (leanchecker -v) on each. The printed axiom reports concern the named new declarations only, not a count of imported Mathlib statements. They do not include sorryAx, Lean.ofReduceBool, or any nonstandard axiom. No native_decide or unchecked certificate is required. Logs refer to this precise version and module chain; the five modules are the proof, not a reported successful execution of an unrelated search.

**中文结论：** 对任意九阶整数修正矩阵 B，残差平方和≤9，模三匹配模型的修正矩阵必有非零五阶子式。整个整数矩阵证明、四维矩阵中介分解排除及四项坐标展开排除均使用真实 Mathlib 行列式接口。未把 CP 边界的几何闭性、具体四阶张量重标号或另一包的五项构造混入本次已形式化范围。未经同行评审。

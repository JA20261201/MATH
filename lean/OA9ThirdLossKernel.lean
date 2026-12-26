import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-! Rank-saturating low-rank updates. This is the field-linear step in
section 1 of Ternary-Third-Loss-Modular-Obstruction, not the entire
third-loss theorem. The base may be an arbitrary invertible operator. -/
namespace OA9Third.KernelBridge

variable {K V W : Type*} [Field K] [AddCommGroup V] [Module K V]
  [AddCommGroup W] [Module K W]

/-- Projection along the residual column selectors identifies the kernels
of the two updates. No invertibility of the small update is required. -/
def swappedKernel (U : W →ₗ[K] V) (L : V →ₗ[K] W) :
    LinearMap.ker (LinearMap.id + U.comp L) ≃ₗ[K]
      LinearMap.ker (LinearMap.id + L.comp U) where
  toFun x := ⟨L x.1, by
    have hx : x.1 + U (L x.1) = 0 := x.2
    change L x.1 + L (U (L x.1)) = 0
    simpa only [map_add, map_zero] using congrArg L hx⟩
  invFun y := ⟨-U y.1, by
    have hy : y.1 + L (U y.1) = 0 := y.2
    change -U y.1 + U (L (-U y.1)) = 0
    rw [map_neg, map_neg, ← neg_add, ← map_add, hy, map_zero, neg_zero]⟩
  left_inv x := by
    apply Subtype.ext
    have hx : x.1 + U (L x.1) = 0 := x.2
    change -U (L x.1) = x.1
    exact (eq_neg_of_add_eq_zero_left hx).symm
  right_inv y := by
    apply Subtype.ext
    have hy : y.1 + L (U y.1) = 0 := y.2
    change L (-U y.1) = y.1
    rw [map_neg]
    exact (eq_neg_of_add_eq_zero_left hy).symm
  map_add' _ _ := Subtype.ext (map_add L _ _)
  map_smul' _ _ := Subtype.ext (map_smul L _ _)

/-- If an update through W removes at least dim(W) dimensions, its reverse
block must be exactly minus the identity, not merely singular. In the note
use K = ℚ, V = ℚ⁹, W = ℚ³, base = dN, U = selector times sign, and L = Vᵀ. -/
theorem reverse_block_of_saturated_update [FiniteDimensional K V] [FiniteDimensional K W]
    (base : V ≃ₗ[K] V) (U : W →ₗ[K] V) (L : V →ₗ[K] W)
    (h : Module.finrank K (LinearMap.range (base.toLinearMap + U.comp L)) +
      Module.finrank K W ≤ Module.finrank K V) :
    L.comp (base.symm.toLinearMap.comp U) = -LinearMap.id := by
  let T := base.toLinearMap + U.comp L
  let U' := base.symm.toLinearMap.comp U
  have hk : LinearMap.ker T = LinearMap.ker (LinearMap.id + U'.comp L) := by
    ext x
    change (base x + U (L x) = 0) ↔ (x + base.symm (U (L x)) = 0)
    constructor
    · intro hx
      simpa using congrArg base.symm hx
    · intro hx
      simpa using congrArg base hx
  have hr := T.finrank_range_add_finrank_ker
  change Module.finrank K (LinearMap.range T) + Module.finrank K W ≤ Module.finrank K V at h
  have hn : Module.finrank K W ≤ Module.finrank K (LinearMap.ker T) := by omega
  rw [hk, (swappedKernel U' L).finrank_eq] at hn
  have htop : LinearMap.ker (LinearMap.id + L.comp U') = ⊤ :=
    Submodule.eq_top_of_finrank_eq (le_antisymm (Submodule.finrank_le _) hn)
  have hz : (LinearMap.id + L.comp U') = 0 := LinearMap.ker_eq_top.mp htop
  ext w
  have he := LinearMap.congr_fun hz w
  change w + L (U' w) = 0 at he
  change L (U' w) = -w
  exact eq_neg_of_add_eq_zero_left ((add_comm _ _).trans he)


/-- Read the selected columns of an ambient vector. -/
def gather {n k : ℕ} (J : Fin k → Fin n) :
    (Fin n → K) →ₗ[K] (Fin k → K) where
  toFun x j := x (J j)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- The actual 9-by-9/3-position cut: for a signed coordinate-column map
U and a selector J the rank bound forces all nine reverse entries at once.
No injectivity of I or J and no desired block identity is assumed.
For i=j the right side is -1; otherwise it is 0. -/
theorem reverse_entry_of_rank_le_six
    (base : (Fin 9 → K) ≃ₗ[K] (Fin 9 → K))
    (U : (Fin 3 → K) →ₗ[K] (Fin 9 → K))
    (I J : Fin 3 → Fin 9) (s : Fin 3 → K)
    (hU : ∀ j, U (Pi.single j 1) = Pi.single (I j) (s j))
    (hr : Module.finrank K (LinearMap.range (base.toLinearMap + U.comp (gather J))) ≤ 6)
    (i j : Fin 3) :
    base.symm (Pi.single (I j) (s j)) (J i) = -((Pi.single j (1 : K) : Fin 3 → K) i) := by
  have hdim : Module.finrank K (LinearMap.range (base.toLinearMap + U.comp (gather J))) +
      Module.finrank K (Fin 3 → K) ≤ Module.finrank K (Fin 9 → K) := by
    simp only [Module.finrank_fintype_fun_eq_card, Fintype.card_fin]
    omega
  have hu := reverse_block_of_saturated_update base U (gather J) hdim
  have he := congrFun (LinearMap.congr_fun hu (Pi.single j 1)) i
  change base.symm (U (Pi.single j 1)) (J i) = -((Pi.single j (1 : K) : Fin 3 → K) i) at he
  rwa [hU] at he

#print axioms reverse_entry_of_rank_le_six

#print axioms swappedKernel
#print axioms reverse_block_of_saturated_update
end OA9Third.KernelBridge

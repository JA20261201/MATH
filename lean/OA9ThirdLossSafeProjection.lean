import Mathlib.NumberTheory.Padics.PadicNorm
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-! A finite p-adic maximum principle for the rational pair-space graphs.
The unsafe-coordinate graph equations and dimension lower bound are hypotheses;
neither the flattening reduction nor the border-rank limit is assumed formalized. -/
namespace OA9Third.SafeProjection

variable {ι : Type*} [Fintype ι] [Nonempty ι]
variable {p : ℕ} [Fact p.Prime]

/-- Zero coefficients allow the graph formula on one fibre to be padded by zero. -/
def Contracting (p : ℕ) (safe : Finset ι) (h : ι → ℚ) : Prop :=
  ∀ w ∉ safe, ∃ a : ι → ℚ, (∀ i, padicNorm p (a i) < 1) ∧ h w = ∑ i, a i * h i

/-- A nonzero vector has a globally norm-maximal safe coordinate. -/
theorem exists_safe_max {safe : Finset ι} {h : ι → ℚ} (hg : Contracting p safe h)
    (hne : h ≠ 0) : ∃ j ∈ safe, ∀ i, padicNorm p (h i) ≤ padicNorm p (h j) := by
  classical
  obtain ⟨j, hj⟩ := Finite.exists_max (fun i => padicNorm p (h i))
  have hjpos : 0 < padicNorm p (h j) := by
    by_contra! hzero
    apply hne
    funext i
    exact padicNorm.zero_of_padicNorm_eq_zero (le_antisymm ((hj i).trans hzero) (padicNorm.nonneg _))
  refine ⟨j, ?_, hj⟩
  by_contra hbad
  obtain ⟨a, ha, heq⟩ := hg j hbad
  have hlt : padicNorm p (∑ i, a i * h i) < padicNorm p (h j) := by
    refine padicNorm.sum_lt' ?_ hjpos
    intro i _
    rw [padicNorm.mul]
    calc
      _ ≤ padicNorm p (a i) * padicNorm p (h j) :=
        mul_le_mul_of_nonneg_left (hj i) (padicNorm.nonneg _)
      _ < 1 * padicNorm p (h j) := mul_lt_mul_of_pos_right (ha i) hjpos
      _ = _ := one_mul _
  rw [← heq] at hlt
  exact (lt_irrefl _) hlt

/-- Restriction to a chosen finite coordinate set. -/
def restrict (W : Submodule ℚ (ι → ℚ)) (safe : Finset ι) : W →ₗ[ℚ] (safe → ℚ) where
  toFun h j := h.1 j.1
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem restrict_injective {W : Submodule ℚ (ι → ℚ)} {safe : Finset ι}
    (hg : ∀ h : W, Contracting p safe h.1) : Function.Injective (restrict W safe) := by
  classical
  intro x y hxy
  by_contra hne
  have hv : (x - y : W).1 ≠ 0 := by
    intro he
    apply hne
    apply sub_eq_zero.mp
    exact Subtype.ext he
  obtain ⟨j, hj, hmax⟩ := exists_safe_max (hg (x-y)) hv
  have hz : (x - y : W).1 j = 0 := by
    have he := congrFun hxy (⟨j, hj⟩ : safe)
    exact sub_eq_zero.mpr he
  apply hv
  funext i
  apply padicNorm.zero_of_padicNorm_eq_zero (p := p)
  have hi := hmax i
  rw [hz, padicNorm.zero] at hi
  exact le_antisymm hi (padicNorm.nonneg _)

/-- When the dimension lower bound equals the safe count (six in the OA),
restriction is an isomorphism; arbitrary exact safe-coordinate data lift uniquely. -/
theorem restrict_bijective {W : Submodule ℚ (ι → ℚ)} {safe : Finset ι}
    (hg : ∀ h : W, Contracting p safe h.1) (hd : safe.card ≤ Module.finrank ℚ W) :
    Function.Bijective (restrict W safe) := by
  have hinj := restrict_injective hg
  refine ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank ?_).mp hinj⟩
  apply le_antisymm (LinearMap.finrank_le_finrank_of_injective hinj)
  simpa only [Module.finrank_fintype_fun_eq_card, Fintype.card_coe] using hd

/-- If safe coordinates are integral, every coordinate is integral. -/
theorem norm_le_one_of_safe {safe : Finset ι} {h : ι → ℚ} (hg : Contracting p safe h)
    (hs : ∀ j ∈ safe, padicNorm p (h j) ≤ 1) (i : ι) : padicNorm p (h i) ≤ 1 := by
  by_cases hzero : h = 0
  · simp [hzero]
  obtain ⟨j, hj, hm⟩ := exists_safe_max hg hzero
  exact (hm i).trans (hs j hj)

omit [Nonempty ι] in
/-- The sharper coefficient bound is retained on unsafe fibres: if coefficients
have norm at most |Q|_p, then unsafe integral-input coordinates have this same bound. -/
theorem unsafe_norm_le {h a : ι → ℚ} {w : ι} {Q : ℚ}
    (hi : ∀ i, padicNorm p (h i) ≤ 1)
    (ha : ∀ i, padicNorm p (a i) ≤ padicNorm p Q) (he : h w = ∑ i, a i * h i) :
    padicNorm p (h w) ≤ padicNorm p Q := by
  rw [he]
  refine padicNorm.sum_le' ?_ (padicNorm.nonneg _)
  intro i _
  rw [padicNorm.mul]
  calc
    _ ≤ padicNorm p Q * 1 :=
      mul_le_mul (ha i) (hi i) (padicNorm.nonneg _) (padicNorm.nonneg _)
    _ = _ := mul_one _

/-- Exact Kronecker-delta lift with p-integral coordinates. In particular this
does not replace exact equality on safe coordinates by a congruence. -/
theorem normalized_lift {W : Submodule ℚ (ι → ℚ)} {safe : Finset ι}
    (hg : ∀ h : W, Contracting p safe h.1) (hd : safe.card ≤ Module.finrank ℚ W)
    (z : safe) : ∃ h : W, h.1 z = 1 ∧ (∀ j : safe, j ≠ z → h.1 j = 0) ∧
      ∀ i, padicNorm p (h.1 i) ≤ 1 := by
  classical
  obtain ⟨h, hh⟩ := (restrict_bijective hg hd).surjective (fun j => if j = z then 1 else 0)
  have he (j : safe) : h.1 j = if j = z then 1 else 0 := congrFun hh j
  refine ⟨h, by simp [he z], fun j hj => by simp [he j, hj], ?_⟩
  apply norm_le_one_of_safe (hg h)
  intro i hi
  have ht := he ⟨i, hi⟩
  change h.1 i = _ at ht
  rw [ht]
  split <;> simp

#print axioms normalized_lift
#print axioms norm_le_one_of_safe
#print axioms unsafe_norm_le
#print axioms exists_safe_max
#print axioms restrict_injective
#print axioms restrict_bijective
end OA9Third.SafeProjection

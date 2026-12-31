import OA9ThirdLossSafeProjection
import Mathlib.Tactic

/-! The p-adic graph contradiction on a whole prolongation space.
The hypotheses are graph equations on every vector, not on a presumed
normalized lift. The lift is constructed by the finite-dimensional maximum
principle. All sums are indexed by the full domain, with zero coefficients
outside each relevant fibre. -/
namespace OA9Third.GraphContradiction

open OA9Third.SafeProjection

variable {ι : Type*} [Fintype ι] [Nonempty ι]
variable {p : ℕ} [Fact p.Prime]

/-- Each unsafe position has a graph equation with Q times integral coefficients. -/
def QGraphs (p : ℕ) (Q : ℚ) (safe : Finset ι) (W : Submodule ℚ (ι → ℚ)) : Prop :=
  ∀ h : W, ∀ i ∉ safe, ∃ a : ι → ℚ,
    (∀ j, padicNorm p (a j) ≤ 1) ∧ h.1 i = Q * ∑ j, a j * h.1 j

/-- Contradiction between two fibres at w: the first has a unique safe
contributor z, the second has none; the first coefficient is too large
p-adically to be cancelled by unsafe coordinates. -/
theorem no_large_reverse (Q : ℚ) (safe : Finset ι) (W : Submodule ℚ (ι → ℚ))
    (hq0 : Q ≠ 0) (hq : padicNorm p Q < 1)
    (hg : QGraphs p Q safe W) (hd : safe.card ≤ Module.finrank ℚ W)
    (z : safe) (w : ι) (u v : ι → ℚ)
    (hu : ∀ j, padicNorm p (u j) ≤ 1)
    (hv : ∀ j, padicNorm p (v j) ≤ 1)
    (hvz : v z.val = 0)
    (hp : ∀ h : W, h.1 w = Q * ∑ j, u j * h.1 j)
    (hh : ∀ h : W, h.1 w = Q * ∑ j, v j * h.1 j) :
    padicNorm p (u z.val) ≤ padicNorm p Q := by
  classical
  have hc : ∀ h : W, Contracting p safe h.1 := by
    intro h i hi
    obtain ⟨a, ha, he⟩ := hg h i hi
    refine ⟨fun j => Q*a j, ?_, ?_⟩
    · intro j
      rw [padicNorm.mul]
      calc
        _ ≤ padicNorm p Q * 1 :=
          mul_le_mul_of_nonneg_left (ha j) (padicNorm.nonneg _)
        _ < 1 := by simpa using hq
    · rw [he, Finset.mul_sum]
      simp_rw [mul_assoc]
  obtain ⟨h, hz, hsafe, hi⟩ := normalized_lift hc hd z
  have huN (i : ι) (hn : i ∉ safe) : padicNorm p (h.1 i) ≤ padicNorm p Q := by
    obtain ⟨a, ha, he⟩ := hg h i hn
    rw [he, padicNorm.mul]
    calc
      _ ≤ padicNorm p Q * 1 := by
        apply mul_le_mul_of_nonneg_left _ (padicNorm.nonneg _)
        apply padicNorm.sum_le' _ (by norm_num)
        intro j _
        rw [padicNorm.mul]
        calc
          _ ≤ 1 * 1 := mul_le_mul (ha j) (hi j) (padicNorm.nonneg _) (by norm_num)
          _ = 1 := by norm_num
      _ = _ := mul_one _
  have hE : (∑ j, u j * h.1 j) = ∑ j, v j * h.1 j :=
    mul_left_cancel₀ hq0 ((hp h).symm.trans (hh h))
  have hV : padicNorm p (∑ j, v j * h.1 j) ≤ padicNorm p Q := by
    apply padicNorm.sum_le' _ (padicNorm.nonneg _)
    intro j _
    by_cases hs : j ∈ safe
    · by_cases hj : j = z.val
      · subst j
        simp [hvz, padicNorm.nonneg]
      · have hn := hsafe ⟨j,hs⟩ (by intro e; exact hj (congrArg Subtype.val e))
        change h.1 j = 0 at hn
        simp [hn, padicNorm.nonneg]
    · rw [padicNorm.mul]
      calc
        _ ≤ 1 * padicNorm p Q :=
          mul_le_mul (hv j) (huN j hs) (padicNorm.nonneg _) (by norm_num)
        _ = _ := one_mul _
  have hU : padicNorm p (∑ j ∈ (Finset.univ.erase z.val), u j * h.1 j) ≤ padicNorm p Q := by
    apply padicNorm.sum_le' _ (padicNorm.nonneg _)
    intro j hj
    have hnz := (Finset.mem_erase.mp hj).1
    by_cases hs : j ∈ safe
    · have hn := hsafe ⟨j,hs⟩ (by intro e; exact hnz (congrArg Subtype.val e))
      change h.1 j = 0 at hn
      simp [hn, padicNorm.nonneg]
    · rw [padicNorm.mul]
      calc
        _ ≤ 1 * padicNorm p Q :=
          mul_le_mul (hu j) (huN j hs) (padicNorm.nonneg _) (by norm_num)
        _ = _ := one_mul _
  have hsplit : (∑ j ∈ (Finset.univ.erase z.val), u j * h.1 j) + u z.val =
      ∑ j, u j * h.1 j := by
    simpa only [hz, mul_one] using
      (Finset.sum_erase_add (s := Finset.univ) (f := fun j => u j * h.1 j) (Finset.mem_univ z.val))
  have hrev : u z.val = (∑ j, v j * h.1 j) -
      (∑ j ∈ (Finset.univ.erase z.val), u j * h.1 j) := by
    rw [← hE, ← hsplit]
    ring
  rw [hrev]
  exact (padicNorm.sub).trans (max_le hV hU)

/-- A genuine first-order reverse congruence is incompatible with the
fiber bound, even without choosing a residue-ring representative. -/
theorem reverse_norm_large (Q d s b u : ℚ)
    (hs : padicNorm p s = 1)
    (hval : padicNorm p Q ^ 2 < padicNorm p d)
    (hdiv : padicNorm p (d*s - Q*b) ≤ padicNorm p Q ^ 2)
    (hcong : padicNorm p (u-b) ≤ padicNorm p Q) :
    padicNorm p Q < padicNorm p u := by
  by_contra! hu
  have hb : padicNorm p b ≤ padicNorm p Q := by
    have he : b = u - (u-b) := by ring
    rw [he]
    exact padicNorm.sub.trans (max_le hu hcong)
  have hqb : padicNorm p (Q*b) ≤ padicNorm p Q ^ 2 := by
    rw [padicNorm.mul, pow_two]
    exact mul_le_mul_of_nonneg_left hb (padicNorm.nonneg _)
  have hds : padicNorm p (d*s) ≤ padicNorm p Q ^ 2 := by
    have he : d*s = (d*s - Q*b) - (-(Q*b)) := by ring
    rw [he]
    apply padicNorm.sub.trans
    rw [padicNorm.neg]
    exact max_le hdiv hqb
  rw [padicNorm.mul, hs, mul_one] at hds
  exact (not_lt_of_ge hds) hval

#print axioms no_large_reverse
#print axioms reverse_norm_large
end OA9Third.GraphContradiction

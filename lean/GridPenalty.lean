import RankSavingScale
import RankSavingXor

/-! Precision cost for a coefficient approaching a fixed non-dyadic limit.
The Walsh specialization uses only the projection onto j ⊗ j ⊗ f. -/
noncomputable section
open Matrix Finset
namespace Saving.Template

/-- Clearing denominators leaves a nonzero integer, even for negative y. -/
theorem dyadicGap {n K m p : ℕ} {C y : ℝ}
    (ho : Odd n) (hn : 1 < n) (hd : n ∣ K) (hk : 0 < K)
    (close : |y - 1 / (K:ℝ)^2| ≤ C / (2:ℝ)^m)
    (grid : whole ((2:ℝ)^p * y)) :
    (2:ℝ)^m ≤ (K:ℝ)^2 * C * (2:ℝ)^p := by
  obtain ⟨z,hz⟩ := grid
  let a : ℤ := (K:ℤ)^2 * z - 2^p
  have ha : a ≠ 0 := by
    intro e
    have h : (n:ℤ) ∣ (2:ℤ)^p := by
      rw [← sub_eq_zero.mp e]
      exact dvd_mul_of_dvd_left
        (dvd_pow (Nat.cast_dvd_cast hd) (by decide : 2 ≠ 0)) _
    have hp : n ∣ 2^p := by exact_mod_cast h
    exact (Nat.ne_of_gt hn) ((ho.coprime_two_right.pow_right p).eq_one_of_dvd hp)
  have h1 : (1:ℝ) ≤ |(a:ℝ)| := by exact_mod_cast Int.one_le_abs ha
  have e : (a:ℝ) = (K:ℝ)^2 * (2:ℝ)^p * (y - 1 / (K:ℝ)^2) := by
    unfold a
    push_cast
    rw [← hz]
    field_simp
  rw [e,abs_mul,abs_of_nonneg (by positivity : 0 ≤ (K:ℝ)^2 * (2:ℝ)^p)] at h1
  have h2 := h1.trans (mul_le_mul_of_nonneg_left close (by positivity))
  rw [← mul_div_assoc, le_div_iff₀ (by positivity)] at h2
  simpa only [one_mul, mul_right_comm _ C] using h2

/-- Truncated subtraction also covers grids with fewer than 2m bits. -/
theorem gridPenaltyAll {n K m p : ℕ} {C y : ℝ}
    (ho : Odd n) (hn : 1 < n) (hd : n ∣ K) (hk : 0 < K)
    (close : |y - 1 / (K:ℝ)^2| ≤ C / (2:ℝ)^m)
    (grid : whole ((2:ℝ)^p * y / ((2:ℝ)^m)^2)) :
    (2:ℝ)^m ≤ (K:ℝ)^2 * C * (2:ℝ)^(p - 2*m) := by
  apply dyadicGap ho hn hd hk close
  obtain ⟨z,hz⟩ := grid
  refine ⟨2^(2*m-p) * z, ?_⟩
  push_cast
  rw [← hz, ← pow_mul', ← mul_div_assoc, ← mul_assoc, ← pow_add,
      show 2*m-p+p = p-2*m+2*m by omega, pow_add]
  field_simp

/-- For t = 2^m larger than K²C, the grid for y/t² costs at least
3m minus a constant number of fractional bits. -/
theorem gridPenalty {n K m p : ℕ} {C y : ℝ}
    (ho : Odd n) (hn : 1 < n) (hd : n ∣ K) (hk : 0 < K)
    (large : (K:ℝ)^2 * C < (2:ℝ)^m)
    (close : |y - 1 / (K:ℝ)^2| ≤ C / (2:ℝ)^m)
    (grid : whole ((2:ℝ)^p * y / ((2:ℝ)^m)^2)) :
    (2:ℝ)^(3*m) ≤ (K:ℝ)^2 * C * (2:ℝ)^p := by
  have h := gridPenaltyAll ho hn hd hk close grid
  have hp : 2*m ≤ p := by
    by_contra! hlt
    rw [Nat.sub_eq_zero_of_le hlt.le, pow_zero, mul_one] at h
    exact large.not_ge h
  have hh := mul_le_mul_of_nonneg_right h (by positivity : 0 ≤ (2:ℝ)^(2*m))
  rwa [← pow_add, show m+2*m = 3*m by omega, mul_assoc _ ((2:ℝ)^(p-2*m)),
    ← pow_add, Nat.sub_add_cancel hp] at hh

namespace Walsh
variable {ι : Type} [Fintype ι] {xs : List ℚ} {d : ℕ} (w : Walsh ι xs d)

/-- Both input coefficients and the output along j may vary freely. -/
def perturbed (a b y g : ℚ → ℝ) : Ten ι :=
  ∑ i ∈ xs.toFinset, box (a i • w.f i + w.j) (b i • w.f i + w.j)
    (y i • w.f i + g i • w.j)

lemma perturbedCentre (a b y g : ℚ → ℝ) {i : ℚ} (hi : i ∈ xs) :
    proj w.j w.j (w.f i) (w.perturbed a b y g) = y i * ((2:ℝ)^d)^3 := by
  unfold perturbed
  rw [map_sum, sum_eq_single_of_mem i (List.mem_toFinset.mpr hi)]
  · simp [boxProj, dotProduct_add, dotProduct_smul, w.fj i hi, w.ff i hi i hi,
      dotProduct_comm w.j (w.f i), w.jj]
    ring
  intro j hj ne
  simp [boxProj, dotProduct_add, dotProduct_smul, w.fj i hi,
    w.ff i hi j (List.mem_toFinset.mp hj), ne]

/-- Contracting the original grid with integral characters costs just 2d bits. -/
theorem perturbedGrid {a b y g : ℚ → ℝ} {i : ℚ} (hi : i ∈ xs)
    {m p : ℕ} {A : Ten ι}
    (low : ((2:ℝ)^d * ((2:ℝ)^m)^2) • A = w.perturbed a b y g)
    (grid : integerRows ((2:ℝ)^p • A)) :
    whole ((2:ℝ)^(p+2*d) * y i / ((2:ℝ)^m)^2) := by
  obtain ⟨z,hz⟩ := projWhole w.ij w.ij (w.if' i hi) grid
  have h := congrArg (proj w.j w.j (w.f i)) low
  rw [map_smul, smul_eq_mul] at hz
  rw [map_smul, smul_eq_mul, w.perturbedCentre _ _ _ _ hi] at h
  refine ⟨z, ?_⟩
  rw [← hz, pow_add, pow_mul', div_eq_iff (by positivity)]
  apply mul_left_cancel₀ (show (2:ℝ)^d ≠ 0 by positivity)
  linear_combination -(2:ℝ)^p * h

theorem walshGridPenalty {a b y g : ℚ → ℝ} {i : ℚ} (hi : i ∈ xs)
    {n K m p : ℕ} {C : ℝ} {A : Ten ι}
    (ho : Odd n) (hn : 1 < n) (hd : n ∣ K) (hk : 0 < K)
    (large : (K:ℝ)^2 * C < (2:ℝ)^m)
    (close : |y i - 1 / (K:ℝ)^2| ≤ C / (2:ℝ)^m)
    (low : ((2:ℝ)^d * ((2:ℝ)^m)^2) • A = w.perturbed a b y g)
    (grid : integerRows ((2:ℝ)^p • A)) :
    (2:ℝ)^(3*m) ≤ (K:ℝ)^2 * C * (2:ℝ)^(p+2*d) :=
  gridPenalty ho hn hd hk large close (w.perturbedGrid hi low grid)

end Walsh
end Saving.Template

#print axioms Saving.Template.gridPenalty
#print axioms Saving.Template.Walsh.walshGridPenalty

import NoScaleCore
import RankSavingLaw

/-! Explicit estimates for centered nodes. The last two theorems take
coefficient and input bounds as hypotheses and bound a rounded entry. -/
noncomputable section
namespace Saving.Centered
open Finset RankSaving

def nodes (h : ℕ) : List ℚ :=
  (List.range (2*h+1)).map (fun i => (i:ℚ) - h)

def majorants (h : ℕ) : ℚ × ℚ :=
  let r := 2*h+1
  let xs := nodes h
  let w := fun b => |weight xs b|
  ((xs.map (fun b => (1+|b|)^2*(1+w b*|b|^(r+1)))).sum / (r+1),
    (xs.map (fun b => 2+2*|b|+w b*(|b|^r+|b|^(r+2)))).sum / (r+1))

def data (h M : ℕ) (a b : ℚ) : Prop :=
  let xs := nodes h
  let r := 2*h+1
  xs.Nodup ∧ xs.length = r ∧ (majorants h).1 < a ∧ (majorants h).2 < b ∧
  ∀ i ∈ xs, ((M:ℚ)^r * weight xs i / (r+1)).den = 1

instance (h M : ℕ) (a b : ℚ) : Decidable (data h M a b) := by
  unfold data
  infer_instance

set_option maxHeartbeats 3000000 in
theorem dataSeven : data 3 30 49 14 := by decide +kernel

set_option maxHeartbeats 6000000 in
theorem dataFifteen : data 7 30030 6624 812 := by decide +kernel

variable {r : ℕ}

/-- Each term has two input entries u and v. Output coordinates y already
include the normalization by the square of the evaluation parameter. -/
def residual (s a b : ℝ) (p : ℕ) (u v y : Fin r → ℝ) :=
  a/s^2 + b/s + ∑ i, u i*v i*((⌊(2:ℝ)^p * y i⌋:ℝ)/2^p - y i)

lemma estimate {k p j m : ℕ} {M H a b C D : ℝ} (u v y : Fin r → ℝ)
    (hk : j ≤ k) (hp : 2*k+m ≤ p) (hm : 0 < M) (hh : 0 ≤ H)
    (ha : |a| ≤ C) (hb : |b| ≤ D)
    (hu : ∀ i, |u i| ≤ M*2^k+H) (hv : ∀ i, |v i| ≤ M*2^k+H) :
    |residual (M*2^k) a b p u v y| ≤
      C/(M*2^j)^2 + D/(M*2^j) + r*((M+H/2^j)^2/2^m) := by
  have le : (2:ℝ)^j ≤ 2^k := pow_le_pow_right₀ (by norm_num) hk
  have ml := mul_le_mul_of_nonneg_left le hm.le
  have aux (i : Fin r) :
      |u i*v i*((⌊(2:ℝ)^p * y i⌋:ℝ)/2^p - y i)| ≤ (M+H/2^j)^2/2^m := by
    have floor : |(⌊(2:ℝ)^p * y i⌋:ℝ)/2^p - y i| ≤ 1/2^p := by
      rw [div_sub' (by positivity : (2:ℝ)^p ≠ 0),abs_div,abs_of_pos (by positivity : 0 < (2:ℝ)^p)]
      apply div_le_div_of_nonneg_right _ (by positivity)
      rw [abs_le]
      constructor <;> linarith [Int.floor_le ((2:ℝ)^p*y i),Int.lt_floor_add_one ((2:ℝ)^p*y i)]
    rw [abs_mul,abs_mul]
    calc
      _ ≤ (M*2^k+H)*(M*2^k+H)*(1/2^p) := by gcongr <;> first | exact hu i | exact hv i
      _ ≤ (M*2^k+H)*(M*2^k+H)*(1/2^(2*k+m)) := by gcongr; norm_num
      _ = (M+H/2^k)^2/2^m := by rw [pow_add,mul_comm 2 k,pow_mul]; field_simp
      _ ≤ _ := by gcongr
  unfold residual
  apply (abs_add_le _ _).trans
  apply add_le_add
  · apply (abs_add_le _ _).trans
    rw [abs_div,abs_div,abs_of_pos (by positivity : 0 < (M*2^k)^2),
      abs_of_pos (by positivity : 0 < M*2^k)]
    exact add_le_add (div_le_div₀ (le_trans (abs_nonneg _) ha) ha (by positivity)
      (pow_le_pow_left₀ (by positivity) ml 2))
      (div_le_div₀ (le_trans (abs_nonneg _) hb) hb (by positivity) ml)
  exact (abs_sum_le_sum_abs _ _).trans ((sum_le_sum (fun i _ => aux i)).trans (by simp))

theorem entrySeven {q : ℕ} (hq : 24 ≤ q) {a b : ℝ} (u v y : Fin 7 → ℝ)
    (ha : |a| ≤ 49) (hb : |b| ≤ 14) :
    let k := (q+6)/7
    let p := min q (3*k+14)
    (∀ i, |u i| ≤ 30*2^k+4) → (∀ i, |v i| ≤ 30*2^k+4) →
    |residual (30*2^k) a b p u v y| < 1/6 := by
  intro k p hu hv
  have hk : 4 ≤ k := by unfold k; omega
  have hp : 2*k+16 ≤ p := by unfold p k; omega
  exact lt_of_le_of_lt (estimate u v y hk hp (by norm_num) (by norm_num) ha hb hu hv)
    (by norm_num)

theorem entryFifteen {q : ℕ} (hq : 43 ≤ q) {a b : ℝ} (u v y : Fin 15 → ℝ)
    (ha : |a| ≤ 6624) (hb : |b| ≤ 812) :
    let k := (q+14)/15
    let p := min q (3*k+39)
    (∀ i, |u i| ≤ 30030*2^k+8) → (∀ i, |v i| ≤ 30030*2^k+8) →
    |residual (30030*2^k) a b p u v y| < 1/9 := by
  intro k p hu hv
  have hk : 3 ≤ k := by unfold k; omega
  have hp : 2*k+37 ≤ p := by unfold p k; omega
  exact lt_of_le_of_lt (estimate u v y hk hp (by norm_num) (by norm_num) ha hb hu hv)
    (by norm_num)

end Saving.Centered
end

#print axioms Saving.Centered.dataSeven
#print axioms Saving.Centered.dataFifteen
#print axioms Saving.Centered.entrySeven
#print axioms Saving.Centered.entryFifteen

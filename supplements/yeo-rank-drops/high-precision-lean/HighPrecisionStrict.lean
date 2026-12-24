import YeoFinal

namespace YeoMatrixBridge
open ATG Matrix

/-- At higher precision an integral error of energy exactly 2dk is
impossible for d = 2^b ≥ 4 and at least one lost rank. The two
path-length parameters below both use the original q and the same lift K. -/
theorem high_precision_strict (b q k : ℕ) (hb : 2 ≤ b) (hk : 0 < k)
    (hq : b * (2 * 2^b) < q) {n : ℕ} (A K : Mat n)
    (hr : (((2:ℤ)^b • (1:Mat n) + A + ((2:ℤ)^b*(2:ℤ)^q) • K).map
        (fun z=>(z:ℝ))).rank + k ≤ n) :
    k * (2 * 2^b) + 1 ≤ Support.cost A := by
  let t := 2 * 2^b
  have hb' : 0 < b := by omega
  have htq : b*t < q := hq
  have ht : b*t < b+q := by omega
  have ht' : b*(t+1) < b+q := by rw [Nat.mul_add, Nat.mul_one]; omega
  have hd4 : (2:ℕ)^2 ≤ 2^b := pow_le_pow_right₀ (by decide) hb
  have hd : 2 < (2:ℕ)^b := by norm_num at hd4; omega
  have hsq : t < (2^b:ℕ)^2 := by
    change 2 * 2^b < (2^b:ℕ)^2
    rw [pow_two]
    exact Nat.mul_lt_mul_of_pos_right hd (by positivity)
  have lo : k*t ≤ Support.cost A := by
    simpa only [t, min_self] using (matrix_lower b q t k hb' ht A K hr)
  change k*t+1 ≤ Support.cost A
  by_contra! hL
  have eq : Support.cost A = k*t := by omega
  have ns := (matrix_equality b q t k hb' ht le_rfl hsq A K hr eq).1
  obtain ⟨hhi,_⟩ := path_rigidity b q k (t+1) hb' ht' A K ns hr
  rw [← Support.cast_cost] at hhi
  have hh : k*(t+1) ≤ Support.cost A := by exact_mod_cast hhi
  rw [Nat.mul_add, Nat.mul_one] at hh
  omega

#print axioms high_precision_strict
end YeoMatrixBridge

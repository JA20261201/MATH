import Std

namespace Fit

-- Cleared integer inequalities after the approximation step of lem:fit.
-- The residual is strictly positive in this regime.
theorem window_of_fit (b q r m l k g : Nat)
    (hb : 100 ≤ b) (hq : 2 ≤ q) (hr : 3 ≤ r) (hg : 1 ≤ g)
    (hsize : 100 * (b * (q * g)) ≤ m)
    (heq : l * m = r + k)
    (hklo : m ≤ 8 * (b * (q * k)))
    (hkhi : 2 * (b * (q * k)) ≤ m)
    (hlo : m + b * l ≤ b * (q * m) + b)
    (hhi : b * (q * m) ≤ b * l + 2 * m + b) :
    let W := l * m - r + 2
    let d := q * m + 1
    let L := l * d - q * r
    0 < l ∧ 0 < m ∧ 0 < g ∧ W = k + 2 ∧ r - 2 + W = l * m ∧
    L = l + q * (W - 2) ∧ g + 2 ≤ W ∧ 4 * W + 2 * g ≤ m ∧
    2 * g + 2 ≤ L ∧ L + 2 * g < d ∧ d - L - 2 * g ≤ L ∧
    m + 2 * g + 2 ≤ m + 4 * g := by
  have qg : 2 * g ≤ q * g := Nat.mul_le_mul_right g hq
  have bg : b ≤ b * g := Nat.le_mul_of_pos_right b hg
  have bg' : 100 * g ≤ b * g := Nat.mul_le_mul_right g hb
  have bqg : b * g ≤ b * (q * g) := Nat.mul_le_mul_left b (by omega)
  have gk : g ≤ k := by
    apply Classical.byContradiction
    intro h
    have := Nat.mul_le_mul_left b (Nat.mul_le_mul_left q (show k ≤ g by omega))
    omega
  have qk : 2 * k ≤ q * k := Nat.mul_le_mul_right k hq
  have bqk : 100 * (q * k) ≤ b * (q * k) := Nat.mul_le_mul_right _ hb
  have qm : 2 * m ≤ q * m := Nat.mul_le_mul_right m hq
  have bm : 100 * m ≤ b * m := Nat.mul_le_mul_right m hb
  have bqm := Nat.mul_le_mul_left b qm
  rw [Nat.mul_left_comm b 2 m] at bqm
  have ml : m ≤ l := Nat.le_of_mul_le_mul_left (show b * m ≤ b * l by omega) (by omega)
  have upper : l + q * k + 2 * g < q * m + 1 := by
    apply Nat.lt_of_mul_lt_mul_left (a := b)
    simp only [Nat.mul_add, Nat.mul_one, Nat.mul_left_comm b 2 g]
    omega
  have lower : q * m + 1 ≤ 2 * l := by
    refine Nat.le_of_mul_le_mul_left (show b * (q * m + 1) ≤ b * (2 * l) from ?_) (by omega)
    rw [Nat.mul_add, Nat.mul_one, Nat.mul_left_comm b 2 l]
    omega
  have prod : l * (q * m + 1) = q * r + (l + q * k) := by
    rw [Nat.mul_add, Nat.mul_one, Nat.mul_left_comm l q m, heq, Nat.mul_add]
    omega
  dsimp only
  rw [prod, Nat.add_sub_cancel_left, heq, Nat.add_sub_cancel_left, Nat.add_sub_cancel]
  omega

end Fit

#print axioms Fit.window_of_fit

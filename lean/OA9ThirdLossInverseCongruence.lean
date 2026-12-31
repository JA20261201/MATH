import Mathlib.Data.Matrix.Mul
import Mathlib.Tactic.LinearCombination

namespace OA9Third.InverseCongruence
variable {S : Type*} [CommRing S]
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The first-order inverse expansion follows directly from a genuine inverse
in the coefficient ring, without a formal infinite series. -/
theorem inverse_second_order (Q : S) (B P : Matrix ι ι S)
    (hinv : P * (1 + Q • B) = 1) :
    P = 1 - Q • B + Q^2 • (P * B * B) := by
  have h : P + Q • (P * B) = 1 := by
    simpa [Matrix.mul_add, Matrix.mul_smul] using hinv
  have h1 : P = 1 - Q • (P * B) := eq_sub_of_add_eq h
  have h2 : P * B = B - Q • (P * B * B) := by
    have hh := congrArg (fun X => X * B) h1
    simpa [Matrix.sub_mul, Matrix.smul_mul] using hh
  calc
    P = 1 - Q • (P * B) := h1
    _ = 1 - Q • (B - Q • (P * B * B)) := congrArg (fun X => 1 - Q • X) h2
    _ = 1 - Q • B + Q^2 • (P * B * B) := by
      rw [smul_sub, smul_smul, pow_two]
      simp [sub_eq_add_neg, add_assoc, add_comm]

/-- The saturated reverse entry enforces the second-order divisibility
used by the fiber contradiction. P is the inverse over the integral ring. -/
theorem reverse_divisibility (Q d s : S) (B P : Matrix ι ι S)
    (hinv : P * (1 + Q • B) = 1) (i j : ι) (hne : i ≠ j)
    (hrev : P i j = -d*s) : Q^2 ∣ d*s - Q*B i j := by
  have h := congrArg (fun X : Matrix ι ι S => X i j) (inverse_second_order Q B P hinv)
  simp [hne, hrev] at h
  refine ⟨-(P * B * B) i j, ?_⟩
  linear_combination -h

#print axioms inverse_second_order
#print axioms reverse_divisibility
end OA9Third.InverseCongruence

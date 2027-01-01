import Std
namespace UniformBudget

/-- Weighted exception bound from the global excess and deficit budgets. -/
theorem weighted_exception (a X E P D d : Nat)
    (hX : (a-3)*X≤2*E+P) (hP : P≤2*D) (hED : E+D≤a*d) :
    (a-3)*X≤2*a*d := by
  have H := Nat.mul_le_mul_left 2 hED
  rw [Nat.mul_add,← Nat.mul_assoc] at H
  omega

/-- For a≥6, weighted exceptions contribute at most four times the deficit. -/
theorem large_exception (a X d : Nat) (ha : 6≤a) (hX : (a-3)*X≤2*a*d) :
    X≤4*d := by
  have H := Nat.mul_le_mul_right X (show a≤2*(a-3) by omega)
  rw [Nat.mul_assoc] at H
  have H' := Nat.mul_le_mul_left 2 hX
  have H'' : a*X≤a*(4*d) := by
    calc
      a*X ≤ 2*((a-3)*X) := H
      _ ≤ 2*(2*a*d) := H'
      _ = a*(4*d) := by
        simp [Nat.mul_comm,Nat.mul_left_comm]
  exact Nat.le_of_mul_le_mul_left H'' (by omega)

/-- Uniform numerical lower-bound core, covering small and large a. -/
theorem uniform (a m d X F : Nat) (ha : 1≤a)
    (hm : m≤(a+1)*d) (hm' : m≤d+X+F)
    (hX : (a-3)*X≤2*a*d) (hF : 2*F≤d) : m≤6*d := by
  by_cases h : a≤5
  · exact Nat.le_trans hm (Nat.mul_le_mul_right d (by omega))
  · have HX := large_exception a X d (by omega) hX
    have HF : F≤d := by omega
    omega

/-- The local rank budget bounds the cost of discarding a slot. -/
theorem slot_discard (R l delta : Nat)
    (hR : 3*R≤2*l) (hl : l≤R+delta) : R≤2*delta := by
  omega

#print axioms UniformBudget.weighted_exception
#print axioms UniformBudget.large_exception
#print axioms UniformBudget.uniform
#print axioms UniformBudget.slot_discard
end UniformBudget

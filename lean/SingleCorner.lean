import Std

/-!
# A primitive singular pivot in a weighted ternary pencil: arithmetic certificates

These declarations verify the integer congruence steps in the six two-equal
triangles, weak-column cancellation, and recovery of precision from a unit
coefficient. This module does NOT formalize flattenings, arbitrary lifted
tensors, saturation, Grassmannian limits, or a CP/border-rank theorem.
-/

namespace SingleCorner

/-- If the ordinary cut is singular by P but q=P*h, its raw corner equation
    nevertheless holds at q, after the weak column has been divided by P. -/
theorem rawWeakColumn (P h a f da df : Int) :
    P*h ∣ (P*a)*(f+h*df) - (P*f)*(a+h*da) := by
  refine ⟨a*df - f*da, ?_⟩
  grind

/-- If a weak fiber coefficient carries the missing content, every
    neighboring residual q*s + h*coef*k is again precise to q. -/
theorem restoredNeighbor (P h coef k s : Int) (hc : P ∣ coef) :
    P*h ∣ P*h*s + h*coef*k := by
  obtain ⟨v,hv⟩ := hc
  refine ⟨s+v*k, ?_⟩
  grind

/-- Solve for λ modulo P from a unit pivot and z=coef*λ modulo P. -/
theorem unitPivotRecovery (P coef inv z lam : Int)
    (hu : P ∣ coef*inv-1) (hz : P ∣ z) (hc : P ∣ z-coef*lam) : P ∣ lam := by
  have hcz : P ∣ coef*lam := by
    rw [show coef*lam = z-(z-coef*lam) by omega]
    exact Int.dvd_sub hz hc
  rw [show lam = inv*(coef*lam) - (coef*inv-1)*lam by grind]
  exact Int.dvd_sub (Int.dvd_mul_of_dvd_right hcz) (Int.dvd_mul_of_dvd_left hu)

/-- Promote a weak edge h∣y−x to a full edge after multiplication by F. -/
theorem weakTimesF (q h F x y : Int) (hm : q ∣ F*h) (he : h ∣ y-x) :
    q ∣ F*(y-x) := by
  obtain ⟨u,hu⟩ := he
  rw [hu, ← Int.mul_assoc]
  exact Int.dvd_mul_of_dvd_left hm

/-- Rows 001 and 002, with the l=0 neighboring equation restored to q. -/
theorem restoredTriangle (q A F x u v : Int)
    (h1 : q ∣ A*x-u) (h2 : q ∣ v-F*x) (h3 : q ∣ u-v) :
    q ∣ (A-F)*x := by
  rw [show (A-F)*x = (A*x-u) + (u-v) + (v-F*x) by grind]
  exact Int.dvd_add (Int.dvd_add h1 h3) h2

/-- Rows 011 and 022, with only h∣y−x. No cancellation by a nonunit. -/
theorem weakTriangle (q h A F x y u : Int)
    (hm : q ∣ F*h) (h1 : q ∣ A*x-u) (h2 : q ∣ u-F*y) (h3 : h ∣ y-x) :
    q ∣ (A-F)*x := by
  rw [show (A-F)*x = (A*x-u) + (u-F*y) + F*(y-x) by grind]
  exact Int.dvd_add (Int.dvd_add h1 h2) (weakTimesF q h F x y hm h3)

/-- Rows 112 and 122 with the raw (0,0) edge and two full unit edges. -/
theorem cornerTriangle (q A F x y z : Int)
    (h1 : q ∣ A*y-F*x) (h2 : q ∣ z-y) (h3 : q ∣ x-z) :
    q ∣ (A-F)*x := by
  rw [show (A-F)*x = (A*y-F*x) + A*((x-z)+(z-y)) by grind]
  exact Int.dvd_add h1 (Int.dvd_mul_of_dvd_right (Int.dvd_add h3 h2))

/-- The last modulus digit matters for the explicit p=2 example. -/
theorem q8LastDigit : (4:Int) ∣ 2-6 ∧ ¬ (8:Int) ∣ 2-6 := by decide

/-- In a single weak cut a neighboring edge need not hold at full precision. -/
theorem q8NeighborPrecision : (4:Int) ∣ 4 ∧ ¬ (8:Int) ∣ 4 := by decide

#print axioms rawWeakColumn
#print axioms restoredNeighbor
#print axioms unitPivotRecovery
#print axioms weakTimesF
#print axioms restoredTriangle
#print axioms weakTriangle
#print axioms cornerTriangle
#print axioms q8LastDigit
#print axioms q8NeighborPrecision

end SingleCorner

import Std

/-! Arithmetic interface for integral polynomial obstructions. The secant ideal
and its integer generators are separate algebraic-geometric inputs. -/
namespace Cycle19.PolynomialLift

inductive Expr (n : Nat) where
  | const : Int → Expr n
  | var : Fin n → Expr n
  | plus : Expr n → Expr n → Expr n
  | times : Expr n → Expr n → Expr n

def eval {n : Nat} (x : Fin n → Int) : Expr n → Int
  | .const a => a
  | .var i => x i
  | .plus a b => eval x a + eval x b
  | .times a b => eval x a * eval x b

theorem eval_congruent {n : Nat} (p : Expr n) (x y : Fin n → Int) (m : Int)
    (h : ∀ i, x i % m = y i % m) : eval x p % m = eval y p % m := by
  induction p with
  | const a => rfl
  | var i => exact h i
  | plus a b ha hb => simp only [eval]; rw [Int.add_emod, ha, hb, ← Int.add_emod]
  | times a b ha hb => simp only [eval]; rw [Int.mul_emod, ha, hb, ← Int.mul_emod]

theorem lift_congruent {n : Nat} (x b : Fin n → Int) (m : Int) (i : Fin n) :
    (x i + m * b i) % m = x i % m := by
  simp [Int.add_emod]

theorem zero_of_small_mod (a m : Int) (_hm : 0 < m) (hl : -m < a) (hu : a < m)
    (hzero : a % m = 0) : a = 0 := by
  by_cases ha : 0 ≤ a
  · rw [Int.emod_eq_of_lt ha hu] at hzero
    exact hzero
  · have hpos : 0 ≤ a + m := by omega
    have hlt : a + m < m := by omega
    have hm0 : (a + m) % m = 0 := by simp [hzero]
    rw [Int.emod_eq_of_lt hpos hlt] at hm0
    omega

theorem transfer_zero {n : Nat} (p : Expr n) (x b : Fin n → Int) (m : Int)
    (hm : 0 < m) (hl : -m < eval x p) (hu : eval x p < m)
    (hz : eval (fun i => x i + m * b i) p = 0) : eval x p = 0 := by
  have h := eval_congruent p (fun i => x i + m * b i) x m (lift_congruent x b m)
  rw [hz, Int.zero_emod] at h
  exact zero_of_small_mod _ _ hm hl hu h.symm

end Cycle19.PolynomialLift
#print axioms Cycle19.PolynomialLift.eval_congruent
#print axioms Cycle19.PolynomialLift.lift_congruent
#print axioms Cycle19.PolynomialLift.zero_of_small_mod
#print axioms Cycle19.PolynomialLift.transfer_zero

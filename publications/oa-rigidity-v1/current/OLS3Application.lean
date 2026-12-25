import OAGeneralRigidity
/-! Concrete order-three array and the original 3/Q Frobenius tolerance.
Here b≥1, q=b+1, so d=2^b=Q/2. -/
noncomputable section
open scoped BigOperators
open OAGeneralCuts OAGeneralRigidity
namespace OLS3Application
abbrev W := Word 2 (Fin 3)
/-- Coordinates take values in Z/3, using Fin 3 addition and multiplication. -/
def OLS (w : W) : Prop := w 2 = w 0 + w 1 ∧ w 3 = w 0 + 2*w 1
instance (w : W) : Decidable (OLS w) := inferInstanceAs (Decidable (_ ∧ _))

/- A kernel-reduced finite proof of the six two-coordinate projections
(and their reversals). The main theorem is not a finite search over errors. -/
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem full : IsFullOA OLS := by
  unfold IsFullOA Function.Bijective Function.Injective Function.Surjective
  decide

/-- The original tolerance ||E||_F≤3/Q in division-free squared form. -/
def OriginalBudget (d Q : ℤ) (A : Tensor 2 (Fin 3)) : Prop :=
  ∃ (Z B : W → ℤ) (E : W → ℂ),
    (∀ w, (Z w : ℂ) = (d:ℂ) * A w) ∧
    (∀ w, A w = indicator OLS w + (Q:ℂ) * (B w:ℂ) + E w) ∧
    (Q:ℝ)^2 * (∑ w, Complex.normSq (E w)) ≤ 9

set_option maxRecDepth 20000 in
theorem one_bit_budget {d : ℤ} {A : Tensor 2 (Fin 3)} (h : OriginalBudget d (2*d) A) :
    Admissible OLS d (2*d) A := by
  obtain ⟨Z,B,E,hZ,hB,hE⟩ := h
  refine ⟨Z,B,E,hZ,hB,?_⟩
  have budget (x t : ℝ) (h : (2*x)^2*t ≤ 9) : x^2*t < 3 := by
    nlinarith only [h]
  exact budget (d : ℝ) (∑ w, Complex.normSq (E w)) (by
    simpa only [Int.cast_mul, Int.cast_ofNat] using hE)

/-- Every q=b+1≥2: the minimum exact complex CP rank is nine for the grid
d=Q/2 and the same three-over-Q error bound. -/
theorem minimum_nine (b : ℕ) (hb : 1 ≤ b) :
    (∃ A : Tensor 2 (Fin 3), OriginalBudget ((2:ℤ)^b) ((2:ℤ)^(b+1)) A ∧ CPAtMost A 9) ∧
    ∀ A, OriginalBudget ((2:ℤ)^b) ((2:ℤ)^(b+1)) A → ∀ r, CPAtMost A r → 9 ≤ r := by
  let d : ℤ := 2^b
  have hmul : (2:ℤ)^(b+1) = 2*d := by simp [d,pow_succ,mul_comm]
  constructor
  · refine ⟨indicator OLS, ?_, ?_⟩
    · refine ⟨fun w => if OLS w then d else 0, fun _ => 0, fun _ => 0, ?_, ?_, ?_⟩
      · intro w; by_cases h : OLS w <;> simp [indicator,h,d]
      · intro w; simp
      · simp
    · have hu := cp_upper_support OLS
      rw [card_code OLS full] at hu
      simpa using hu
  · intro A h r cp
    rw [hmul] at h
    have ha := one_bit_budget h
    rw [←hmul] at ha
    simpa using (minimum_exact_power (by decide : 2 ≤ 2) full (by decide : (2:ℤ) ≤ 2) hb (Nat.lt_succ_self b)).2 A ha r cp

end OLS3Application
#print axioms OLS3Application.full
#print axioms OLS3Application.minimum_nine

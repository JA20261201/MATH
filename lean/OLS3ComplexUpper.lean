import OLS3Upper
import Mathlib.Algebra.Ring.GrindInstances
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Basic.Complex.Basic
import Mathlib.Tactic.NormNum

namespace OLS3Upper

private theorem coeff_natCast (n : ℕ) (a i j l : I) :
    ((coeff (n : ℤ) a i j l : ℤ) : ℂ) = coeff (n : ℂ) a i j l := by
  cases a <;> cases i <;> cases j <;> cases l <;>
    simp [coeff, F, H, cyc, p, r, s, u, v, delta, negIndex]

/-- Any positive integer precision, in normalized (integer X = Q*A) coordinates.
The tensor's entries have an integer correction, the squared error budget is
exactly nine, and the actual complex tensor is a sum of six pure tensors. -/
theorem complexUpper (n : ℕ) (hn : 0 < n) :
    ∃ X D B : I → I → I → I → ℤ,
      (∀ a i j l, X a i j l = D a i j l + (n : ℤ)*target a i j l + (n : ℤ)*(n : ℤ)*B a i j l) ∧
      sum3 (fun a => sum3 (fun i => sum3 (fun j => sum3 (fun l => (D a i j l)^2)))) = 9 ∧
      hasSix (fun a i j l => (X a i j l : ℂ)) := by
  refine ⟨coeff (n : ℤ), residual, correction (n : ℤ), grid (n : ℤ), residualEnergy, ?_⟩
  have hh : 0 < 1 + (n : ℝ) := add_pos_of_pos_of_nonneg zero_lt_one (Nat.cast_nonneg n)
  let c : ℂ := ↑(Real.sqrt (1 + (n : ℝ)))
  have hc : c*c = 1 + (n : ℂ) := by
    dsimp [c]
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt hh.le]
    simp
  have hcn : c ≠ 0 := by
    change ((Real.sqrt (1 + (n : ℝ)) : ℝ) : ℂ) ≠ 0
    exact_mod_cast (Real.sqrt_pos_of_pos hh).ne'
  have hn' : (n : ℂ) ≠ 0 := by exact_mod_cast hn.ne'
  have h6 := sixFromSqrt (n : ℂ) c c⁻¹ (n : ℂ)⁻¹ (2 : ℂ)⁻¹ hc
    (mul_inv_cancel₀ hcn) (mul_inv_cancel₀ hn') (by norm_num)
  simpa only [coeff_natCast] using h6

theorem dyadicUpper (q : ℕ) :
    ∃ X D B : I → I → I → I → ℤ,
      (∀ a i j l, X a i j l = D a i j l + (((2^q : ℕ) : ℤ))*target a i j l +
        (((2^q : ℕ) : ℤ))*(((2^q : ℕ) : ℤ))*B a i j l) ∧
      sum3 (fun a => sum3 (fun i => sum3 (fun j => sum3 (fun l => (D a i j l)^2)))) = 9 ∧
      hasSix (fun a i j l => (X a i j l : ℂ)) :=
  complexUpper (2^q) (Nat.pow_pos (by decide))

#print axioms complexUpper
#print axioms dyadicUpper
end OLS3Upper

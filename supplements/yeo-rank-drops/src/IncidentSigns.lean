import IncidentEnergy

namespace YeoIncident

noncomputable def signInt (x : ℝ) : ℤ := if 0 < x then 1 else -1

theorem signInt_sq (x : ℝ) : signInt x * signInt x = 1 := by
  unfold signInt
  split <;> decide

theorem signInt_times_abs (x : ℝ) : (signInt x:ℝ)*|x|=x := by
  unfold signInt
  by_cases h : 0 < x
  · simp [h,abs_of_pos h]
  · have hx : x ≤ 0 := le_of_not_gt h
    simp [h,abs_of_nonpos hx]

theorem signInt_times_self (x : ℝ) : (signInt x:ℝ)*x=|x| := by
  unfold signInt
  by_cases h : 0 < x
  · simp [h,abs_of_pos h]
  · have hx : x ≤ 0 := le_of_not_gt h
    simp [h,abs_of_nonpos hx]

open Finset
open scoped BigOperators

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Every active row becomes a negative unit support row after the signed
similarity transformation. In particular this formalizes the exact sign
normalization needed for the regular digraph Laplacian. -/
theorem active_conjugated (A : Arr ι) (v : ι → ℝ) (d : ℝ)
    (hker : ∀ i, d*v i + ∑ j, (A i j:ℝ)*v j=0)
    (hcap : ∀ i, incident A i ≤ 2*d-1) (i : ι) (hi : v i ≠ 0) (j : ι) :
    signInt (v i)*A i j*signInt (v j) = if A i j=0 then 0 else -1 := by
  by_cases ha : A i j=0
  · simp [ha]
  · obtain ⟨_,_,hh,_⟩ := active_equalities A v d hker hcap i hi
    obtain ⟨_,he,hprod⟩ := hh j ha
    have hz : |v i| ≠ 0 := abs_ne_zero.mpr hi
    have h : (signInt (v i):ℝ)*(A i j:ℝ)*(signInt (v j):ℝ)*|v i| = -|v i| := by
      calc
        _ = (signInt (v i):ℝ)*((A i j:ℝ)*((signInt (v j):ℝ)*|v j|)) := by
          rw [he]
          ring
        _ = (signInt (v i):ℝ)*(-v i) := by rw [signInt_times_abs,hprod]
        _ = _ := by rw [mul_neg,signInt_times_self]
    have h' : (signInt (v i):ℝ)*(A i j:ℝ)*(signInt (v j):ℝ) = -1 := by
      have hp : ((signInt (v i):ℝ)*(A i j:ℝ)*(signInt (v j):ℝ)+1)*|v i|=0 := by
        nlinarith
      linarith [(mul_eq_zero.mp hp).resolve_right hz]
    rw [ite_eq_right ha]
    exact_mod_cast h'

end YeoIncident

#print axioms YeoIncident.active_conjugated

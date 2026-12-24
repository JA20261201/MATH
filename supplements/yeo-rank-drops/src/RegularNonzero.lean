import ATG.Smith

open Matrix

namespace YeoRegular

theorem smithCount_one_le_of_kernel
    {ι : Type*} [Fintype ι]
    (C : Matrix ι ι ℤ) (p : ℕ) {v : ι → ℝ}
    (hv : v ≠ 0)
    (hker : (C.map (fun z => (z : ℝ))) *ᵥ v = 0) :
    1 ≤ ATG.smithCount p C := by
  classical
  apply (ATG.smith_iff p C 1).mp
  refine ⟨0, ?_⟩
  simp only [smul_zero, add_zero]
  let R := C.map (fun z => (z : ℝ))
  have hne : LinearMap.ker R.mulVecLin ≠ ⊥ := by
    intro h
    have hm : v ∈ LinearMap.ker R.mulVecLin := LinearMap.mem_ker.mpr hker
    rw [h, Submodule.mem_bot] at hm
    exact hv hm
  have hr := R.mulVecLin.finrank_range_add_finrank_ker
  rw [Module.finrank_fintype_fun_eq_card] at hr
  exact (Nat.add_le_add_left (Submodule.one_le_finrank_iff.mpr hne) _).trans hr.le

end YeoRegular

#print axioms YeoRegular.smithCount_one_le_of_kernel


import Cycle17Gluing

/-! For integral shift C=dI+A, identify the preimage used in the gluing isomorphism with the actual saturation (in the full integral lattice). -/
namespace Cycle17.GluingSaturation
variable {n : ℕ}
abbrev V (n : ℕ) := Fin n → ℤ
abbrev End (n : ℕ) := V n →ₗ[ℤ] V n

def shift (A : End n) (d : ℤ) : End n := d • LinearMap.id + A

theorem shift_apply (A : End n) (d : ℤ) (x : V n) : shift A d x = d • x + A x := rfl

theorem comm_apply (A : End n) (d : ℤ) (p : ℕ) (x : V n) :
    shift A d ((A^p) x) = (A^p) (shift A d x) := by
  induction p with
  | zero => rfl
  | succ p ih =>
    rw [pow_succ', mul_apply_eq_comp, mul_apply_eq_comp, ←ih]
    simp only [shift_apply, map_add, map_smul]

theorem pow_on_kernel (A : End n) (d : ℤ) (p : ℕ) (x : V n)
    (hx : shift A d x = 0) : (A^p) x = (-d)^p • x := by
  have h : A x = -(d • x) := (eq_neg_of_add_eq_zero_right
    (show d • x + A x = 0 from hx))
  induction p with
  | zero => simp
  | succ p ih =>
    rw [pow_succ', mul_apply_eq_comp, ih, map_smul, h, pow_succ]
    simp [mul_smul]

theorem fixed_multiple (A : End n) (d : ℤ) (p : ℕ) (x : V n)
    (hx : (A^p) (shift A d x) = 0) :
    (-d)^p • x ∈ LinearMap.ker (A^p) ⊔ LinearMap.ker (shift A d) := by
  let y := (A^p) x
  have hy : shift A d y = 0 := (comm_apply A d p x).trans hx
  apply Submodule.mem_sup.mpr
  refine ⟨(-d)^p • x-y, ?_, y, hy, sub_add_cancel _ _⟩
  change (A^p) ((-d)^p • x-y) = 0
  rw [map_sub,map_smul,pow_on_kernel A d p y hy]; exact sub_self _

/-- Integral membership in the rational saturation, using a nonzero multiplier
instead of rational basis choices. The preceding lemma gives a uniform killing
integer on the resulting finite glue. -/
theorem pre_eq_saturation (A : End n) (d : ℤ) (hd : d ≠ 0) (p : ℕ) (x : V n) :
    (A^p) (shift A d x) = 0 ↔
    ∃ a : ℤ, a ≠ 0 ∧ a • x ∈ LinearMap.ker (A^p) ⊔ LinearMap.ker (shift A d) := by
  constructor
  · intro hx
    exact ⟨(-d)^p,pow_ne_zero _ (neg_ne_zero.mpr hd),fixed_multiple A d p x hx⟩
  · rintro ⟨a,ha,hx⟩
    obtain ⟨u,hu,v,hv,he⟩ := Submodule.mem_sup.mp hx
    change (A^p) u = 0 at hu
    change shift A d v = 0 at hv
    have hh := congrArg (fun w : V n => (A^p) (shift A d w)) he
    simp only [map_add, map_smul, ←comm_apply A d p u, hu, hv, map_zero, add_zero] at hh
    funext i
    exact (mul_eq_zero.mp (by simpa using (congrFun hh i).symm :
      a * (A^p) (shift A d x) i = 0)).resolve_left ha

#print axioms comm_apply
#print axioms pow_on_kernel
#print axioms fixed_multiple
#print axioms pre_eq_saturation
end Cycle17.GluingSaturation

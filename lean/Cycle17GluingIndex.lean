import Cycle17GluingSaturation
import Mathlib.LinearAlgebra.Eigenspace.Zero
import Mathlib.LinearAlgebra.FreeModule.Finite.CardQuotient
import Mathlib.GroupTheory.Index

/-! Index identity for the correction factor and restricted nilpotent determinant. -/
namespace Cycle17.GluingIndex
open Cycle17.Gluing Cycle17.GluingSaturation
open scoped BigOperators

theorem glue_mul_index {V : Type*} [AddCommGroup V] [Module ℤ V]
    (C : V →ₗ[ℤ] V) (K : Submodule ℤ V) (h : K.map C ≤ K) :
    Nat.card (Pre C K ⧸ GlueDen C K) *
      (Hit C K).toAddSubgroup.relIndex K.toAddSubgroup =
      (K.map C).toAddSubgroup.relIndex K.toAddSubgroup := by
  rw [Nat.card_congr (glueEquiv C K).toEquiv]
  apply AddSubgroup.relIndex_mul_relIndex (K.map C).toAddSubgroup (Hit C K).toAddSubgroup K.toAddSubgroup
  · exact (show K.map C ≤ Hit C K from le_inf h LinearMap.map_le_range)
  · exact (show Hit C K ≤ K from inf_le_left)

theorem shift_nil_det {W : Type*} [AddCommGroup W] [Module ℤ W]
    [Module.Free ℤ W] [Module.Finite ℤ W] (B : Module.End ℤ W)
    (h : IsNilpotent B) (d : ℤ) :
    (algebraMap ℤ (Module.End ℤ W) d + B).det = d ^ Module.finrank ℤ W := by
  have hn : IsNilpotent (-B) := isNilpotent_neg_iff.mpr h
  have he := LinearMap.eval_charpoly (-B) d
  rw [hn.charpoly_eq_X_pow_finrank, sub_neg_eq_add] at he
  simpa using he.symm

variable {n : ℕ}

theorem shift_inj_on_ker (A : End n) (d : ℤ) (hd : d ≠ 0) (p : ℕ) (x : V n)
    (hx : (A^p) x = 0) (hy : shift A d x = 0) : x = 0 := by
  have he := (pow_on_kernel A d p x hy).symm.trans hx
  funext i
  exact (mul_eq_zero.mp (show (-d)^p * x i = 0 from congrFun he i)).resolve_left
    (pow_ne_zero _ (neg_ne_zero.mpr hd))

/-- Actual index of the shift image on the full nilpotent kernel. -/
theorem shift_ker_index (A : End n) (d : ℤ) (hd : d ≠ 0) (p : ℕ) :
    ((LinearMap.ker (A^p)).map (shift A d)).toAddSubgroup.relIndex
      (LinearMap.ker (A^p)).toAddSubgroup =
      d.natAbs ^ Module.finrank ℤ (LinearMap.ker (A^p)) := by
  let K := LinearMap.ker (A^p)
  have hA (x : V n) (hx : x ∈ K) : A x ∈ K := by
    change (A^p) x = 0 at hx
    change (A^p) (A x) = 0
    rw [←mul_apply_eq_comp, ←pow_succ, pow_succ', mul_apply_eq_comp, hx, map_zero]
  let B : Module.End ℤ K := A.restrict hA
  have hB : IsNilpotent B := by
    refine ⟨p, ?_⟩
    ext x i
    dsimp only [B]
    rw [Module.End.pow_restrict p hA]
    exact congrFun (x.property : (A^p) x.val = 0) i
  let f : Module.End ℤ K := algebraMap ℤ (Module.End ℤ K) d + B
  have hf (x : K) : (f x : V n) = shift A d x := rfl
  have hi : Function.Injective f := by
    apply (injective_iff_map_eq_zero f).mpr
    intro x hx
    apply Subtype.ext
    exact shift_inj_on_ker A d hd p x.val x.property ((hf x).symm.trans (congrArg Subtype.val hx))
  have he := Submodule.natAbs_det_equiv (LinearMap.range f) (LinearEquiv.ofInjective f hi)
  change f.det.natAbs = Nat.card (K ⧸ LinearMap.range f) at he
  have eq : (K.map (shift A d)).comap K.subtype = LinearMap.range f := by
    ext x
    constructor
    · rintro ⟨y,hy,heq⟩
      exact ⟨⟨y,hy⟩,Subtype.ext heq⟩
    · rintro ⟨y,rfl⟩
      exact ⟨y.val,y.property,rfl⟩
  change Nat.card (K ⧸ (K.map (shift A d)).comap K.subtype) = _
  rw [eq, ←he, shift_nil_det B hB d, Int.natAbs_pow]

/-- The exact cross-multiplied transfer-kernel index, with no supplied
diagonalization, determinant or rational splitting. -/
theorem exact_glue_index (A : End n) (d : ℤ) (hd : d ≠ 0) (p : ℕ) :
    let C := shift A d
    let K := LinearMap.ker (A^p)
    Nat.card (Pre C K ⧸ GlueDen C K) *
      (Hit C K).toAddSubgroup.relIndex K.toAddSubgroup =
      d.natAbs ^ Module.finrank ℤ K := by
  dsimp only
  rw [glue_mul_index, shift_ker_index A d hd p]
  rintro y ⟨x,hx,rfl⟩
  change (A^p) x = 0 at hx
  change (A^p) (shift A d x) = 0
  rw [←comm_apply, hx, map_zero]

#print axioms exact_glue_index
#print axioms glue_mul_index
#print axioms shift_nil_det
#print axioms shift_inj_on_ker
#print axioms shift_ker_index
end Cycle17.GluingIndex

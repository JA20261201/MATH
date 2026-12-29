import Mathlib.LinearAlgebra.Isomorphisms

/-! Associated graded map for integral kernel gluing. This module verifies
the linear injection on the actual preimage lattices and the scalar form of
the target. It does not formalize Smith partial sums or sharp examples. -/
namespace Cycle18.GluingGrade

variable {R V : Type*} [CommRing R] [AddCommGroup V] [Module R V]
variable (C : V →ₗ[R] V) (H K : Submodule R V)

abbrev Source := K.comap C
abbrev SourceDen := (H.comap C ⊔ K).comap (Source C K).subtype
abbrev TargetDen := (H ⊔ K.map C).comap K.subtype

def restrictC : Source C K →ₗ[R] K :=
  (C.comp (Source C K).subtype).codRestrict K (fun x => x.property)

def gradeMap := (TargetDen C H K).mkQ.comp (restrictC C K)

theorem gradeMap_ker : LinearMap.ker (gradeMap C H K) = SourceDen C H K := by
  ext x
  change (TargetDen C H K).mkQ (restrictC C K x) = 0 ↔ _
  rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
  change C x.val ∈ H ⊔ K.map C ↔ x.val ∈ H.comap C ⊔ K
  constructor
  · intro hx
    obtain ⟨u, hu, v, ⟨w, hw, hwv⟩, he⟩ := Submodule.mem_sup.mp hx
    apply Submodule.mem_sup.mpr
    refine ⟨x.val-w, ?_, w, hw, sub_add_cancel _ _⟩
    change C (x.val-w) ∈ H
    rw [map_sub, hwv, ←he, add_sub_cancel_right]
    exact hu
  · intro hx
    obtain ⟨u, hu, w, hw, he⟩ := Submodule.mem_sup.mp hx
    exact Submodule.mem_sup.mpr
      ⟨C u, hu, C w, ⟨w, hw, rfl⟩, by rw [←map_add, he]⟩

/-- Explicit equivalence onto the image; the image's subtype map is injective. -/
noncomputable def gradeEquivRange :
    (Source C K ⧸ SourceDen C H K) ≃ₗ[R] LinearMap.range (gradeMap C H K) :=
  (Submodule.quotEquivOfEq _ _ (gradeMap_ker C H K).symm).trans
    (gradeMap C H K).quotKerEquivRange

def scalar (d : R) : V →ₗ[R] V := d • LinearMap.id
def shift (A : V →ₗ[R] V) (d : R) := scalar (V := V) d + A

theorem shiftDen_eq_scalar (A : V →ₗ[R] V) (d : R)
    (h : ∀ u ∈ K, A u ∈ H) :
    H ⊔ K.map (shift A d) = H ⊔ K.map (scalar (V := V) d) := by
  apply le_antisymm
  · apply sup_le le_sup_left
    rintro _ ⟨u,hu,rfl⟩
    exact add_mem (Submodule.mem_sup_right (show (scalar (V := V) d) u ∈ K.map (scalar d)
      from ⟨u,hu,rfl⟩)) (Submodule.mem_sup_left (h u hu))
  · apply sup_le le_sup_left
    rintro _ ⟨u,hu,rfl⟩
    have hx : shift A d u ∈ H ⊔ K.map (shift A d) :=
      Submodule.mem_sup_right (show shift A d u ∈ K.map (shift A d) from ⟨u,hu,rfl⟩)
    have hy : A u ∈ H ⊔ K.map (shift A d) := Submodule.mem_sup_left (h u hu)
    have hz := sub_mem hx hy
    change (scalar d u + A u) - A u ∈ _ at hz
    simpa only [add_sub_cancel_right] using hz

theorem successorDen (A : V →ₗ[R] V) (d : R) (i : ℕ) :
    LinearMap.ker (A^i) ⊔ (LinearMap.ker (A^(i+1))).map (shift A d) =
    LinearMap.ker (A^i) ⊔ (LinearMap.ker (A^(i+1))).map (scalar d) := by
  apply shiftDen_eq_scalar
  intro u hu
  change (A^i) (A u) = 0
  change (A^(i+1)) u = 0 at hu
  simpa only [pow_succ, mul_apply_eq_comp] using hu

#print axioms gradeMap_ker
#print axioms gradeEquivRange
#print axioms shiftDen_eq_scalar
#print axioms successorDen
end Cycle18.GluingGrade


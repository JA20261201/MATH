import Mathlib.LinearAlgebra.Isomorphisms

/-! First-isomorphism form of the integral gluing correction.  The
preimage lattice is defined without a choice of bases or Smith data. -/
namespace Cycle17.Gluing
variable {R V : Type*} [Ring R] [AddCommGroup V] [Module R V]
variable (C : V →ₗ[R] V) (K : Submodule R V)

/-- The preimage and actual image-intersection lattices. -/
abbrev Pre := K.comap C
abbrev Hit := K ⊓ LinearMap.range C

def hitMap : Pre C K →ₗ[R] Hit C K :=
  (C.comp (Pre C K).subtype).codRestrict (Hit C K) (fun x => ⟨x.property, ⟨x.val,rfl⟩⟩)

theorem hitMap_surjective : Function.Surjective (hitMap C K) := by
  intro y
  obtain ⟨x,hx⟩ := y.property.2
  refine ⟨⟨x, ?_⟩, ?_⟩
  · change C x ∈ K
    rw [hx]; exact y.property.1
  · apply Subtype.ext; exact hx

abbrev GlueDen := (K ⊔ LinearMap.ker C).comap (Pre C K).subtype
abbrev HitDen := (K.map C).comap (Hit C K).subtype

def glueMap := (HitDen C K).mkQ.comp (hitMap C K)

theorem glueMap_ker : LinearMap.ker (glueMap C K) = GlueDen C K := by
  ext x
  change (HitDen C K).mkQ (hitMap C K x) = 0 ↔ x.val ∈ K ⊔ LinearMap.ker C
  rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
  change C x.val ∈ K.map C ↔ _
  constructor
  · rintro ⟨u,hu,he⟩
    exact Submodule.mem_sup.mpr ⟨u,hu,x.val-u,
      by change C (x.val-u) = 0; rw [map_sub, he,sub_self], by simp⟩
  · intro h
    obtain ⟨u,hu,v,hv,he⟩ := Submodule.mem_sup.mp h
    change C v = 0 at hv
    exact ⟨u, hu, by rw [←he,map_add,hv,add_zero]⟩

/-- This is an actual linear equivalence, not only equality of cardinalities.
For the integral application the two sides are S/(K+L) and (K∩CΛ)/CK.
Comaps in the denominators automatically encode intersection with the
numerators, so the equivalence is valid even for a non-invariant K. -/
noncomputable def glueEquiv :
    (Pre C K ⧸ GlueDen C K) ≃ₗ[R] (Hit C K ⧸ HitDen C K) :=
  (Submodule.quotEquivOfEq _ _ (glueMap_ker C K).symm).trans
    ((glueMap C K).quotKerEquivOfSurjective
      ((HitDen C K).mkQ_surjective.comp (hitMap_surjective C K)))

#print axioms hitMap_surjective
#print axioms glueMap_ker
#print axioms glueEquiv
end Cycle17.Gluing

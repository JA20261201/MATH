import YeoIncidentBridge
import YeoBoundaryInduction
import ComponentAccounting
import BoundaryMatrix

/-! Connect the verified induction, actual Smith/deletion/incident bridges,
and actual component accounting. The remaining regular connected singular
block hypothesis is named explicitly as RegularBase. -/
namespace YeoMatrixBridge
open ATG Matrix
open scoped BigOperators
noncomputable section

def RegularBase (b q t : ℕ) : Prop :=
  ∀ {ι : Type} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    (A : Matrix ι ι ℤ), Support.Connected A →
    (∀ i, YeoComponent.incident A i ≤ 2*(2^b)-1) →
    (YeoComponent.shift b A).det=0 →
    YeoInduction.BlockValid (2^b) t (YeoComponent.data b q A)

theorem connected_valid (b q t : ℕ) (hb : 0<b) (ht : b*t<b+q)
    (reg : RegularBase b q t) {ι : Type} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    (A : Matrix ι ι ℤ) (conn : Support.Connected A)
    (cap : ∀ i, YeoComponent.incident A i ≤ 2*(2^b)-1) :
    YeoInduction.BlockValid (2^b) t (YeoComponent.data b q A) := by
  by_cases hs : (YeoComponent.shift b A).det=0
  · exact reg A conn cap hs
  have h : ((2:ℤ)^b • (1:Matrix ι ι ℤ)+A).det≠0 := hs
  obtain ⟨hl,_⟩ := Support.component_cost b q t hb ht A conn h
  refine ⟨fun _ => ?_, fun hh => ?_⟩
  · simpa [YeoComponent.data,YeoComponent.shift,mul_comm] using hl
  · exfalso
    simp [YeoComponent.data,hs] at hh

theorem geometry_of_base (b q t : ℕ) (hb : 0<b) (ht : b*t<b+q)
    (reg : RegularBase b q t) : Geometry b q t where
  large := singular_large b q t
  split := by
    intro x hs hc
    rcases x with ⟨n,A⟩
    have cap (i : Fin n) : YeoComponent.incident A i ≤ 2*(2^b)-1 := by
      rw [YeoComponent.incident_erase]
      change incidentNat A i ≤ _
      apply hc
      change incidentNat A i ∈ List.ofFn (incidentNat A)
      apply (List.mem_ofFn' _ _).2
      exact ⟨i,rfl⟩
    obtain ⟨L,hv,hh,he,hss⟩ := YeoComponent.splitBlocks b q t (2*(2^b)-1)
      (connected_valid b q t hb ht reg) A cap
    exact ⟨L,hv,hh.le,he,hss hs⟩

theorem boundary_premises (b q t : ℕ) (hb : 0<b) (ht : b*t<b+q) :
    YeoInduction.BoundaryPremises (matrixModel b q t) (2^b) t where
  stable_of_equality := concrete_stable b q t hb ht
  boundary := by
    intro x I y h hs hd hcap
    cases h with
    | principal A i =>
      obtain ⟨k,hp⟩ := hs
      have hdI : (4:ℤ)≤(2:ℤ)^b := by exact_mod_cast hd
      have hbudget : (PrincipalDeletion.incident A i : ℤ)≤2*(2:ℤ)^b := by
        rw [← incident_eq]
        exact_mod_cast hcap
      exact RezeYeo.boundaryDetNonzero A i ((2:ℤ)^b) hdI hp hbudget

theorem matrix_lower_of_regular_base (b q t k : ℕ) (hb : 0<b) (ht : b*t<b+q)
    {n : ℕ} (A K : Mat n) (reg : RegularBase b q t)
    (hr : (((2:ℤ)^b • (1:Mat n) + A + ((2:ℤ)^b*(2:ℤ)^q) • K).map
        (fun z=>(z:ℝ))).rank + k ≤ n) :
    k*min t (2*(2^b)) ≤ Support.cost A :=
  matrix_lower_of_geometry b q t k hb ht A K (geometry_of_base b q t hb ht reg) hr

theorem matrix_equality_of_regular_base (b q t k : ℕ) (hb : 0<b) (ht : b*t<b+q)
    (htlo : t≤2*(2^b)) (hsq : t<(2^b:ℕ)^2)
    {n : ℕ} (A K : Mat n) (reg : RegularBase b q t)
    (hr : (((2:ℤ)^b • (1:Mat n) + A + ((2:ℤ)^b*(2:ℤ)^q) • K).map
        (fun z=>(z:ℝ))).rank + k ≤ n)
    (he : Support.cost A=k*t) :
    (((2:ℤ)^b • (1:Mat n) + A).det ≠ 0) ∧ SignedPaths A k t := by
  have h : k ≤ height b q ⟨n,A⟩ := by
    apply (smith_iff (b+q) (corrected b ⟨n,A⟩) k).1
    exact ⟨K,by simpa [corrected,pow_add] using hr⟩
  have hd : 2 ≤ (2:ℕ)^b := by simpa using pow_le_pow_right₀ (by decide : 1 ≤ (2:ℕ)) hb
  have hdp : (2:ℕ)^b=2 ∨ 4≤(2:ℕ)^b := by
    by_cases e : b=1
    · simp [e]
    · exact Or.inr (by simpa using pow_le_pow_right₀ (by decide : 1 ≤ (2:ℕ)) (show 2≤b by omega))
  have hn := YeoInduction.equality_nonsingular_boundary hd hdp htlo hsq
      (makePremises b q t hb ht (geometry_of_base b q t hb ht reg))
      (boundary_premises b q t hb ht) k ⟨n,A⟩ h he
  have hdet : ((2:ℤ)^b • (1:Mat n) + A).det ≠ 0 := hn
  obtain ⟨_,H⟩ := path_rigidity b q k t hb ht A K hdet hr
  rw [← Support.cast_cost] at H
  exact ⟨hdet,H (by exact_mod_cast he)⟩

#print axioms geometry_of_base
#print axioms boundary_premises
#print axioms matrix_lower_of_regular_base
#print axioms matrix_equality_of_regular_base
end
end YeoMatrixBridge

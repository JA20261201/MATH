import ATG.Support.Basic
import IncidentEnergy
import Mathlib.Logic.Relation

namespace YeoComponent
open ATG Matrix
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

omit [Fintype ι] [DecidableEq ι] in
/-- The publisher's binary-colouring definition of connected support implies
ordinary undirected reachability, without additional graph assumptions. -/
theorem weak_reach (A : Matrix ι ι ℤ) (conn : Support.Connected A) (u v : ι) :
    Relation.ReflTransGen (fun x y => A x y ≠ 0 ∨ A y x ≠ 0) u v := by
  classical
  let E := fun x y : ι => A x y ≠ 0 ∨ A y x ≠ 0
  let f : ι → ZMod 2 := fun i => if Relation.ReflTransGen E u i then 1 else 0
  have same (i j : ι) (h : A i j ≠ 0) : f i=f j := by
    have iffR : Relation.ReflTransGen E u i ↔ Relation.ReflTransGen E u j :=
      ⟨fun r => r.tail (Or.inl h),fun r => r.tail (Or.inr h)⟩
    simp only [f,iffR]
  have hu : Relation.ReflTransGen E u u := Relation.ReflTransGen.refl
  by_contra hn
  have h := conn f same u v
  simp [f,hu,E,hn] at h

/-- Under the capped incident energy, any nonzero kernel coordinate
propagates across the entire connected support. -/
theorem all_active (A : Matrix ι ι ℤ) (conn : Support.Connected A)
    (v : ι → ℝ) (d : ℝ)
    (hker : ∀ i, d*v i + ∑ j, (A i j:ℝ)*v j=0)
    (hcap : ∀ i, YeoIncident.incident A i ≤ 2*d-1)
    (h : ∃ i, v i≠0) : ∀ i, v i≠0 := by
  classical
  obtain ⟨u,hu⟩ := h
  intro i
  have reach := weak_reach A conn u i
  induction reach with
  | refl => exact hu
  | @tail j k _ he ih =>
    have hh := YeoIncident.active_equalities A v d hker hcap j ih
    rcases he with he|he
    · have heq := (hh.2.2.1 k he).2.1
      simpa using (show |v k|≠0 from heq ▸ (abs_ne_zero.mpr ih))
    · have heq := (hh.2.2.2 k he).2.1
      simpa using (show |v k|≠0 from heq ▸ (abs_ne_zero.mpr ih))

#print axioms weak_reach
#print axioms all_active
end YeoComponent

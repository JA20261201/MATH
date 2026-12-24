import YeoInduction
import ATG.PathRigidity
import ATG.Smith
import Mathlib.Data.List.OfFn
import PrincipalDeletion

/-! Exact bridge to the publisher's matrix model, using its already stated
Smith-space and nonsingular path propositions.  Only the geometry of
small-incident singular components remains external to this file. -/
noncomputable section
namespace YeoMatrixBridge
open ATG Matrix Finset
open scoped BigOperators
abbrev Mat (n : ℕ) := Matrix (Fin n) (Fin n) ℤ
abbrev State := Σ n : ℕ, Mat n

def incidentNat {n : ℕ} (A : Mat n) (i : Fin n) : ℕ :=
  (A i i).natAbs^2 +
  ∑ j ∈ Finset.univ.erase i, ((A i j).natAbs^2+(A j i).natAbs^2)

/-- The symmetric erase-based incident formula is equal to the
publisher-compatible principal deletion worker's row-plus-column formula. -/
theorem incident_eq {n : ℕ} (A : Mat (n+1)) (i : Fin (n+1)) :
    incidentNat A i = PrincipalDeletion.incident A i := by
  classical
  let f (u v : Fin (n+1)) := (A u v).natAbs^2
  have h3 : (∑ u, f u i) = f i i + ∑ u : Fin n, f (i.succAbove u) i :=
    Fin.sum_univ_succAbove _ i
  have h4 : (∑ j ∈ univ.erase i, (f i j + f j i)) + (f i i+f i i) =
      ∑ j, (f i j+f j i) := Finset.sum_erase_add _ _ (Finset.mem_univ i)
  have h4' : (∑ j ∈ univ.erase i, (f i j + f j i)) + (f i i+f i i) =
      (∑ j, f i j) + ∑ j, f j i := h4.trans Finset.sum_add_distrib
  change f i i + (∑ j ∈ univ.erase i, (f i j+f j i)) =
    (∑ j, f i j) + ∑ u : Fin n, f (i.succAbove u) i
  omega

def corrected (b : ℕ) (x : State) : Mat x.1 := (2:ℤ)^b • 1 + x.2
def height (b q : ℕ) (x : State) : ℕ := smithCount (b+q) (corrected b x)

inductive Deletion : State → ℕ → State → Prop where
  | principal {n : ℕ} (A : Mat (n+1)) (i : Fin (n+1)) :
    Deletion ⟨n+1,A⟩ (incidentNat A i) ⟨n,A.submatrix i.succAbove i.succAbove⟩

/-- Actual deletion height inequality. Lift a matrix at its maximum
attainable deficit (smith_iff) and apply the separately compiled
principal deletion worker's rank-loss inequality. -/
theorem deletion_height (b q : ℕ) {x y : State} {I : ℕ} (h : Deletion x I y) :
    height b q x ≤ height b q y + 1 := by
  classical
  cases h with
  | @principal n A i =>
    let C := corrected b ⟨n+1,A⟩
    let h := smithCount (b+q) C
    obtain ⟨K,hK⟩ := (smith_iff (b+q) C h).2 (Nat.le_refl _)
    have hr : (((2:ℤ)^b • (1:Mat (n+1)) + A + ((2:ℤ)^b*(2:ℤ)^q) • K).map
      (fun z => (z:ℝ))).rank + h ≤ n+1 := by simpa [C,corrected,pow_add] using hK
    have hd := (PrincipalDeletion.delete_lift ((2:ℤ)^b) ((2:ℤ)^q) A K i hr).1
    have hcap : h-1 ≤ smithCount (b+q) (corrected b ⟨n,A.submatrix i.succAbove i.succAbove⟩) := by
      apply (smith_iff _ _ _).1
      exact ⟨PrincipalDeletion.principal K i,by simpa [corrected,PrincipalDeletion.principal,pow_add] using hd⟩
    change h ≤ smithCount (b+q) (corrected b ⟨n,A.submatrix i.succAbove i.succAbove⟩) + 1
    omega

def matrixModel (b q t : ℕ) : YeoInduction.Model State where
  height := height b q
  energy := fun x => Support.cost x.2
  singular := fun x => (corrected b x).det = 0
  incident := fun x => List.ofFn (incidentNat x.2)
  deletion := Deletion
  stable := fun x => ∃ k, SignedPaths x.2 k t

private theorem nonsingular_bounds (b q t : ℕ) (hb : 0<b) (ht : b*t<b+q)
    (x : State) (hn : ¬ (matrixModel b q t).singular x)
    (k : ℕ) (hk : k ≤ height b q x) :
    k*t ≤ Support.cost x.2 ∧ (Support.cost x.2 = k*t → SignedPaths x.2 k t) := by
  rcases x with ⟨n,A⟩
  have h : ((2:ℤ)^b • (1 : Mat n) + A).det ≠ 0 := hn
  obtain ⟨K,hK⟩ := (smith_iff (b+q) (corrected b ⟨n,A⟩) k).2 hk
  rw [pow_add,Fintype.card_fin] at hK
  obtain ⟨hl,he⟩ := path_rigidity b q k t hb ht A K h hK
  rw [← Support.cast_cost] at hl he
  refine ⟨by exact_mod_cast hl, fun e => he (by exact_mod_cast e)⟩

theorem concrete_nonsingular (b q t : ℕ) (hb : 0<b) (ht : b*t<b+q)
    (x : State) (hn : ¬ (matrixModel b q t).singular x) :
    t * (matrixModel b q t).height x ≤ (matrixModel b q t).energy x := by
  change t*height b q x ≤ Support.cost x.2
  rw [mul_comm]
  exact (nonsingular_bounds b q t hb ht x hn _ le_rfl).1

theorem concrete_stable (b q t : ℕ) (hb : 0<b) (ht : b*t<b+q)
    (x : State) (k : ℕ) (hn : ¬ (matrixModel b q t).singular x)
    (hk : k ≤ (matrixModel b q t).height x) (he : (matrixModel b q t).energy x=k*t) :
    (matrixModel b q t).stable x :=
  ⟨k,(nonsingular_bounds b q t hb ht x hn k hk).2 he⟩

/-- Concrete subsystems still requiring proof: the incident inequality
for singular matrices, and the regular-block accounting under its cap.
This lists exactly the matrix hypotheses not established in this module. -/
structure Geometry (b q t : ℕ) : Prop where
  large : ∀ x, (matrixModel b q t).singular x →
    ∃ I ∈ (matrixModel b q t).incident x, 2*(2^b)-1 ≤ I
  split : ∀ x, (matrixModel b q t).singular x →
    (∀ I ∈ (matrixModel b q t).incident x, I ≤ 2*(2^b)-1) →
    ∃ L : List YeoInduction.Block,
      (∀ B ∈ L, YeoInduction.BlockValid (2^b) t B) ∧
      height b q x ≤ YeoInduction.blockHeight L ∧
      Support.cost x.2 = YeoInduction.blockEnergy L ∧
      (∃ B ∈ L, B.singular=true)

theorem makePremises (b q t : ℕ) (hb : 0<b) (ht : b*t<b+q)
    (G : Geometry b q t) : YeoInduction.Premises (matrixModel b q t) (2^b) t where
  nonsingular_lower := concrete_nonsingular b q t hb ht
  singular_incident := G.large
  delete_exists := by
    intro x I hi
    rcases x with ⟨n,A⟩
    change I ∈ List.ofFn (incidentNat A) at hi
    obtain ⟨i,he⟩ := (List.mem_ofFn' _ _).mp hi
    cases n with
    | zero => exact Fin.elim0 i
    | succ n =>
        refine ⟨⟨n,A.submatrix i.succAbove i.succAbove⟩, ?_⟩
        rw [←he]
        exact Deletion.principal A i
  delete_energy := by
    intro x I y h
    cases h with
    | principal A i =>
        change Support.cost A = Support.cost (A.submatrix i.succAbove i.succAbove) + incidentNat A i
        rw [incident_eq]
        exact PrincipalDeletion.cost_split A i
  delete_height := fun _ _ _ h => deletion_height b q h
  split := G.split

/-- Concrete rank-lift boundary cost theorem, conditional only on the
regular-block and singular-incident geometry declared above. -/
theorem matrix_lower_of_geometry (b q t k : ℕ) (hb : 0<b) (ht : b*t<b+q)
    {n : ℕ} (A K : Mat n) (G : Geometry b q t)
    (hr : (((2:ℤ)^b • (1:Mat n) + A + ((2:ℤ)^b*(2:ℤ)^q) • K).map
        (fun z=>(z:ℝ))).rank + k ≤ n) :
    k*min t (2*(2^b)) ≤ Support.cost A := by
  have h : k ≤ height b q ⟨n,A⟩ := by
    apply (smith_iff (b+q) (corrected b ⟨n,A⟩) k).1
    exact ⟨K,by simpa [corrected,pow_add] using hr⟩
  have hd : 2 ≤ (2:ℕ)^b := by simpa using pow_le_pow_right₀ (by decide : 1 ≤ (2:ℕ)) hb
  exact YeoInduction.incident_induction hd (makePremises b q t hb ht G) k ⟨n,A⟩ h

#print axioms deletion_height
#print axioms incident_eq
#print axioms concrete_nonsingular
#print axioms matrix_lower_of_geometry
end YeoMatrixBridge

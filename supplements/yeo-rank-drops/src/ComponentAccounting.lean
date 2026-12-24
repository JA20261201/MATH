import ATG.Components.Split
import YeoInductionCore

/-! Component accounting without assuming nonsingularity. -/
namespace YeoComponent
open ATG Matrix Finset
open scoped BigOperators
universe u
variable {ι κ : Type u} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]

def incident (A : Matrix ι ι ℤ) (i : ι) : ℕ :=
  (∑ j, (A i j).natAbs^2) + (∑ j, (A j i).natAbs^2) - (A i i).natAbs^2

theorem incident_erase (A : Matrix ι ι ℤ) (i : ι) :
    incident A i = (A i i).natAbs^2+
       ∑ j ∈ univ.erase i, ((A i j).natAbs^2+(A j i).natAbs^2) := by
  have h := Finset.sum_erase_add univ (fun j => (A i j).natAbs^2+(A j i).natAbs^2) (Finset.mem_univ i)
  unfold incident
  rw [← Finset.sum_add_distrib,←h]
  omega

omit [DecidableEq ι] [DecidableEq κ] in
private theorem incident_equiv (A : Matrix ι ι ℤ) (e : κ ≃ ι) (i : κ) :
    incident (A.submatrix e e) i = incident A (e i) := by
  unfold incident
  simp only [Matrix.submatrix_apply]
  rw [e.sum_comp (fun j => (A (e i) j).natAbs^2),e.sum_comp (fun j => (A j (e i)).natAbs^2)]

omit [DecidableEq ι] [DecidableEq κ] in
private theorem cost_equiv (A : Matrix ι ι ℤ) (e : κ ≃ ι) :
    Support.cost (A.submatrix e e) = Support.cost A := by
  unfold Support.cost
  simp only [Matrix.submatrix_apply]
  rw [← e.sum_comp (fun i => ∑ j, (A i j).natAbs^2)]
  exact Finset.sum_congr rfl fun i _ => e.sum_comp (fun j => (A (e i) j).natAbs^2)

omit [DecidableEq ι] [DecidableEq κ] in
private theorem incident_left (A : Matrix ι ι ℤ) (B : Matrix κ κ ℤ) (i : ι) :
    incident (fromBlocks A 0 0 B) (Sum.inl i) = incident A i := by
  simp [incident,Fintype.sum_sum_type]
omit [DecidableEq ι] [DecidableEq κ] in
private theorem incident_right (A : Matrix ι ι ℤ) (B : Matrix κ κ ℤ) (i : κ) :
    incident (fromBlocks A 0 0 B) (Sum.inr i) = incident B i := by
  simp [incident,Fintype.sum_sum_type]
omit [DecidableEq ι] [DecidableEq κ] in
private theorem cost_blocks (A : Matrix ι ι ℤ) (B : Matrix κ κ ℤ) :
    Support.cost (fromBlocks A 0 0 B) = Support.cost A + Support.cost B := by
  simp [Support.cost,Fintype.sum_sum_type]

def shift (b : ℕ) (A : Matrix ι ι ℤ) := (2:ℤ)^b • (1:Matrix ι ι ℤ)+A
noncomputable def data (b q : ℕ) (A : Matrix ι ι ℤ) : YeoInduction.Block :=
  { rows := Fintype.card ι
    height := smithCount (b+q) (shift b A)
    energy := Support.cost A
    singular := decide ((shift b A).det=0) }

private theorem split_aux (b q t cap : ℕ)
    (base : ∀ {α : Type u} [Fintype α] [DecidableEq α] [Nonempty α]
      (A : Matrix α α ℤ), Support.Connected A → (∀ i, incident A i ≤ cap) →
      YeoInduction.BlockValid (2^b) t (data b q A)) (n : ℕ) :
    ∀ {α : Type u} [Fintype α] [DecidableEq α] (A : Matrix α α ℤ),
      Fintype.card α ≤ n → (∀ i, incident A i≤cap) →
      ∃ L : List YeoInduction.Block,
        (∀ B ∈ L, YeoInduction.BlockValid (2^b) t B) ∧
        smithCount (b+q) (shift b A) = YeoInduction.blockHeight L ∧
        Support.cost A = YeoInduction.blockEnergy L ∧
        ((shift b A).det=0 → ∃ B∈L,B.singular=true) := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro α hf hd A hc hcap
    cases isEmpty_or_nonempty α with
    | inl hempty =>
      have hz := smithCount_le_card (b+q) (shift b A)
      rw [Fintype.card_eq_zero,Nat.le_zero] at hz
      refine ⟨[],by simp,by simpa [YeoInduction.blockHeight] using hz,by simp [YeoInduction.blockEnergy,Support.cost],?_⟩
      simp [Matrix.det_isEmpty]
    | inr hnon =>
      by_cases hconn : Support.Connected A
      · let B := data b q A
        refine ⟨[B],?_,by simp [B,data,YeoInduction.blockHeight],by simp [B,data,YeoInduction.blockEnergy],?_⟩
        · intro D hD
          have eq : D=B := by simpa using hD
          rw [eq]
          exact base A hconn hcap
        · intro h
          exact ⟨B,by simp,by simp [B,data,h]⟩
      unfold Support.Connected at hconn
      push Not at hconn
      obtain ⟨c,he,i,j,hij⟩ := hconn
      let p : α → Prop := fun l => c l = c i
      let _ : DecidablePred p := fun l => inferInstanceAs (Decidable (c l = c i))
      let L := {l // p l}
      let R := {l // ¬p l}
      let e : L ⊕ R ≃ α := Equiv.sumCompl p
      let B : Matrix L L ℤ := A.submatrix Subtype.val Subtype.val
      let C : Matrix R R ℤ := A.submatrix Subtype.val Subtype.val
      have heq : A.submatrix e e = fromBlocks B 0 0 C := by
        ext x y
        cases x with
        | inl x =>
          cases y with
          | inl y => rfl
          | inr y =>
            change A x.val y.val = 0
            by_contra hxy
            exact y.property ((he x.val y.val hxy).symm.trans x.property)
        | inr x =>
          cases y with
          | inr y => rfl
          | inl y =>
            change A x.val y.val = 0
            by_contra hxy
            exact x.property ((he x.val y.val hxy).trans y.property)
      have htot := Fintype.card_congr e
      rw [Fintype.card_sum] at htot
      have hl : 0 < Fintype.card L := Fintype.card_pos_iff.mpr ⟨⟨i,rfl⟩⟩
      have hr : 0 < Fintype.card R := Fintype.card_pos_iff.mpr ⟨⟨j,Ne.symm hij⟩⟩
      have capL (i : L) : incident B i≤cap := by
        have h := incident_equiv A e (Sum.inl i)
        rw [heq,incident_left] at h
        exact h.trans_le (hcap _)
      have capR (i : R) : incident C i≤cap := by
        have h := incident_equiv A e (Sum.inr i)
        rw [heq,incident_right] at h
        exact h.trans_le (hcap _)
      obtain ⟨LB,hLB,hHB,hEB,hSB⟩ := ih (Fintype.card L) (by omega) B le_rfl capL
      obtain ⟨LC,hLC,hHC,hEC,hSC⟩ := ih (Fintype.card R) (by omega) C le_rfl capR
      have shiftEq : (shift b A).submatrix e e=fromBlocks (shift b B) 0 0 (shift b C) := by
        unfold shift
        rw [Support.shifted_submatrix,heq,Support.shifted_blocks]
      have hheight := smithCount_submatrix_equiv (b+q) (shift b A) e
      rw [shiftEq,smithCount_fromBlocks,hHB,hHC] at hheight
      have henergy := cost_equiv A e
      rw [heq,cost_blocks,hEB,hEC] at henergy
      refine ⟨LB++LC,?_,?_,?_,?_⟩
      · intro D hD
        rcases List.mem_append.mp hD with h | h
        · exact hLB D h
        · exact hLC D h
      · simpa [YeoInduction.blockHeight] using hheight.symm
      · simpa [YeoInduction.blockEnergy] using henergy.symm
      · intro hs
        have hdet := Matrix.det_submatrix_equiv_self e (shift b A)
        rw [shiftEq,Matrix.det_fromBlocks_zero₂₁,hs] at hdet
        rcases mul_eq_zero.mp hdet with h | h
        · obtain ⟨D,hD,hD'⟩ := hSB h
          exact ⟨D,List.mem_append_left _ hD,hD'⟩
        · obtain ⟨D,hD,hD'⟩ := hSC h
          exact ⟨D,List.mem_append_right _ hD,hD'⟩

theorem splitBlocks (b q t cap : ℕ)
    (base : ∀ {α : Type u} [Fintype α] [DecidableEq α] [Nonempty α]
      (A : Matrix α α ℤ), Support.Connected A → (∀ i, incident A i≤cap) →
      YeoInduction.BlockValid (2^b) t (data b q A))
    (A : Matrix ι ι ℤ) (hc : ∀ i, incident A i≤cap) :
    ∃ L : List YeoInduction.Block,
      (∀ B ∈ L, YeoInduction.BlockValid (2^b) t B) ∧
      smithCount (b+q) (shift b A) = YeoInduction.blockHeight L ∧
      Support.cost A = YeoInduction.blockEnergy L ∧
      ((shift b A).det=0 → ∃ B∈L,B.singular=true) :=
  split_aux b q t cap base (Fintype.card ι) A le_rfl hc
#print axioms splitBlocks
end YeoComponent

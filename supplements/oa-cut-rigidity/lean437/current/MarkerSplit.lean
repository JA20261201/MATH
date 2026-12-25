import OAGeneralPairBound
import LongJoinAverage

/-! A split of a finite marker set into the two halves of a balanced cut is
charged to its separated ordered pairs. This avoids any case split on the
number of markers beyond the vacuous singleton case. -/
namespace OAGeneralCuts
open Finset
variable {k : ℕ}
local notation "P" => Fin (2*k)
noncomputable section
local instance (p : Prop) : Decidable p := Classical.propDecidable p

def splitMarkers (M I : Finset P) : Prop :=
  (M ∩ I).Nonempty ∧ (M \ I).Nonempty

def splitCuts (M : Finset P) : Finset (Finset P) :=
  ((univ : Finset P).powersetCard k).filter (splitMarkers M)

def separated (M I : Finset P) : Finset (P × P) :=
  (M ∩ I) ×ˢ (M \ I)

theorem splitCuts_bound (M : Finset P) :
    (splitCuts M).card ≤ M.card * (2*k-2).choose (k-1) := by
  classical
  let C := (univ : Finset P).powersetCard k
  let l := M.card
  by_cases hl : l ≤ 1
  · have he : splitCuts M = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro I hI
      obtain ⟨h1,h2⟩ := (mem_filter.mp hI).2
      have a := card_pos.mpr h1
      have b := card_pos.mpr h2
      have hsum := card_sdiff_add_card_inter M I
      omega
    simp [he]
  · have hl' : 0 < l-1 := by omega
    have per (I : Finset P) (hi : I ∈ splitCuts M) : l-1 ≤ (separated M I).card := by
      obtain ⟨h1,h2⟩ := (mem_filter.mp hi).2
      have h1' := card_pos.mpr h1
      have h2' := card_pos.mpr h2
      have he := card_sdiff_add_card_inter M I
      let a := (M ∩ I).card
      let b := (M \ I).card
      have ha : 0<a := h1'
      have hb : 0<b := h2'
      have hab : a+b=l := by omega
      change l-1 ≤ _
      rw [separated,card_product]
      change l-1 ≤ a*b
      have hmul : a+b-1 ≤ a*b := by
        have h1 : a-1+1=a := Nat.sub_add_cancel ha
        have h2 : b-1+1=b := Nat.sub_add_cancel hb
        have HH : (a-1)*(b-1) + a+b-1 = a*b := by
          have HH0 : (a-1)*(b-1) + (a-1)+(b-1)+1 = a*b := by
            calc
              _ = (a-1+1)*(b-1+1) := by ring
              _ = _ := by rw [h1,h2]
          omega
        omega
      simpa [hab] using hmul
    have hsub : splitCuts M ⊆ C := fun I hi => (mem_filter.mp hi).1
    have hlow : (l-1)*(splitCuts M).card ≤ ∑ I ∈ C, (separated M I).card := by
      calc
        _ = ∑ _I ∈ splitCuts M, (l-1) := by simp [Nat.mul_comm]
        _ ≤ ∑ I ∈ splitCuts M, (separated M I).card := sum_le_sum (fun I hi => per I hi)
        _ ≤ _ := sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => Nat.zero_le _)
    let pairs := M.offDiag
    have hcount (I : Finset P) : (separated M I).card =
        ∑ z ∈ pairs, if z.1 ∈ I ∧ z.2 ∉ I then 1 else 0 := by
      rw [←card_filter]
      congr 1
      ext z
      simp only [separated,pairs,mem_product,mem_inter,mem_sdiff,mem_filter,mem_offDiag]
      constructor
      · rintro ⟨⟨ha,hI⟩,hb,hN⟩
        exact ⟨⟨ha,hb,fun e => hN (e ▸ hI)⟩,hI,hN⟩
      · rintro ⟨⟨ha,hb,_⟩,hI,hN⟩
        exact ⟨⟨ha,hI⟩,hb,hN⟩
    have hpair (z : P × P) (hz : z ∈ pairs) :
        (∑ I ∈ C, if z.1 ∈ I ∧ z.2 ∉ I then 1 else 0) ≤ (2*k-2).choose (k-1) := by
      rw [←card_filter]
      apply count_fixed_two (mem_offDiag.mp hz).2.2
      intro I hi
      obtain ⟨hC,hz⟩ := mem_filter.mp hi
      exact ⟨(mem_powersetCard.mp hC).2,hz⟩
    have hup : (∑ I ∈ C, (separated M I).card) ≤ l*(l-1)*(2*k-2).choose (k-1) := by
      calc
        _ = ∑ I ∈ C, ∑ z ∈ pairs, if z.1 ∈ I ∧ z.2 ∉ I then 1 else 0 := sum_congr rfl (fun I _ => hcount I)
        _ = ∑ z ∈ pairs, ∑ I ∈ C, if z.1 ∈ I ∧ z.2 ∉ I then 1 else 0 := sum_comm
        _ ≤ ∑ _z ∈ pairs, (2*k-2).choose (k-1) := sum_le_sum hpair
        _ = _ := by simp [pairs,l,Nat.mul_sub_left_distrib]
    apply Nat.le_of_mul_le_mul_left _ hl'
    calc
      _ ≤ l*(l-1)*(2*k-2).choose (k-1) := hlow.trans hup
      _ = _ := by ring

end
end OAGeneralCuts
#print axioms OAGeneralCuts.splitCuts_bound

import LongJoinBound

/-! Average actual oriented joins over all balanced cuts. -/
namespace OAGeneralCuts
open Finset
universe u
variable {k : ℕ} {A : Type u}
local notation "P" => Fin (2*k)
noncomputable section
local instance (p : Prop) : Decidable p := Classical.propDecidable p

def longPairs (F : Finset (Word k A)) (T : Word k A → Prop)
    (m : ℕ) (I : Finset P) : Finset (Word k A × Word k A) :=
  (F ×ˢ F).filter (fun z => m ≤ (diffSites z.1 z.2).card ∧ T (mix I true z.1 z.2))

theorem longPairs_eq_offDiag (F : Finset (Word k A)) (T : Word k A → Prop)
    {m : ℕ} (hm : 0 < m) (I : Finset P) :
    longPairs F T m I =
      F.offDiag.filter (fun z => m ≤ (diffSites z.1 z.2).card ∧ T (mix I true z.1 z.2)) := by
  classical
  ext z
  simp only [longPairs,mem_filter,mem_offDiag,mem_product]
  constructor
  · rintro ⟨⟨hx,hy⟩,hlen,ht⟩
    refine ⟨⟨hx,hy,?_⟩,hlen,ht⟩
    intro he
    rw [he] at hlen
    simp [diffSites] at hlen
    omega
  · rintro ⟨⟨hx,hy,_⟩,hl,ht⟩
    exact ⟨⟨hx,hy⟩,hl,ht⟩

theorem exists_bounded_long_pairs {T : Word k A → Prop} (D : ProjectionInjective T)
    (F : Finset (Word k A)) (m : ℕ) (hm : 0 < m) (hmk : m ≤ k) :
    ∃ I : Finset P, I.card = k ∧
      (2*k).choose k * (longPairs F T m I).card ≤
        2^(2*k-m) * F.card * (F.card-1) := by
  classical
  let C := (univ : Finset P).powersetCard k
  let U := F.offDiag
  let hit (z : Word k A × Word k A) (I : Finset P) :=
    m ≤ (diffSites z.1 z.2).card ∧ T (mix I true z.1 z.2)
  have hsize : C.card = (2*k).choose k := by simp [C]
  have hpos : C.Nonempty := by
    have hcap : k ≤ (univ : Finset P).card := by simp; omega
    obtain ⟨I,hI,hcard⟩ := exists_subset_card_eq hcap
    exact ⟨I,mem_powersetCard.mpr ⟨hI,hcard⟩⟩
  obtain ⟨I,hI,hmin⟩ := exists_min_image C (fun I => (longPairs F T m I).card) hpos
  refine ⟨I,(mem_powersetCard.mp hI).2,?_⟩
  have hcount (J : Finset P) : (longPairs F T m J).card =
      ∑ z ∈ U, if hit z J then 1 else 0 := by
    rw [longPairs_eq_offDiag F T hm J,card_filter]
  have hav : (2*k).choose k * (longPairs F T m I).card ≤
      ∑ J ∈ C, (longPairs F T m J).card := by
    rw [← hsize, ← sum_const_nat (s := C) (f := fun _ => (longPairs F T m I).card)
      (fun _ _ => rfl)]
    exact sum_le_sum fun J hJ => hmin J hJ
  have hb (z : Word k A × Word k A) :
      (∑ J ∈ C, if hit z J then 1 else 0) ≤ 2^(2*k-m) := by
    by_cases hz : m ≤ (diffSites z.1 z.2).card
    · rw [← card_filter]
      have he : C.filter (fun J => hit z J) = orientedJoins T z.1 z.2 := by
        ext J
        simp [C,hit,hz]
      rw [he]
      exact long_join_bound D m hmk hz
    · simp [hit,hz]
  calc
    _ ≤ ∑ J ∈ C, (longPairs F T m J).card := hav
    _ = ∑ J ∈ C, ∑ z ∈ U, if hit z J then 1 else 0 := by
      apply sum_congr rfl
      intro J _
      exact hcount J
    _ = ∑ z ∈ U, ∑ J ∈ C, if hit z J then 1 else 0 := sum_comm
    _ ≤ ∑ _z ∈ U, 2^(2*k-m) := sum_le_sum (fun z _ => hb z)
    _ = _ := by simp [U,Nat.mul_sub_left_distrib,Nat.mul_sub_right_distrib]; ring
end
end OAGeneralCuts
#print axioms OAGeneralCuts.longPairs_eq_offDiag
#print axioms OAGeneralCuts.exists_bounded_long_pairs

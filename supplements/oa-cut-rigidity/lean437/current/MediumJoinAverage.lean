import MarkerSplit
import ShortCluster

/-! Joint averaging of long shared-join vertices and split short centers.
Both charges refer to the same actual oriented balanced cut. -/
namespace OAGeneralCuts
open Finset
universe u
variable {k : ℕ} {A : Type u}
local notation "P" => Fin (2*k)
noncomputable section
local instance (p : Prop) : Decidable p := Classical.propDecidable p

def allBalancedCuts (k : ℕ) : Finset (Finset (Fin (2*k))) :=
  (univ : Finset (Fin (2*k))).powersetCard k

@[simp] theorem card_allBalancedCuts (k : ℕ) :
    (allBalancedCuts k).card = (2*k).choose k := by simp [allBalancedCuts]

/-- Unlike the single-cut existence theorem this estimates the entire sum,
so a different cut-dependent charge can be added before minimizing. -/
theorem sum_long_pairs_bound {T : Word k A → Prop} (D : ProjectionInjective T)
    (F : Finset (Word k A)) (m : ℕ) (hm : 0 < m) (hmk : m ≤ k) :
    (∑ I ∈ allBalancedCuts k, (longPairs F T m I).card) ≤
      2^(2*k-m) * F.card * (F.card-1) := by
  classical
  let C := allBalancedCuts k
  let U := F.offDiag
  let hit (z : Word k A × Word k A) (I : Finset P) :=
    m ≤ (diffSites z.1 z.2).card ∧ T (mix I true z.1 z.2)
  have hcount (J : Finset P) : (longPairs F T m J).card =
      ∑ z ∈ U, if hit z J then 1 else 0 := by
    rw [longPairs_eq_offDiag F T hm J,card_filter]
  have hb (z : Word k A × Word k A) :
      (∑ J ∈ C, if hit z J then 1 else 0) ≤ 2^(2*k-m) := by
    by_cases hz : m ≤ (diffSites z.1 z.2).card
    · rw [← card_filter]
      have he : C.filter (fun J => hit z J) = orientedJoins T z.1 z.2 := by
        ext J
        simp [C,allBalancedCuts,hit,hz]
      rw [he]
      exact long_join_bound D m hmk hz
    · simp [hit,hz]
  calc
    _ = ∑ J ∈ C, ∑ z ∈ U, if hit z J then 1 else 0 := by
      apply sum_congr rfl
      intro J _
      exact hcount J
    _ = ∑ z ∈ U, ∑ J ∈ C, if hit z J then 1 else 0 := sum_comm
    _ ≤ ∑ _z ∈ U, 2^(2*k-m) := sum_le_sum (fun z _ => hb z)
    _ = _ := by simp [U,Nat.mul_sub_left_distrib,Nat.mul_left_comm,Nat.mul_comm]

def splitCenterWords (F : Finset (Word k A)) (T : Word k A → Prop)
    (I : Finset P) : Finset (Word k A) :=
  (F.image (chosenShortCenter T)).filter (splitCenter T F I)

theorem splitCenter_word_mem {F : Finset (Word k A)} {T : Word k A → Prop}
    {I : Finset P} {w : Word k A} (h : splitCenter T F I w) :
    w ∈ splitCenterWords F T I := by
  classical
  obtain ⟨i,j,hi,hj,hiI,hjI⟩ := h
  obtain ⟨x,hx,hc,_⟩ := (mem_filter.mp hi).2
  exact mem_filter.mpr ⟨mem_image.mpr ⟨x,hx,hc⟩,i,j,hi,hj,hiI,hjI⟩

theorem splitCenter_iff_splitMarkers (T : Word k A → Prop) (F : Finset (Word k A))
    (I : Finset P) (w : Word k A) :
    splitCenter T F I w ↔ splitMarkers (centerMarkers T F w) I := by
  constructor
  · rintro ⟨i,j,hi,hj,hiI,hjI⟩
    exact ⟨⟨i,mem_inter.mpr ⟨hi,hiI⟩⟩,⟨j,mem_sdiff.mpr ⟨hj,hjI⟩⟩⟩
  · rintro ⟨⟨i,hi⟩,⟨j,hj⟩⟩
    exact ⟨i,j,(mem_inter.mp hi).1,(mem_sdiff.mp hj).1,
      (mem_inter.mp hi).2,(mem_sdiff.mp hj).2⟩

/-- Count a split center only once even when many residual cells share its
marker set. The cluster size bound and the exact partition of all cells
yield a linear, not quadratic, contribution. -/
theorem sum_split_center_bound (F : Finset (Word k A)) (T : Word k A → Prop) :
    (∑ I ∈ allBalancedCuts k, (splitCenterWords F T I).card) ≤
      (2*k-2).choose (k-1) * F.card := by
  classical
  let C := allBalancedCuts k
  let U := F.image (chosenShortCenter T)
  let l := (2*k-2).choose (k-1)
  have hcount (I : Finset P) : (splitCenterWords F T I).card =
      ∑ w ∈ U, if splitCenter T F I w then 1 else 0 := by
    rw [splitCenterWords,card_filter]
  have hb (w : Word k A) : (∑ I ∈ C, if splitCenter T F I w then 1 else 0) ≤
      (F.filter fun x => chosenShortCenter T x = w).card * l := by
    rw [← card_filter]
    have he : C.filter (fun I => splitCenter T F I w) = splitCuts (centerMarkers T F w) := by
      ext I
      simp only [C,allBalancedCuts,splitCuts,mem_filter,splitCenter_iff_splitMarkers]
    rw [he]
    exact (splitCuts_bound (centerMarkers T F w)).trans
      (Nat.mul_le_mul_right l (centerMarkers_card_le T F w))
  calc
    _ = ∑ I ∈ C, ∑ w ∈ U, if splitCenter T F I w then 1 else 0 :=
      sum_congr rfl (fun I _ => hcount I)
    _ = ∑ w ∈ U, ∑ I ∈ C, if splitCenter T F I w then 1 else 0 := sum_comm
    _ ≤ ∑ w ∈ U, (F.filter fun x => chosenShortCenter T x = w).card*l :=
      sum_le_sum (fun w _ => hb w)
    _ = _ := by rw [←sum_mul,←center_partition_card]; exact Nat.mul_comm _ _

def mediumCharge (F : Finset (Word k A)) (T : Word k A → Prop)
    (I : Finset P) : ℕ :=
  (longPairs F T (k/2+2) I).card + (splitCenterWords F T I).card

/-- A SINGLE balanced cut simultaneously pays both charges, obtained by
minimizing their sum, not by combining two separately optimized cuts. -/
theorem exists_bounded_medium_charge {T : Word k A → Prop} (D : ProjectionInjective T)
    (F : Finset (Word k A)) (hk : 3 ≤ k) :
    ∃ I : Finset P, I.card = k ∧
      (2*k).choose k * mediumCharge F T I ≤
        2^(2*k-(k/2+2)) * F.card * (F.card-1) + (2*k-2).choose (k-1) * F.card := by
  classical
  let C := allBalancedCuts k
  have hn : C.Nonempty := by
    have hcap : k ≤ (univ : Finset P).card := by simp; omega
    obtain ⟨I,hI,hcard⟩ := exists_subset_card_eq hcap
    exact ⟨I,mem_powersetCard.mpr ⟨hI,hcard⟩⟩
  obtain ⟨I,hI,hmin⟩ := exists_min_image C (mediumCharge F T) hn
  refine ⟨I,(mem_powersetCard.mp hI).2,?_⟩
  have hav : (2*k).choose k * mediumCharge F T I ≤
      ∑ J ∈ C, mediumCharge F T J := by
    rw [← card_allBalancedCuts, ← sum_const_nat (s := C) (f := fun _ => mediumCharge F T I)
      (fun _ _ => rfl)]
    exact sum_le_sum fun J hJ => hmin J hJ
  apply hav.trans
  unfold mediumCharge
  rw [sum_add_distrib]
  exact Nat.add_le_add (sum_long_pairs_bound D F _ (by omega) (by omega))
    (sum_split_center_bound F T)

end
end OAGeneralCuts

#print axioms OAGeneralCuts.sum_long_pairs_bound
#print axioms OAGeneralCuts.sum_split_center_bound
#print axioms OAGeneralCuts.exists_bounded_medium_charge

import MediumJoinAverage

/-! Condition on all actually chosen mismatch marker sites lying in the same
half. Pad to the declared off-cell budget m before counting completions;
there is no monotonic-binomial estimate hidden in the argument. -/
namespace OAGeneralCuts
open Finset
universe u
variable {k : ℕ} {A : Type u}
local notation "P" => Fin (2*k)
noncomputable section
local instance (p : Prop) : Decidable p := Classical.propDecidable p

def allMarkerSites (F : Finset (Word k A)) (T : Word k A → Prop) : Finset P :=
  univ.filter fun i => ∃ x ∈ F, shortMarker T x = some i

theorem allMarkerSites_card (F : Finset (Word k A)) (T : Word k A → Prop) :
    (allMarkerSites F T).card ≤ F.card := by
  classical
  have hb : (allMarkerSites F T).card ≤ (F.image (shortMarker T)).card := by
    apply card_le_card_of_injOn (fun i : P => some i)
    · intro i hi
      obtain ⟨x,hx,hxm⟩ := (mem_filter.mp hi).2
      exact mem_image.mpr ⟨x,hx,hxm⟩
    · intro i _ j _ he
      exact Option.some.inj he
  exact hb.trans card_image_le

theorem centerMarkers_subset_all (F : Finset (Word k A)) (T : Word k A → Prop)
    (w : Word k A) : centerMarkers T F w ⊆ allMarkerSites F T := by
  classical
  intro i hi
  obtain ⟨x,hx,_,hm⟩ := (mem_filter.mp hi).2
  exact mem_filter.mpr ⟨mem_univ _,x,hx,hm⟩

theorem no_split_if_all_markers (F : Finset (Word k A)) (T : Word k A → Prop)
    (I : Finset P) (hI : allMarkerSites F T ⊆ I) :
    splitCenterWords F T I = ∅ := by
  classical
  apply eq_empty_iff_forall_notMem.mpr
  intro w hw
  obtain ⟨i,j,hi,hj,hiI,hjI⟩ := (mem_filter.mp hw).2
  exact hjI (hI (centerMarkers_subset_all F T w hj))

/-- At least the indicated number of oriented balanced cuts contain a
prescribed m-set of sites. Among them a cut with no long joins exists as soon
as the total long-pair incidence count is smaller than this number. With all
markers in that m-set none of the centers split. -/
theorem exists_zero_medium_charge_conditioned {T : Word k A → Prop}
    (D : ProjectionInjective T) (F : Finset (Word k A)) (hk : 3 ≤ k)
    (m : ℕ) (hF : F.card ≤ m) (hmk : m ≤ k)
    (hbudget : 2^(2*k-(k/2+2))*m*(m-1) < (2*k-m).choose (k-m)) :
    ∃ I : Finset P, I.card = k ∧ mediumCharge F T I = 0 := by
  classical
  let marks := allMarkerSites F T
  have hmcap : m ≤ (univ : Finset P).card := by simp; omega
  obtain ⟨G,hMG,hGu,hG⟩ := exists_subsuperset_card_eq (subset_univ marks)
    ((allMarkerSites_card F T).trans hF) hmcap
  let C := (allBalancedCuts k).filter (fun I => G ⊆ I)
  have hcard : C.card = (2*k-m).choose (k-m) := by
    unfold C allBalancedCuts
    rw [card_filter_powersetCard_subset G univ k hGu (by omega),card_univ,Fintype.card_fin,hG]
  have hsub : C ⊆ allBalancedCuts k := filter_subset _ _
  have htotal : (∑ I ∈ allBalancedCuts k, (longPairs F T (k/2+2) I).card) ≤
      2^(2*k-(k/2+2))*m*(m-1) := by
    apply (sum_long_pairs_bound D F _ (by omega) (by omega)).trans
    gcongr
  have hgood : ∃ I ∈ C, (longPairs F T (k/2+2) I).card = 0 := by
    by_contra! hn
    have hc : C.card ≤ ∑ I ∈ C, (longPairs F T (k/2+2) I).card := by
      calc
        _ = ∑ _I ∈ C, 1 := by simp
        _ ≤ _ := sum_le_sum fun I hI => (Nat.one_le_iff_ne_zero.mpr (hn I hI))
    have hle := hc.trans (sum_le_sum_of_subset_of_nonneg hsub
      (fun _ _ _ => Nat.zero_le _))
    exact (not_le_of_gt (by rw [hcard]; exact hbudget)) (hle.trans htotal)
  obtain ⟨I,hIC,hno⟩ := hgood
  obtain ⟨hbal,hGI⟩ := mem_filter.mp hIC
  have hz := no_split_if_all_markers F T I (hMG.trans hGI)
  exact ⟨I,(mem_powersetCard.mp hbal).2,by simp [mediumCharge,hno,hz]⟩

end
end OAGeneralCuts

#print axioms OAGeneralCuts.allMarkerSites_card
#print axioms OAGeneralCuts.no_split_if_all_markers
#print axioms OAGeneralCuts.exists_zero_medium_charge_conditioned

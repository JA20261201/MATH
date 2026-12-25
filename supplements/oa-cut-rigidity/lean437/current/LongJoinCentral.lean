import LongJoinAverage

/-! Sharpened per-pair join bound: for the branch in which two words share
at least k coordinates, all candidate cuts have the same membership on the
prescribed changed coordinates and the same free-half cardinality. -/
namespace OAGeneralCuts
open Finset
universe u
variable {k : ℕ} {A : Type u}
local notation "P" => Fin (2*k)
noncomputable section
local instance (p : Prop) : Decidable p := Classical.propDecidable p

def longJoinCap (k m : ℕ) : ℕ :=
  max ((2*k-m).choose ((2*k-m)/2)) (2^k)

theorem long_join_bound_central {T : Word k A → Prop} (D : ProjectionInjective T)
    {x y : Word k A} (m : ℕ) (_hm : m ≤ k)
    (hd : m ≤ (diffSites x y).card) :
    (orientedJoins T x y).card ≤ longJoinCap k m := by
  classical
  by_cases h : k ≤ (diffSites x y).card
  · obtain ⟨E,hE,hEc⟩ := exists_subset_card_eq h
    have hb := oriented_bound_many_differences D hEc
      (fun i hi => (mem_filter.mp (hE hi)).2)
    exact hb.trans (le_max_right _ _)
  · obtain ⟨E,hE,hEc⟩ := exists_subset_card_eq hd
    let G := (diffSites x y)ᶜ
    have hg : k ≤ G.card := by
      dsimp [G]; rw [card_compl,Fintype.card_fin]; omega
    obtain ⟨K,hKG,hK⟩ := exists_subset_card_eq hg
    let V := (Eᶜ : Finset P)
    have hv : V.card = 2*k-m := by simp [V,card_compl,hEc]
    have mix_same {I J : Finset P} (hI : I ∈ orientedJoins T x y)
        (hJ : J ∈ orientedJoins T x y) :
        mix I true x y = mix J true x y := by
      apply D (mem_orientedJoins.mp hI).2 (mem_orientedJoins.mp hJ).2 K hK
      intro i hi
      have ha : x i = y i := by
        have hn := mem_compl.mp (hKG hi)
        by_contra! hne
        exact hn (mem_filter.mpr ⟨mem_univ _,hne⟩)
      by_cases hiI : i ∈ I <;> by_cases hiJ : i ∈ J <;> simp [mix,hiI,hiJ,ha]
    have inter_same {I J : Finset P} (hI : I ∈ orientedJoins T x y)
        (hJ : J ∈ orientedJoins T x y) :
        I ∩ E = J ∩ E := by
      ext i
      by_cases hi : i ∈ E
      · have hxy := (mem_filter.mp (hE hi)).2
        have hword := congrFun (mix_same hI hJ) i
        by_cases hiI : i ∈ I <;> by_cases hiJ : i ∈ J <;>
          simp [mix,hiI,hiJ,hi] at hword ⊢
        · exact False.elim (hxy hword)
        · exact False.elim (hxy hword.symm)
      · simp [hi]
    by_cases hn : (orientedJoins T x y).Nonempty
    · obtain ⟨I0,hI0⟩ := hn
      let j := (I0 ∩ E).card
      have hcard : (orientedJoins T x y).card ≤ (V.powersetCard (k-j)).card := by
        apply card_le_card_of_injOn (fun I : Finset P => I \ E)
        · intro I hI
          apply mem_powersetCard.mpr
          constructor
          · intro i hi
            exact mem_compl.mpr (mem_sdiff.mp hi).2
          · have hIcard := (mem_orientedJoins.mp hI).1
            have hsum := card_sdiff_add_card_inter I E
            rw [inter_same hI hI0,hIcard] at hsum
            change (I \ E).card = k-(I0 ∩ E).card
            omega
        · intro I hI J hJ he
          have hf := inter_same hI hJ
          calc
            I = (I \ E) ∪ (I ∩ E) := by ext i; simp
            _ = (J \ E) ∪ (J ∩ E) := by change I \ E = J \ E at he; rw [he,hf]
            _ = J := by ext i; simp
      calc
        _ ≤ (V.powersetCard (k-j)).card := hcard
        _ = (2*k-m).choose (k-j) := by rw [card_powersetCard,hv]
        _ ≤ ((2*k-m).choose ((2*k-m)/2)) := Nat.choose_le_middle _ _
        _ ≤ _ := le_max_left _ _
    · simp [not_nonempty_iff_eq_empty.mp hn]

end
end OAGeneralCuts
#print axioms OAGeneralCuts.long_join_bound_central

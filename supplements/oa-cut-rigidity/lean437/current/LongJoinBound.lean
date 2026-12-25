import OAGeneralPairBound
import HighDistanceAveraging

/-! A long-distance pair can join on exponentially few balanced cuts.
Use the actual mix map, not a condition on an abstract incidence table. -/
namespace OAGeneralCuts
open Finset
universe u
variable {k : ℕ} {A : Type u}
local notation "P" => Fin (2*k)
noncomputable section
local instance (p : Prop) : Decidable p := Classical.propDecidable p

def diffSites (x y : Word k A) : Finset P :=
  univ.filter (fun i => x i ≠ y i)

theorem long_join_bound {T : Word k A → Prop} (D : ProjectionInjective T)
    {x y : Word k A} (m : ℕ) (hm : m ≤ k)
    (hd : m ≤ (diffSites x y).card) :
    (orientedJoins T x y).card ≤ 2^(2*k-m) := by
  classical
  by_cases h : k ≤ (diffSites x y).card
  · obtain ⟨E,hE,hEc⟩ := exists_subset_card_eq h
    have hb := oriented_bound_many_differences D hEc
      (fun i hi => (mem_filter.mp (hE hi)).2)
    exact hb.trans (Nat.pow_le_pow_right (by decide) (by omega))
  · obtain ⟨E,hE,hEc⟩ := exists_subset_card_eq hd
    let G := (diffSites x y)ᶜ
    have hg : k ≤ G.card := by
      dsimp [G]; rw [card_compl,Fintype.card_fin]; omega
    obtain ⟨K,hKG,hK⟩ := exists_subset_card_eq hg
    let V := (Eᶜ : Finset P)
    have hv : V.card = 2*k-m := by simp [V,card_compl,hEc]
    rw [←hv,←card_powerset]
    apply card_le_card_of_injOn (fun I : Finset P => I \ E)
    · intro I _
      apply mem_powerset.mpr
      intro i hi
      exact mem_compl.mpr (mem_sdiff.mp hi).2
    · intro I hI J hJ he
      have hw : mix I true x y = mix J true x y := by
        apply D (mem_orientedJoins.mp hI).2 (mem_orientedJoins.mp hJ).2 K hK
        intro i hi
        have ha : x i = y i := by
          have hn := mem_compl.mp (hKG hi)
          by_contra! hne
          exact hn (mem_filter.mpr ⟨mem_univ _,hne⟩)
        by_cases hiI : i ∈ I <;> by_cases hiJ : i ∈ J <;> simp [mix,hiI,hiJ,ha]
      ext i
      by_cases hi : i ∈ E
      · have hxy := (mem_filter.mp (hE hi)).2
        have hword := congrFun hw i
        by_cases hiI : i ∈ I <;> by_cases hiJ : i ∈ J <;>
          simp [mix,hiI,hiJ] at hword ⊢
        · exact False.elim (hxy hword)
        · exact False.elim (hxy hword.symm)
      · have hh := congrArg (fun F : Finset P => i ∈ F) he
        simpa [hi] using hh

def longJoin (T : Word k A → Prop) (m : ℕ) (F : Finset (Word k A))
    (x y : Word k A) (I : Finset P) : Prop :=
  x ∈ F ∧ y ∈ F ∧ m ≤ (diffSites x y).card ∧ T (mix I true x y)

/-- Union bound on actual oriented joins of long residual pairs. The coarse
ordered-pair bound avoids any need for a decidable ordering of the alphabet. -/
theorem exists_no_long_join {T : Word k A → Prop} (D : ProjectionInjective T)
    (F : Finset (Word k A)) (m : ℕ) (hm : m ≤ k)
    (hbudget : F.card^2 * 2^(2*k-m) < (2*k).choose k) :
    ∃ I : Finset P, I.card = k ∧
      ∀ x y, x ∈ F → y ∈ F → m ≤ (diffSites x y).card → ¬T (mix I true x y) := by
  classical
  let C := (univ : Finset P).powersetCard k
  let U := F ×ˢ F
  let pairCuts := fun xy : Word k A × Word k A =>
    if m ≤ (diffSites xy.1 xy.2).card then orientedJoins T xy.1 xy.2 else ∅
  let B := U.biUnion pairCuts
  have hsub : B.card ≤ U.card * 2^(2*k-m) := by
    calc
      _ ≤ ∑ z ∈ U, (pairCuts z).card := card_biUnion_le
      _ ≤ ∑ _z ∈ U, 2^(2*k-m) := by
        apply sum_le_sum
        intro z hz
        by_cases h : m ≤ (diffSites z.1 z.2).card
        · simpa [pairCuts,h] using long_join_bound D m hm h
        · simp [pairCuts,h]
      _ = _ := by simp
  have hB : B.card < C.card := by
    exact hsub.trans_lt (by simpa [U,C,pow_two] using hbudget)
  have hnon : (C \ B).Nonempty := by
    by_contra! hn
    have he : C \ B = ∅ := hn
    have hle : C.card ≤ B.card := card_le_card (sdiff_eq_empty_iff_subset.mp he)
    omega
  obtain ⟨I,hI⟩ := hnon
  obtain ⟨hIC,hIB⟩ := mem_sdiff.mp hI
  refine ⟨I,(mem_powersetCard.mp hIC).2,?_⟩
  intro x y hx hy hd hmix
  apply hIB
  refine mem_biUnion.mpr ⟨(x,y),mem_product.mpr ⟨hx,hy⟩,?_⟩
  simp only [pairCuts,hd,ite_eq_left,mem_orientedJoins]
  exact ⟨(mem_powersetCard.mp hIC).2,hmix⟩

end
end OAGeneralCuts
#print axioms OAGeneralCuts.long_join_bound
#print axioms OAGeneralCuts.exists_no_long_join

import LongJoinBound
import OAGeneralRigidity

/-! A walk of three nonloop edges must yield a long mixed pair. Repetition of
vertices or edges is allowed, which is crucial for excluding 2-cycles. -/
namespace OAGeneralCuts
open Finset
universe u
variable {k : ℕ} {A : Type u}
local notation "P" => Fin (2*k)
noncomputable section
local instance (p : Prop) : Decidable p := Classical.propDecidable p

def longThreshold (k : ℕ) : ℕ := (k+2)/2+1

theorem diffSites_eq_compl (x y : Word k A) : diffSites x y = (agrees x y)ᶜ := by
  classical
  ext i
  simp [diffSites,agrees_mem]

theorem diff_card_mix (I : Finset P) (a b c d : Word k A) :
    (diffSites (mix I true a b) (mix I true c d)).card =
    (I ∩ diffSites a c).card + (Iᶜ ∩ diffSites b d).card := by
  classical
  have he : diffSites (mix I true a b) (mix I true c d) =
      (I ∩ diffSites a c) ∪ (Iᶜ ∩ diffSites b d) := by
    ext i
    by_cases hi : i ∈ I <;> simp [diffSites,mix,hi]
  rw [he,card_union_of_disjoint]
  exact disjoint_left.mpr (fun i hi hj => (mem_compl.mp (mem_inter.mp hj).1) (mem_inter.mp hi).1)

theorem diff_partition (I : Finset P) (a b : Word k A) :
    (I ∩ diffSites a b).card + (Iᶜ ∩ diffSites a b).card = (diffSites a b).card := by
  classical
  rw [←card_union_of_disjoint]
  · congr 1
    ext i
    by_cases hi : i ∈ I <;> simp [hi]
  · exact disjoint_left.mpr (fun i hi hj => (mem_compl.mp (mem_inter.mp hj).1) (mem_inter.mp hi).1)

theorem half_difference_pos {T : Word k A → Prop} (D : ProjectionInjective T)
    {I : Finset P} (hI : I.card = k) {a b : Word k A}
    (ha : T a) (hb : T b) (hne : a ≠ b) :
    0 < (I ∩ diffSites a b).card := by
  classical
  by_contra! h
  apply hne
  apply D ha hb I hI
  intro i hi
  by_contra hne'
  have hmem : i ∈ I ∩ diffSites a b :=
    mem_inter.mpr ⟨hi,mem_filter.mpr ⟨mem_univ _,hne'⟩⟩
  exact (not_lt_of_ge h) (card_pos.mpr ⟨i,hmem⟩)

theorem walk_long_pair {T : Word k A → Prop} (D : ProjectionInjective T)
    {I : Finset P} (hI : I.card = k) {a b c e : Word k A}
    (ha : T a) (hb : T b) (hc : T c) (he : T e)
    (hab : a ≠ b) (hbc : b ≠ c) (hce : c ≠ e) :
    longThreshold k ≤ (diffSites (mix I true a b) (mix I true b c)).card ∨
    longThreshold k ≤ (diffSites (mix I true b c) (mix I true c e)).card := by
  classical
  have h1 := half_difference_pos D hI ha hb hab
  have hI' : (Iᶜ).card = k := by rw [card_compl,Fintype.card_fin,hI]; omega
  have h2 := half_difference_pos D hI' hc he hce
  have h3 : k+1 ≤ (diffSites b c).card := by
    by_contra! hh
    have hag : k ≤ (agrees b c).card := by
      have h := diffSites_eq_compl b c
      rw [h,card_compl,Fintype.card_fin] at hh
      omega
    obtain ⟨K,hK,hcard⟩ := exists_subset_card_eq hag
    apply hbc
    exact D hb hc K hcard (fun i hi => (agrees_mem _ _ _).mp (hK hi))
  have h4 := diff_partition I b c
  rw [diff_card_mix,diff_card_mix,longThreshold]
  omega

/-- On a chosen cut with no long join, actual nonzero off-edge residuals do
not admit a directed walk of length three. -/
theorem no_three_walk {T : Word k A → Prop} (D : ProjectionInjective T)
    {I : Finset P} (hI : I.card = k) (F : Finset (Word k A))
    (hgood : ∀ x y, x ∈ F → y ∈ F → longThreshold k ≤ (diffSites x y).card →
      ¬ T (mix I true x y))
    {a b c e : Word k A} (ha : T a) (hb : T b) (hc : T c) (he : T e)
    (hab : a ≠ b) (hbc : b ≠ c) (hce : c ≠ e)
    (hx : mix I true a b ∈ F) (hy : mix I true b c ∈ F)
    (hz : mix I true c e ∈ F) : False := by
  have h1 : mix I true (mix I true b c) (mix I true a b) = b := by
    funext i; by_cases hi : i ∈ I <;> simp [mix,hi]
  have h2 : mix I true (mix I true b c) (mix I true c e) = mix I true b e := by
    funext i; by_cases hi : i ∈ I <;> simp [mix,hi]
  have h3 : mix I true (mix I true c e) (mix I true b c) = c := by
    funext i; by_cases hi : i ∈ I <;> simp [mix,hi]
  have hsym (x y : Word k A) : diffSites x y = diffSites y x := by
    ext i; simp [diffSites, ne_comm]
  rcases walk_long_pair D hI ha hb hc he hab hbc hce with h | h
  · rw [hsym] at h
    exact hgood _ _ hy hx h (h1.symm ▸ hb)
  · rw [hsym] at h
    exact hgood _ _ hz hy h (h3.symm ▸ hc)

end
end OAGeneralCuts
#print axioms OAGeneralCuts.walk_long_pair
#print axioms OAGeneralCuts.no_three_walk

import ShadowBound

/-! Delete a prescribed number of mandatory sites from each actual
surviving cut. Each fiber injects into a list of possible right
endpoints, whose restrictions to the remaining sites inherit distance. -/
namespace OAGeneralCuts
open Finset
universe u
variable {k s t : ℕ} {A : Type u}
local notation "P" => Fin (2*k)
abbrev ShadowMark (k : ℕ) := Sigma (fun _ : Finset (Fin (2*k)) => Finset (Fin (2*k)))
noncomputable section
local instance (p : Prop) : Decidable p := Classical.propDecidable p

def shadowMarks (T : Word k A → Prop) (x : Word k A) (t : ℕ) :
    Finset (ShadowMark k) :=
  (survivingCuts T x).sigma fun I => (mandatory T x I).powersetCard t

def shadowImage (z : ShadowMark k) : Finset P := z.1 \ z.2

theorem mark_mem {T : Word k A → Prop} {x : Word k A} {m : ShadowMark k} :
    m ∈ shadowMarks T x t ↔
      m.1 ∈ survivingCuts T x ∧ m.2 ⊆ mandatory T x m.1 ∧ m.2.card = t := by
  classical
  simp only [shadowMarks,mem_sigma,mem_powersetCard]

theorem shadowImage_mem {T : Word k A → Prop} {x : Word k A} {m : ShadowMark k}
    (hm : m ∈ shadowMarks T x t) :
    shadowImage m ∈ (univ : Finset P).powersetCard (k-t) := by
  obtain ⟨hc,hZ,ht⟩ := mark_mem.mp hm
  exact mem_powersetCard.mpr ⟨subset_univ _,by
    rw [shadowImage,card_sdiff_of_subset (hZ.trans mandatory_subset),
      (mem_survivingCuts.mp hc).1,ht]⟩

/-- Choose only the right endpoint (unique on a balanced surviving cut when s<k).
The off-word is a harmless fallback outside the surviving cuts. -/
def rightEndpoint (T : Word k A → Prop) (x : Word k A) (I : Finset P) : Word k A :=
  if h : ∃ v, T v ∧ Endpoint x v Iᶜ then Classical.choose h else x

theorem rightEndpoint_spec {T : Word k A → Prop} {x : Word k A} {I : Finset P}
    (hI : I ∈ survivingCuts T x) :
    T (rightEndpoint T x I) ∧ Endpoint x (rightEndpoint T x I) Iᶜ := by
  classical
  obtain ⟨hc,u,v,hu,hv,huI,hvI⟩ := mem_survivingCuts.mp hI
  have hex : ∃ v, T v ∧ Endpoint x v Iᶜ := ⟨v,hv,by
    simpa only [compl_eq_univ_sdiff] using hvI⟩
  simpa only [rightEndpoint,dite_eq_left hex] using Classical.choose_spec hex

/-- From a valid mark the mismatches outside its shadow are exactly the deleted sites. -/
theorem shadow_mismatches {T : Word k A → Prop} (H : StrongDistance T s)
    (hs : s < k) {x : Word k A} {m : ShadowMark k} (hm : m ∈ shadowMarks T x t) :
    (agrees x (rightEndpoint T x m.1))ᶜ \ shadowImage m = m.2 := by
  classical
  obtain ⟨hI,hZ,ht⟩ := mark_mem.mp hm
  obtain ⟨hv,hvI⟩ := rightEndpoint_spec hI
  have heq := mandatory_eq H hs (mem_survivingCuts.mp hI).1 hv hvI
  have hsub : mandatory T x m.1 ⊆ m.1 := mandatory_subset
  rw [← heq]
  ext i
  simp only [shadowImage,mem_sdiff]
  constructor
  · rintro ⟨hM,hnot⟩
    by_contra hn
    exact hnot ⟨hsub hM,hn⟩
  · intro h
    exact ⟨hZ h,fun hn => hn.2 h⟩

/-- Recover the actual cut from its shadow and right endpoint. -/
theorem shadow_reconstruct {T : Word k A → Prop} (H : StrongDistance T s)
    (hs : s < k) {x : Word k A} {m : ShadowMark k} (hm : m ∈ shadowMarks T x t) :
    shadowImage m ∪ (agrees x (rightEndpoint T x m.1))ᶜ = m.1 := by
  classical
  obtain ⟨hI,hZ,ht⟩ := mark_mem.mp hm
  obtain ⟨hv,hvI⟩ := rightEndpoint_spec hI
  have heq := mandatory_eq H hs (mem_survivingCuts.mp hI).1 hv hvI
  rw [← heq]
  ext i
  simp only [shadowImage,mem_union,mem_sdiff]
  constructor
  · rintro (h|h)
    · exact h.1
    · exact mandatory_subset h
  · intro h
    by_cases hz : i ∈ m.2
    · exact Or.inr (hZ hz)
    · exact Or.inl ⟨h,hz⟩

/-- The candidate list for the image Y, which contains every actual right endpoint
of that fiber. Words have exactly t mismatches with x outside Y. -/
def shadowRightList [Fintype A] (T : Word k A → Prop) (x : Word k A)
    (t : ℕ) (Y : Finset P) : Finset (Word k A) :=
  univ.filter fun v => T v ∧ ((agrees x v)ᶜ \ Y).card = t

@[simp] theorem mem_shadowRightList [Fintype A] {T : Word k A → Prop}
    {x v : Word k A} {Y : Finset P} :
    v ∈ shadowRightList T x t Y ↔ T v ∧ ((agrees x v)ᶜ \ Y).card = t := by
  classical
  simp [shadowRightList]

/-- Distinct candidates carry at least D-2t disagreements on Y itself.
This applies to the explicit finite candidate list, not an assumed abstract code. -/
theorem shadowRightList_distance [Fintype A] {T : Word k A → Prop}
    (H : StrongDistance T s) {x u v : Word k A} {Y : Finset P}
    (hu : u ∈ shadowRightList T x t Y) (hv : v ∈ shadowRightList T x t Y)
    (hne : u ≠ v) : 2*k-s-2*t ≤ (Y \ agrees u v).card := by
  classical
  obtain ⟨hu,htu⟩ := mem_shadowRightList.mp hu
  obtain ⟨hv,htv⟩ := mem_shadowRightList.mp hv
  have hsub : (agrees u v)ᶜ \ Y ⊆
      ((agrees x u)ᶜ \ Y) ∪ ((agrees x v)ᶜ \ Y) := by
    intro i hi
    simp only [mem_union,mem_sdiff,mem_compl,agrees_mem] at hi ⊢
    by_cases he : x i = u i
    · exact Or.inr ⟨fun he' => hi.1 (he.symm.trans he'),hi.2⟩
    · exact Or.inl ⟨he,hi.2⟩
  have ho : ((agrees u v)ᶜ \ Y).card ≤ 2*t := by
    calc
      _ ≤ _ := card_le_card hsub
      _ ≤ _ := card_union_le _ _
      _ = _ := by omega
  have hcnt := H u v hu hv hne
  have hc := card_sdiff_add_card_inter (agrees u v)ᶜ Y
  have heq : Y \ agrees u v = (agrees u v)ᶜ ∩ Y := by
    ext i; simp only [mem_sdiff,mem_inter,mem_compl]; tauto
  rw [heq]
  rw [card_compl,Fintype.card_fin] at hc
  omega

/-- Every actual mark in the fixed-image fiber has a list element as its
right endpoint, and the list element uniquely determines the mark. -/
theorem shadow_fiber_card_bound [Fintype A] {T : Word k A → Prop}
    (H : StrongDistance T s) (hs : s < k) (x : Word k A) (t : ℕ) (Y : Finset P) :
    ((shadowMarks T x t).filter (fun m => shadowImage m = Y)).card ≤
      (shadowRightList T x t Y).card := by
  classical
  apply card_le_card_of_injOn (fun m : ShadowMark k => rightEndpoint T x m.1)
  · intro m hm
    obtain ⟨hm,hY⟩ := mem_filter.mp hm
    have ht := (mark_mem.mp hm).2.2
    refine mem_shadowRightList.mpr ⟨(rightEndpoint_spec (mark_mem.mp hm).1).1,?_⟩
    rw [← hY,shadow_mismatches H hs hm,ht]
  · intro m hm n hn he
    change rightEndpoint T x m.1 = rightEndpoint T x n.1 at he
    obtain ⟨hm,hMY⟩ := mem_filter.mp hm
    obtain ⟨hn,hNY⟩ := mem_filter.mp hn
    have hI : m.1 = n.1 := by
      rw [← shadow_reconstruct H hs hm, ← shadow_reconstruct H hs hn,hMY,hNY,he]
    have hZ : m.2 = n.2 := by
      rw [← shadow_mismatches H hs hm, ← shadow_mismatches H hs hn,hMY,hNY,he]
    cases m; cases n
    cases hI; cases hZ; rfl

theorem shadowMarks_card {T : Word k A → Prop} (x : Word k A) (t : ℕ) :
    (shadowMarks T x t).card =
       ∑ I ∈ survivingCuts T x, (mandatory T x I).card.choose t := by
  classical
  simp [shadowMarks, card_sigma, card_powersetCard]

/-- The original unrestricted-alphabet injective shadow for all t with s+t<k.
No alphabet finiteness is required. -/
theorem shadow_multiple_inj {T : Word k A → Prop} (H : StrongDistance T s)
    (hs : s+t < k) (x : Word k A) :
    (shadowMarks T x t).card ≤ (2*k).choose (k-t) := by
  classical
  have hb : s < k := by omega
  have h : (shadowMarks T x t).card ≤ ((univ : Finset P).powersetCard (k-t)).card := by
    apply card_le_card_of_injOn shadowImage
    · exact fun m hm => shadowImage_mem hm
    · intro m hm n hn he
      have hm' := (mark_mem.mp hm).1
      have hn' := (mark_mem.mp hn).1
      have hc := (mem_survivingCuts.mp hm').1
      have hd := (mem_survivingCuts.mp hn').1
      have hu := rightEndpoint_spec hm'
      have hv := rightEndpoint_spec hn'
      have hsub : shadowImage m ⊆ m.1 ∩ n.1 := by
        intro i hi
        exact mem_inter.mpr ⟨(mem_sdiff.mp hi).1,(mem_sdiff.mp (he ▸ hi)).1⟩
      have hl := card_le_card hsub
      have hY := (mem_powersetCard.mp (shadowImage_mem hm)).2
      have hcom : (m.1ᶜ ∩ n.1ᶜ).card = (m.1 ∩ n.1).card := by
        have hUC : (m.1 ∪ n.1).card ≤ 2*k := by simpa using card_le_card (subset_univ (m.1 ∪ n.1))
        have hun := card_union_add_card_inter m.1 n.1
        rw [← compl_union,card_compl,Fintype.card_fin]
        omega
      have hvw := agrees_of_endpoints H hu.1 hv.1 hu.2 hv.2 (by rw [hcom]; omega)
      have hI : m.1 = n.1 := by
        rw [← shadow_reconstruct H hb hm, ← shadow_reconstruct H hb hn,he,hvw]
      have hZ : m.2 = n.2 := by
        rw [← shadow_mismatches H hb hm, ← shadow_mismatches H hb hn,he,hvw]
      cases m; cases n
      cases hI; cases hZ; rfl
  simpa using h

theorem shadowMarks_card_of_listBound [Fintype A] {T : Word k A → Prop}
    (H : StrongDistance T s) (hs : s < k) (x : Word k A) (t L : ℕ)
    (hlist : ∀ Y : Finset P, Y.card = k-t → (shadowRightList T x t Y).card ≤ L) :
    (shadowMarks T x t).card ≤ (2*k).choose (k-t) * L := by
  classical
  let ys := (univ : Finset P).powersetCard (k-t)
  rw [card_eq_sum_card_fiberwise (t := ys) (f := shadowImage)
    (fun m hm => shadowImage_mem hm)]
  calc
    (∑ Y ∈ ys, ((shadowMarks T x t).filter (fun m => shadowImage m = Y)).card) ≤
      ∑ _Y ∈ ys, L := sum_le_sum (fun Y hY =>
        (shadow_fiber_card_bound H hs x t Y).trans (hlist Y (mem_powersetCard.mp hY).2))
    _ = _ := by simp [ys]

end
end OAGeneralCuts

#print axioms OAGeneralCuts.shadow_mismatches
#print axioms OAGeneralCuts.shadow_reconstruct
#print axioms OAGeneralCuts.shadowRightList_distance
#print axioms OAGeneralCuts.shadow_fiber_card_bound
#print axioms OAGeneralCuts.shadow_multiple_inj

#print axioms OAGeneralCuts.shadowMarks_card_of_listBound

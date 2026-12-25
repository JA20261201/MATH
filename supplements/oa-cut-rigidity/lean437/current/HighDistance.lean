import OAGeneralCuts
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Nat.Choose.Sum

namespace OAGeneralCuts
open Finset
universe u
variable {k s : ℕ} {A : Type u}
noncomputable def agrees (x w : Word k A) : Finset (Fin (2*k)) := by
  classical
  exact univ.filter fun i => x i = w i

def StrongDistance (T : Word k A → Prop) (s : ℕ) : Prop :=
  ∀ x y, T x → T y → x ≠ y → (agrees x y).card ≤ s

theorem agrees_mem (x w : Word k A) (i : Fin (2*k)) :
    i ∈ agrees x w ↔ x i = w i := by
  classical
  simp [agrees]

theorem third_endpoint {T : Word k A → Prop} (H : StrongDistance T s)
    {x w v u : Word k A} (hw : T w) (hv : T v) (hu : T u)
    (huw : u ≠ w) (huv : u ≠ v)
    (hcover : agrees x w ∪ agrees x v = univ) :
    (agrees x u).card ≤ 2*s := by
  classical
  have hsub : agrees x u ⊆ agrees u w ∪ agrees u v := by
    intro i hi
    have hi' := (agrees_mem _ _ _).mp hi
    have hc : i ∈ agrees x w ∪ agrees x v := by rw [hcover]; exact mem_univ _
    rcases mem_union.mp hc with h | h
    · exact mem_union_left _ ((agrees_mem _ _ _).mpr (hi'.symm.trans ((agrees_mem _ _ _).mp h)))
    · exact mem_union_right _ ((agrees_mem _ _ _).mpr (hi'.symm.trans ((agrees_mem _ _ _).mp h)))
  calc
    (agrees x u).card ≤ (agrees u w ∪ agrees u v).card := card_le_card hsub
    _ ≤ (agrees u w).card + (agrees u v).card := card_union_le _ _
    _ ≤ 2*s := by have h1 := H u w hu hw huw; have h2 := H u v hu hv huv; omega

def Endpoint (x w : Word k A) (I : Finset (Fin (2*k))) : Prop :=
  ∀ i ∈ I, x i = w i

def Survives (T : Word k A → Prop) (x : Word k A) (I : Finset (Fin (2*k))) : Prop :=
  ∃ w v, T w ∧ T v ∧ Endpoint x w I ∧ Endpoint x v (univ \ I)

theorem endpoint_card {x w : Word k A} {I : Finset (Fin (2*k))}
    (h : Endpoint x w I) : I.card ≤ (agrees x w).card :=
  card_le_card fun i hi => (agrees_mem _ _ _).mpr (h i hi)

theorem only_two_endpoints {T : Word k A → Prop} (H : StrongDistance T s)
    (hs : 2*s < k) {x w v u : Word k A} (hw : T w) (hv : T v) (hu : T u)
    (hcover : agrees x w ∪ agrees x v = univ)
    {I : Finset (Fin (2*k))} (hI : I.card = k) (he : Endpoint x u I) :
    u = w ∨ u = v := by
  by_contra hn
  push Not at hn
  have hh := third_endpoint H hw hv hu hn.1 hn.2 hcover
  have hc := endpoint_card he
  omega

theorem only_two_orientations {T : Word k A → Prop} (H : StrongDistance T s)
    (hs : 2*s < k) {x w v : Word k A} (hx : ¬ T x) (hw : T w) (hv : T v)
    (hcover : agrees x w ∪ agrees x v = univ)
    {I : Finset (Fin (2*k))} (hI : I.card = k) (he : Survives T x I) :
    (Endpoint x w I ∧ Endpoint x v (univ \ I)) ∨
      (Endpoint x v I ∧ Endpoint x w (univ \ I)) := by
  classical
  obtain ⟨a,b,ha,hb,hIa,hIb⟩ := he
  have hJ : (univ \ I).card = k := by
    rw [card_sdiff_of_subset (subset_univ I), hI]; simp; omega
  have hne : a ≠ b := by
    intro hab
    subst b
    have hxa : x = a := by
      funext i
      by_cases hi : i ∈ I
      · exact hIa i hi
      · exact hIb i (by simp [hi])
    exact hx (hxa.symm ▸ ha)
  rcases only_two_endpoints H hs hw hv ha hcover hI hIa with h | h <;>
    rcases only_two_endpoints H hs hw hv hb hcover hJ hIb with e | e
  · exact (hne (h.trans e.symm)).elim
  · exact Or.inl ⟨h ▸ hIa, e ▸ hIb⟩
  · exact Or.inr ⟨h ▸ hIa, e ▸ hIb⟩
  · exact (hne (h.trans e.symm)).elim

theorem orientation_bijection {x w v : Word k A}
    {I : Finset (Fin (2*k))}
    (hcover : agrees x w ∪ agrees x v = univ) :
    (Endpoint x w I ∧ Endpoint x v (univ \ I)) ↔
    agrees x w \ agrees x v ⊆ I ∧ I ⊆ agrees x w := by
  classical
  constructor
  · rintro ⟨h1,h2⟩
    constructor
    · intro i hi
      rw [mem_sdiff] at hi
      by_contra hh
      exact hi.2 ((agrees_mem _ _ _).mpr (h2 i (by simp [hh])))
    · exact fun i hi => (agrees_mem _ _ _).mpr (h1 i hi)
  · rintro ⟨h1,h2⟩
    constructor
    · exact fun i hi => (agrees_mem _ _ _).mp (h2 hi)
    · intro i hi
      have hi' : i ∉ I := by simpa using hi
      have hc : i ∈ agrees x w ∪ agrees x v := by rw [hcover]; simp
      rcases mem_union.mp hc with h | h
      · by_contra hh
        exact hi' (h1 (mem_sdiff.mpr ⟨h, fun h' => hh ((agrees_mem _ _ _).mp h')⟩))
      · exact (agrees_mem _ _ _).mp h


noncomputable section
local instance (p : Prop) : Decidable p := Classical.propDecidable p

theorem orientation_count_bound {T : Word k A → Prop} (H : StrongDistance T s)
    {x w v : Word k A} (hw : T w) (hv : T v) (hne : w ≠ v)
    (hcover : agrees x w ∪ agrees x v = univ) :
    (((univ : Finset (Fin (2*k))).powersetCard k).filter
       (fun I => Endpoint x w I ∧ Endpoint x v (univ \ I))).card ≤
       s.choose (s/2) := by
  classical
  let W := agrees x w
  let V := agrees x v
  let F := W \ V
  have hFW : F ⊆ W := sdiff_subset
  have hd : (W ∩ V).card ≤ s := by
    apply le_trans (card_le_card ?_) (H w v hw hv hne)
    intro i hi
    rcases mem_inter.mp hi with ⟨hiw,hiv⟩
    exact (agrees_mem _ _ _).mpr (((agrees_mem _ _ _).mp hiw).symm.trans ((agrees_mem _ _ _).mp hiv))
  have hdiff : W.card - F.card = (W ∩ V).card := by
    have he := card_sdiff_add_card_inter W V
    dsimp [F]
    omega
  have heq :
      ((univ : Finset (Fin (2*k))).powersetCard k).filter
         (fun I => Endpoint x w I ∧ Endpoint x v (univ \ I)) =
       (W.powersetCard k).filter (F ⊆ ·) := by
    ext I
    simp only [mem_filter, mem_powersetCard, subset_univ, true_and]
    rw [orientation_bijection hcover]
    tauto
  rw [heq]
  by_cases hc : F.card ≤ k
  · rw [card_filter_powersetCard_subset F W k hFW hc, hdiff]
    exact (Nat.choose_le_choose _ hd).trans (Nat.choose_le_middle _ _)
  · have hz : (W.powersetCard k).filter (F ⊆ ·) = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro I hi
      have hh := mem_filter.mp hi
      have hcard := (mem_powersetCard.mp hh.1).2
      have hf := card_le_card hh.2
      omega
    rw [hz, card_empty]
    exact Nat.zero_le _


theorem surviving_count_bound {T : Word k A → Prop} (H : StrongDistance T s)
    (hs : 2*s < k) {x : Word k A} (hx : ¬ T x) :
    (((univ : Finset (Fin (2*k))).powersetCard k).filter
       (Survives T x)).card ≤ 2 * s.choose (s/2) := by
  classical
  let cuts := (univ : Finset (Fin (2*k))).powersetCard k
  let C := cuts.filter (Survives T x)
  by_cases hn : C.Nonempty
  · obtain ⟨I,hI⟩ := hn
    have hsurv := mem_filter.mp hI
    obtain ⟨w,v,hw,hv,hew,hev⟩ := hsurv.2
    have hcover : agrees x w ∪ agrees x v = univ := by
      ext i
      simp only [mem_union, mem_univ, iff_true]
      by_cases hi : i ∈ I
      · exact Or.inl ((agrees_mem _ _ _).mpr (hew i hi))
      · exact Or.inr ((agrees_mem _ _ _).mpr (hev i (by simp [hi])))
    have hne : w ≠ v := by
      intro he
      subst v
      have hxe : x = w := by
        funext i
        by_cases hi : i ∈ I
        · exact hew i hi
        · exact hev i (by simp [hi])
      exact hx (hxe.symm ▸ hw)
    let C1 := cuts.filter fun I => Endpoint x w I ∧ Endpoint x v (univ \ I)
    let C2 := cuts.filter fun I => Endpoint x v I ∧ Endpoint x w (univ \ I)
    have hsub : C ⊆ C1 ∪ C2 := by
      intro J hJ
      have h := mem_filter.mp hJ
      have hcard := (mem_powersetCard.mp h.1).2
      rcases only_two_orientations H hs hx hw hv hcover hcard h.2 with h1 | h2
      · exact mem_union_left _ (mem_filter.mpr ⟨h.1,h1⟩)
      · exact mem_union_right _ (mem_filter.mpr ⟨h.1,h2⟩)
    change C.card ≤ _
    calc
      C.card ≤ (C1 ∪ C2).card := card_le_card hsub
      _ ≤ C1.card + C2.card := card_union_le _ _
      _ ≤ 2 * s.choose (s/2) := by
        have h1 := orientation_count_bound H hw hv hne hcover
        have h2 := orientation_count_bound H hv hw hne.symm (by rwa [union_comm])
        change C1.card ≤ _ at h1
        change C2.card ≤ _ at h2
        omega
  · have he : C = ∅ := not_nonempty_iff_eq_empty.mp hn
    change C.card ≤ _
    rw [he,card_empty]
    exact Nat.zero_le _
end
end OAGeneralCuts

#print axioms OAGeneralCuts.surviving_count_bound

import HighDistanceAveraging
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma

/-! The one-deletion shadow-pack for high-distance code tensors.
The image consists of (k-1)-sets obtained by deleting a site where
the complementary/right codeword disagrees with the off-word.
This version treats every s < k-1, not only 2*s < k. -/
namespace OAGeneralCuts
open Finset
universe u
variable {k s : ℕ} {A : Type u}
local notation "P" => Fin (2*k)
noncomputable section
local instance (p : Prop) : Decidable p := Classical.propDecidable p

def survivingCuts (T : Word k A → Prop) (x : Word k A) :
    Finset (Finset P) :=
  (univ.powersetCard k).filter (Survives T x)

@[simp] theorem mem_survivingCuts {T : Word k A → Prop} {x : Word k A}
    {I : Finset P} :
    I ∈ survivingCuts T x ↔ I.card = k ∧ Survives T x I := by
  classical
  simp [survivingCuts]

def mandatory (T : Word k A → Prop) (x : Word k A)
    (I : Finset P) : Finset P :=
    univ.filter fun i => ∃ v, T v ∧ Endpoint x v Iᶜ ∧ x i ≠ v i

theorem agrees_of_endpoints {T : Word k A → Prop} (H : StrongDistance T s)
    {x v w : Word k A} (hv : T v) (hw : T w)
    {I J : Finset P} (hvI : Endpoint x v I) (hwJ : Endpoint x w J)
    (hcard : s < (I ∩ J).card) : v = w := by
  by_contra hne
  have hsub : I ∩ J ⊆ agrees v w := by
    intro i hi
    obtain ⟨hiI,hiJ⟩ := mem_inter.mp hi
    exact (agrees_mem v w i).mpr ((hvI i hiI).symm.trans (hwJ i hiJ))
  have hle := card_le_card hsub
  have hh := H v w hv hw hne
  omega

theorem compl_card_balanced (I : Finset P) (hI : I.card = k) :
    (Iᶜ).card = k := by rw [card_compl,hI]; simp; omega

theorem compl_mem_survivingCuts {T : Word k A → Prop} {x : Word k A}
    {I : Finset P} (hI : I ∈ survivingCuts T x) :
    Iᶜ ∈ survivingCuts T x := by
  obtain ⟨hc,u,v,hu,hv,huI,hvI⟩ := mem_survivingCuts.mp hI
  refine mem_survivingCuts.mpr ⟨compl_card_balanced I hc,v,u,hv,hu,?_,?_⟩
  · simpa only [compl_eq_univ_sdiff] using hvI
  · simpa only [← compl_eq_univ_sdiff,compl_compl] using huI

theorem mandatory_eq {T : Word k A → Prop} (H : StrongDistance T s)
    (hs : s < k) {x v : Word k A} {I : Finset P} (hI : I.card = k)
    (hv : T v) (hvI : Endpoint x v Iᶜ) :
    mandatory T x I = (agrees x v)ᶜ := by
  classical
  ext i
  simp only [mandatory,mem_filter,mem_univ,true_and,mem_compl,agrees_mem]
  constructor
  · rintro ⟨w,hw,hwI,hne⟩
    have he : w = v := agrees_of_endpoints H hw hv hwI hvI (by
      rw [inter_self,compl_card_balanced I hI]; exact hs)
    simpa only [he] using hne
  · intro hne
    exact ⟨v,hv,hvI,hne⟩

theorem mandatory_subset {T : Word k A → Prop} {x : Word k A} {I : Finset P} :
    mandatory T x I ⊆ I := by
  classical
  intro i hi
  obtain ⟨v,_hv,hvI,hne⟩ := (mem_filter.mp hi).2
  by_contra h
  exact hne (hvI i (mem_compl.mpr h))

theorem mandatory_pair_card {T : Word k A → Prop} (H : StrongDistance T s)
    (hs : s < k) {x : Word k A} (hx : ¬T x)
    {I : Finset P} (hI : I ∈ survivingCuts T x) :
    2*k-s ≤ (mandatory T x I).card + (mandatory T x Iᶜ).card := by
  classical
  obtain ⟨hc,u,v,hu,hv,huI,hvI'⟩ := mem_survivingCuts.mp hI
  have hvI : Endpoint x v Iᶜ := by simpa only [compl_eq_univ_sdiff] using hvI'
  have huc : Endpoint x u ((Iᶜ)ᶜ) := by simpa only [compl_compl] using huI
  have hne : u ≠ v := by
    rintro rfl
    have hxu : x = u := by
      funext i
      by_cases hi : i ∈ I
      · exact huI i hi
      · exact hvI i (mem_compl.mpr hi)
    exact hx (hxu.symm ▸ hu)
  rw [mandatory_eq H hs hc hv hvI, mandatory_eq H hs (compl_card_balanced I hc) hu huc]
  have hsub : (agrees u v)ᶜ ⊆ (agrees x v)ᶜ ∪ (agrees x u)ᶜ := by
    intro i hi
    simp only [mem_compl,agrees_mem,mem_union] at hi ⊢
    by_contra! hn
    exact hi (hn.2.symm.trans hn.1)
  have hcount := H u v hu hv hne
  calc
    2*k-s ≤ ((agrees u v)ᶜ).card := by
      rw [card_compl]; simp only [Fintype.card_fin]; omega
    _ ≤ ((agrees x v)ᶜ ∪ (agrees x u)ᶜ).card := card_le_card hsub
    _ ≤ _ := card_union_le _ _

theorem shadow_sum_bound {T : Word k A → Prop} (H : StrongDistance T s)
    (hs : s+1 < k) (x : Word k A) :
    (∑ I ∈ survivingCuts T x, (mandatory T x I).card) ≤ (2*k).choose (k-1) := by
  classical
  let S := survivingCuts T x
  let marks := S.sigma (mandatory T x)
  let shadow := (univ : Finset P).powersetCard (k-1)
  have hcard : marks.card ≤ shadow.card := by
    apply card_le_card_of_injOn (fun z : Sigma (fun _ : Finset P => P) => z.1.erase z.2)
    · intro a ha
      obtain ⟨hS,hm⟩ := mem_sigma.mp ha
      refine mem_powersetCard.mpr ⟨subset_univ _,?_⟩
      rw [card_erase_of_mem (mandatory_subset hm), (mem_survivingCuts.mp hS).1]
    · rintro ⟨I,i⟩ ha ⟨J,j⟩ hb he
      change I.erase i = J.erase j at he
      obtain ⟨hS,hmI⟩ := mem_sigma.mp ha
      obtain ⟨hJ,hmJ⟩ := mem_sigma.mp hb
      obtain ⟨hc,u,v,hu,hv,huI,hvI'⟩ := mem_survivingCuts.mp hS
      obtain ⟨hd,w,z,hw,hz,hwJ,hzJ'⟩ := mem_survivingCuts.mp hJ
      change I.card = k at hc
      change J.card = k at hd
      have hvi : Endpoint x v Iᶜ := by simpa only [compl_eq_univ_sdiff] using hvI'
      have hzj : Endpoint x z Jᶜ := by simpa only [compl_eq_univ_sdiff] using hzJ'
      have hi : i ∈ I := mandatory_subset hmI
      have hj : j ∈ J := mandatory_subset hmJ
      have hy : (I.erase i).card = k-1 := by rw [card_erase_of_mem hi,hc]
      have hsub : I.erase i ⊆ I ∩ J := by
        intro a ha
        exact mem_inter.mpr ⟨erase_subset i I ha, erase_subset j J (he ▸ ha)⟩
      have hl := card_le_card hsub
      have hcom : (Iᶜ ∩ Jᶜ).card = (I ∩ J).card := by
        have hUC : (I ∪ J).card ≤ 2*k := by simpa using card_le_card (subset_univ (I ∪ J))
        have hun := card_union_add_card_inter I J
        rw [← compl_union, card_compl, Fintype.card_fin]
        omega
      have hvz : v = z := agrees_of_endpoints H hv hz hvi hzj (by rw [hcom]; omega)
      have him : x i ≠ v i := by
        rw [mandatory_eq H (by omega) hc hv hvi] at hmI
        simpa only [mem_compl,agrees_mem] using hmI
      have hiJ : i ∈ J := by
        by_contra hnot
        exact him (hvz ▸ hzj i (mem_compl.mpr hnot))
      have hij : i = j := by
        by_contra hne
        have hmem : i ∈ J.erase j := mem_erase.mpr ⟨hne,hiJ⟩
        have hbad : i ∈ I.erase i := he.symm ▸ hmem
        exact (mem_erase.mp hbad).1 rfl
      subst j
      have hIJ : I = J := by
        calc
          I = insert i (I.erase i) := (insert_erase hi).symm
          _ = insert i (J.erase i) := congrArg (insert i) he
          _ = J := insert_erase hj
      subst J
      rfl
  rw [show marks.card = ∑ I ∈ S, (mandatory T x I).card from card_sigma _ _,
    show shadow.card = (2*k).choose (k-1) by simp [shadow]] at hcard
  exact hcard

/-- Double-counting the two orientations of surviving balanced cuts. -/
theorem surviving_count_shadow_one {T : Word k A → Prop} (H : StrongDistance T s)
    (hs : s+1 < k) {x : Word k A} (hx : ¬T x) :
    (2*k-s) * (survivingCuts T x).card ≤ 2*(2*k).choose (k-1) := by
  classical
  let S := survivingCuts T x
  let f := fun I : Finset P => (mandatory T x I).card
  have he : (∑ I ∈ S, f Iᶜ) = ∑ I ∈ S, f I := by
    apply sum_nbij (fun I => Iᶜ)
    · exact fun _ h => compl_mem_survivingCuts h
    · intro I _ J _ h
      simpa only [compl_compl] using congrArg (fun K : Finset P => Kᶜ) h
    · intro J hJ
      exact ⟨Jᶜ,compl_mem_survivingCuts hJ,compl_compl J⟩
    · intros; rfl
  have hsums : (∑ I ∈ S, f I) ≤ (2*k).choose (k-1) :=
    shadow_sum_bound H hs x
  calc
    (2*k-s) * S.card = ∑ _I ∈ S, (2*k-s) := by simp [Nat.mul_comm]
    _ ≤ ∑ I ∈ S, (f I + f Iᶜ) := sum_le_sum (fun I hI =>
      mandatory_pair_card H (by omega) hx hI)
    _ = 2*(∑ I ∈ S, f I) := by rw [sum_add_distrib,he]; omega
    _ ≤ _ := Nat.mul_le_mul_left _ hsums


end
end OAGeneralCuts

#print axioms OAGeneralCuts.surviving_count_shadow_one

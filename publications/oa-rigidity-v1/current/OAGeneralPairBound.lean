import OAGeneralCuts
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Nat.Choose.Basic

namespace OAGeneralCuts

universe u
open Finset

/-- Oriented half-cuts with codeword joins; choosing x on S corresponds to
choosing y on the complementary cut, so unordered cuts with a join are
bounded by the size of this oriented family. -/
noncomputable def orientedJoins {k : ℕ} {A : Type u} (T : Word k A → Prop)
    (x y : Word k A) : Finset (Finset (Fin (2*k))) := by
  classical
  exact (univ.powersetCard k).filter (fun S => T (mix S true x y))

@[simp] theorem mem_orientedJoins {k : ℕ} {A : Type u} {T : Word k A → Prop}
    {x y : Word k A} {S : Finset (Fin (2*k))} :
    S ∈ orientedJoins T x y ↔ S.card = k ∧ T (mix S true x y) := by
  classical
  simp [orientedJoins]

/-- Every family of k-subsets containing one fixed a and omitting a
different fixed b has size at most (2k-2 choose k-1). -/
theorem count_fixed_two {k : ℕ} {F : Finset (Finset (Fin (2*k)))}
    {a b : Fin (2*k)} (hab : a ≠ b)
    (H : ∀ S ∈ F, S.card = k ∧ a ∈ S ∧ b ∉ S) :
    F.card ≤ (2*k-2).choose (k-1) := by
  classical
  let V : Finset (Fin (2*k)) := univ \ {a,b}
  have hV : V.card = 2*k-2 := by
    dsimp [V]
    rw [card_sdiff_of_subset (subset_univ _)]
    simp [hab]
  rw [← hV, ← card_powersetCard]
  apply card_le_card_of_injOn (fun S => S.erase a)
  · intro S hS
    obtain ⟨hn,ha,hb⟩ := H S hS
    apply mem_powersetCard.mpr
    constructor
    · intro i hi
      have hia : i ≠ a := (mem_erase.mp hi).1
      have hib : i ≠ b := by
        intro e
        subst i
        exact hb (mem_erase.mp hi).2
      simp [V, hia, hib]
    · simp [card_erase_of_mem ha,hn]
  · intro S hS R hR he
    have hsA := (H S hS).2.1
    have hrA := (H R hR).2.1
    calc
      S = insert a (S.erase a) := (insert_erase hsA).symm
      _ = insert a (R.erase a) := congrArg (insert a) he
      _ = R := insert_erase hrA

/-- If at least k coordinates agree and both original cells are off
support, all codeword joins are equal. A single fixed inclusion and
a single fixed exclusion then bound the oriented family. -/
theorem oriented_bound_many_agreements {k : ℕ} {A : Type u}
    {T : Word k A → Prop} (D : ProjectionInjective T) {x y : Word k A}
    (hx : ¬ T x) (hy : ¬ T y)
    {K : Finset (Fin (2*k))} (hK : K.card = k) (hagree : ∀ i ∈ K, x i = y i) :
    (orientedJoins T x y).card ≤ (2*k-2).choose (k-1) := by
  classical
  let F := orientedJoins T x y
  by_cases hn : F.Nonempty
  · obtain ⟨S,hS⟩ := hn
    obtain ⟨_,hw⟩ := mem_orientedJoins.mp hS
    have hA : ∃ a ∈ S, x a ≠ y a := by
      by_contra! H
      have he : mix S true x y = y := by
        funext i
        by_cases hi : i ∈ S <;> simp [mix, hi, H i]
      exact hy (he ▸ hw)
    have hB : ∃ b ∉ S, x b ≠ y b := by
      by_contra! H
      have he : mix S true x y = x := by
        funext i
        by_cases hi : i ∈ S <;> simp [mix, hi, H i]
      exact hx (he ▸ hw)
    obtain ⟨a,ha,hneA⟩ := hA
    obtain ⟨b,hb,hneB⟩ := hB
    have hab : a ≠ b := by intro e; exact hb (e ▸ ha)
    apply count_fixed_two hab
    intro R hR
    obtain ⟨hnR,hz⟩ := mem_orientedJoins.mp hR
    have he : mix S true x y = mix R true x y := by
      apply D hw hz K hK
      intro i hi
      simp [mix, hagree i hi]
    refine ⟨hnR,?_,?_⟩
    · by_contra H
      exact hneA (by simpa [mix,ha,H] using congrFun he a)
    · intro H
      exact hneB (by simpa [mix,hb,H] using (congrFun he b).symm)
  · have he : F = ∅ := not_nonempty_iff_eq_empty.mp hn
    change F.card ≤ _
    rw [he,card_empty]
    exact Nat.zero_le _

/-- If k selected coordinates differ between x and y, the oriented family
injects into the subsets of the remaining k coordinates. -/
theorem oriented_bound_many_differences {k : ℕ} {A : Type u}
    {T : Word k A → Prop} (D : ProjectionInjective T) {x y : Word k A}
    {E : Finset (Fin (2*k))} (hE : E.card = k) (hdiff : ∀ i ∈ E, x i ≠ y i) :
    (orientedJoins T x y).card ≤ 2^k := by
  classical
  let K : Finset (Fin (2*k)) := univ \ E
  have hK : K.card = k := by
    dsimp [K]
    rw [card_sdiff_of_subset (subset_univ _),hE]
    simp
    omega
  have hpow : K.powerset.card = 2^k := by rw [card_powerset,hK]
  rw [← hpow]
  apply card_le_card_of_injOn (fun S => S \ E)
  · intro S _
    apply mem_powerset.mpr
    intro i hi
    simp [K, (mem_sdiff.mp hi).2]
  · intro S hS R hR he
    obtain ⟨_,hS'⟩ := mem_orientedJoins.mp hS
    obtain ⟨_,hR'⟩ := mem_orientedJoins.mp hR
    have same : ∀ i ∉ E, (i ∈ S ↔ i ∈ R) := by
      intro i hi
      have h := congrArg (fun U : Finset (Fin (2*k)) => i ∈ U) he
      simpa [hi] using h
    have wordEq : mix S true x y = mix R true x y := by
      apply D hS' hR' K hK
      intro i hi
      have hh : i ∉ E := (mem_sdiff.mp hi).2
      by_cases h : i ∈ S
      · simp [mix,h,(same i hh).mp h]
      · simp [mix,h,(same i hh).not.mp h]
    ext i
    by_cases hi : i ∈ E
    · have hn := hdiff i hi
      have hv := congrFun wordEq i
      by_cases hs : i ∈ S <;> by_cases hr : i ∈ R <;> simp [mix,hs,hr] at *
      · exact hn hv
      · exact hn hv.symm
    · exact same i hi

private theorem pow_le_choose_aux (n : ℕ) (hn : 3 ≤ n) :
    2^(n+1) ≤ (2*n).choose n := by
  induction n with
  | zero => omega
  | succ n ih =>
    by_cases h : 3 ≤ n
    · have h1 := ih h
      have h2 : (2*n).choose n ≤ (2*n+1).choose n :=
        Nat.choose_le_choose n (by omega)
      have h3 : (2*n).choose n ≤ (2*n+1).choose (n+1) := by
        rw [Nat.choose_succ_succ]
        omega
      rw [show 2*(n+1) = (2*n+1)+1 by omega, Nat.choose_succ_succ, pow_succ]
      simp only [Nat.succ_eq_add_one] at *
      omega
    · have he : n = 2 := by omega
      subst n
      decide

theorem oriented_bound_k_ge_four {k : ℕ} {A : Type u} {T : Word k A → Prop}
    (hk : 4 ≤ k) (D : ProjectionInjective T) {x y : Word k A}
    (hx : ¬ T x) (hy : ¬ T y) :
    (orientedJoins T x y).card ≤ (2*k-2).choose (k-1) := by
  classical
  let E : Finset (Fin (2*k)) := univ.filter (fun i => x i ≠ y i)
  by_cases h : k ≤ E.card
  · obtain ⟨F,hFE,hF⟩ := exists_subset_card_eq h
    have hm : ∀ i ∈ F, x i ≠ y i := by
      intro i hi
      simpa [E] using hFE hi
    have hf := oriented_bound_many_differences D hF hm
    have hp := pow_le_choose_aux (k-1) (by omega)
    rw [show k-1+1 = k by omega,show 2*(k-1)=2*k-2 by omega] at hp
    exact hf.trans hp
  · let G : Finset (Fin (2*k)) := univ \ E
    have hG : k ≤ G.card := by
      dsimp [G]
      rw [card_sdiff_of_subset (subset_univ _)]
      simp
      omega
    obtain ⟨K,hKG,hK⟩ := exists_subset_card_eq hG
    have hg : ∀ i ∈ K, x i = y i := by
      intro i hi
      have hh := (mem_sdiff.mp (hKG hi)).2
      simpa [E] using hh
    exact oriented_bound_many_agreements D hx hy hK hg

end OAGeneralCuts

#print axioms OAGeneralCuts.oriented_bound_many_agreements
#print axioms OAGeneralCuts.oriented_bound_many_differences
#print axioms OAGeneralCuts.oriented_bound_k_ge_four

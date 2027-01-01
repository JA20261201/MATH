import Std

/-!
Numerical certificate theorem, conditional on the actual spectral pattern
table and existence of good places of every mandatory pattern. No arithmetic
realization of the characters, Hodge theory or crystalline comparison is
formalized here.
-/
namespace Certificates

-- Number identity pattern 0; singleton flip i is numbered i+1.
def mandatoryRank (h : Nat) (i : Nat) : Nat :=
  if i = 0 then 2 else h + 3*i + 2

theorem mandatoryRank_injective (h : Nat) :
    Function.Injective (mandatoryRank h) := by
  intro i j eq
  unfold mandatoryRank at eq
  split at eq <;> split at eq <;> omega

-- A finite list is a certificate when it leaves no common survivor.
def IsCertificate {Place : Type} (survives : Place → Nat → Prop)
    (places : List Place) : Prop :=
  ∀ d, ∃ p ∈ places, ¬ survives p d

-- The identity and singleton tables, and availability of the mandatory patterns.
-- Pattern is allowed to have extra values (all other splitting patterns).
theorem must_meet {Place : Type} (k h : Nat)
    (pattern : Place → Nat) (survives : Place → Nat → Prop)
    (survive_elsewhere : ∀ p i, i ≤ k → pattern p ≠ i →
      survives p (mandatoryRank h i))
    (places : List Place) (cert : IsCertificate survives places) :
    ∀ i, i ≤ k → i ∈ places.map pattern := by
  intro i hi
  obtain ⟨p, hp, hn⟩ := cert (mandatoryRank h i)
  have he : pattern p = i := by
    by_cases hne : pattern p = i
    · exact hne
    · exact False.elim (hn (survive_elsewhere p i hi hne))
  exact List.mem_map.mpr ⟨p, hp, he⟩

-- Distinct mandatory patterns consume distinct list slots, even if the
-- certificate contains duplicate places or nonmandatory patterns.
theorem range_covered_length (xs : List Nat) (n : Nat)
    (hc : ∀ i, i < n → i ∈ xs) : n ≤ xs.length := by
  induction n generalizing xs with
  | zero => omega
  | succ n ih =>
    have hn : n ∈ xs := hc n (by omega)
    have hrest : ∀ i, i < n → i ∈ xs.erase n := by
      intro i hi
      exact (List.mem_erase_of_ne (show i ≠ n by omega)).mpr (hc i (by omega))
    have hlen := ih (xs.erase n) hrest
    have hl : (xs.erase n).length = xs.length - 1 :=
      List.length_erase_of_mem hn
    have hpos : 0 < xs.length := List.length_pos_of_mem hn
    omega

theorem lower_bound {Place : Type} (k h : Nat)
    (pattern : Place → Nat) (survives : Place → Nat → Prop)
    (survive_elsewhere : ∀ p i, i ≤ k → pattern p ≠ i →
      survives p (mandatoryRank h i))
    (places : List Place) (cert : IsCertificate survives places) :
    k+1 ≤ places.length := by
  have hm := must_meet k h pattern survives survive_elsewhere places cert
  simpa using range_covered_length (places.map pattern) (k+1) (by
    intro i hi
    exact hm i (by omega))

theorem any_choice_certificate {Place : Type} (k h : Nat)
    (pattern : Place → Nat) (survives : Place → Nat → Prop)
    (identity_exact : ∀ p d, pattern p = 0 →
      (survives p d ↔ ∃ i, 0 < i ∧ i ≤ k ∧ d = mandatoryRank h i))
    (eliminates : ∀ p i, i ≤ k → pattern p = i →
      ¬ survives p (mandatoryRank h i))
    (places : List Place)
    (meet : ∀ i, i ≤ k → i ∈ places.map pattern) :
    IsCertificate survives places := by
  intro d
  obtain ⟨p, hp, hz⟩ := List.mem_map.mp (meet 0 (by omega))
  by_cases hs : survives p d
  · obtain ⟨i, _, hi, he⟩ := (identity_exact p d hz).mp hs
    obtain ⟨q, hq, hpat⟩ := List.mem_map.mp (meet i hi)
    exact ⟨q, hq, he ▸ eliminates q i hi hpat⟩
  · exact ⟨p, hp, hs⟩

theorem exact_minimum {Place : Type} (k h : Nat)
    (pattern : Place → Nat) (survives : Place → Nat → Prop)
    (survive_elsewhere : ∀ p i, i ≤ k → pattern p ≠ i →
      survives p (mandatoryRank h i))
    (identity_exact : ∀ p d, pattern p = 0 →
      (survives p d ↔ ∃ i, 0 < i ∧ i ≤ k ∧ d = mandatoryRank h i))
    (eliminates : ∀ p i, i ≤ k → pattern p = i →
      ¬ survives p (mandatoryRank h i))
    (goodPlace : Fin (k+1) → Place)
    (goodPattern : ∀ i, pattern (goodPlace i) = i.val) :
    (∀ places, IsCertificate survives places → k+1 ≤ places.length) ∧
    ∃ places, IsCertificate survives places ∧ places.length = k+1 := by
  constructor
  · exact lower_bound k h pattern survives survive_elsewhere
  · let places := List.ofFn goodPlace
    refine ⟨places, any_choice_certificate k h pattern survives identity_exact
      eliminates places ?_, by simp [places]⟩
    intro i hi
    let j : Fin (k+1) := ⟨i, by omega⟩
    exact List.mem_map.mpr ⟨goodPlace j, List.mem_ofFn.mpr ⟨j, rfl⟩, goodPattern j⟩

#print axioms mandatoryRank_injective
#print axioms must_meet
#print axioms range_covered_length
#print axioms lower_bound
#print axioms any_choice_certificate
#print axioms exact_minimum

-- Integer radix compression, for arbitrary digit list and base.
def radix (D : Int) : List Int → Int
  | [] => 0
  | u :: us => u + D * radix D us

theorem radix_zero (D : Int) (pos : 0 < D) (digits : List Int)
    (bounded : ∀ u ∈ digits, u.natAbs < D.natAbs)
    (zero : radix D digits = 0) : ∀ u ∈ digits, u = 0 := by
  induction digits with
  | nil => simp
  | cons a rest ih =>
    have ha : a.natAbs < D.natAbs := bounded a (by simp)
    have hd : D ∣ a := by
      refine ⟨-(radix D rest), ?_⟩
      simp only [radix] at zero
      rw [Int.mul_neg]
      omega
    have ha0 : a = 0 := by
      by_cases hz : a = 0
      · exact hz
      · have hp : 0 < a.natAbs := by omega
        have hle := Nat.le_of_dvd hp (Int.natAbs_dvd_natAbs.mpr hd)
        omega
    have ht : radix D rest = 0 := by
      simp only [radix, ha0, Int.zero_add] at zero
      exact (Int.mul_eq_zero.mp zero).resolve_left (by omega)
    have hrest := ih (fun u hu => bounded u (by simp [hu])) ht
    intro u hu
    simp only [List.mem_cons] at hu
    rcases hu with he | hr
    · exact he.trans ha0
    · exact hrest u hr

-- In a signed bag, the coefficient C_i is c_i^+ + c_i^-.
-- The Hadamard identity and bound in the paper imply sum C_i^2 ≤ 1.
-- This lemma formalizes the resulting exhaustive alternatives for C_i.
def energy (xs : List Int) : Nat :=
  (xs.map fun a => a.natAbs * a.natAbs).sum

theorem abs_of_small_energy (xs : List Int) (h : energy xs ≤ 1) :
    ∀ a ∈ xs, a.natAbs ≤ 1 := by
  induction xs with
  | nil => simp
  | cons b rest ih =>
    simp only [energy, List.map_cons, List.sum_cons] at h
    have hrest : energy rest ≤ 1 := by unfold energy; omega
    intro a ha
    simp only [List.mem_cons] at ha
    rcases ha with he | hr
    · subst a
      by_cases hb : b.natAbs ≤ 1
      · exact hb
      · have hm : 2 * b.natAbs ≤ b.natAbs * b.natAbs :=
          Nat.mul_le_mul_right _ (by omega)
        omega
    · exact ih hrest a hr

theorem count_nonzero_le_energy (xs : List Int) :
    (xs.filter fun a => a != 0).length ≤ energy xs := by
  induction xs with
  | nil => simp [energy]
  | cons a rest ih =>
    simp only [energy, List.map_cons, List.sum_cons, List.filter_cons]
    by_cases ha : a = 0
    · simp [ha, energy] at ih ⊢
      exact ih
    · have hp : 1 ≤ a.natAbs := by omega
      have hm : 1 ≤ a.natAbs * a.natAbs :=
        Nat.mul_le_mul hp hp
      simp [ha, energy] at ih ⊢
      omega

theorem at_most_one_active (xs : List Int) (h : energy xs ≤ 1) :
    (xs.filter fun a => a != 0).length ≤ 1 ∧
    ∀ a ∈ xs, a = -1 ∨ a = 0 ∨ a = 1 := by
  constructor
  · exact Nat.le_trans (count_nonzero_le_energy xs) h
  · intro a ha
    have hab := abs_of_small_energy xs h a ha
    omega

-- Rank spacing, excluding n_i from the singleton-flip list.
theorem singleton_exclusion (h k i : Nat) (hi : 0 < i) (_hik : i ≤ k)
    (d : Nat)
    (raw : d = 2 ∨ d = h + 3*i + 1 ∨
      ∃ j, 0 < j ∧ j ≤ k ∧ j ≠ i ∧
        (d = h + 3*j + 2 ∨ d = h + 3*j + 4)) :
    d ≠ mandatoryRank h i := by
  unfold mandatoryRank
  simp [show i ≠ 0 by omega]
  rcases raw with he | he | ⟨j, hj, hjk, hji, he | he⟩ <;> omega

#print axioms radix_zero
#print axioms abs_of_small_energy
#print axioms count_nonzero_le_energy
#print axioms at_most_one_active
#print axioms singleton_exclusion

-- The explicit table predicates from the signed-weight computation.
def identityRanks (k h d : Nat) : Prop :=
  ∃ i, 0 < i ∧ i ≤ k ∧ d = h + 3*i + 2

def singletonRanks (k h i d : Nat) : Prop :=
  d = 2 ∨ d = h + 3*i + 1 ∨
  ∃ j, 0 < j ∧ j ≤ k ∧ j ≠ i ∧
    (d = h + 3*j + 2 ∨ d = h + 3*j + 4)

-- Package only the geometric/numerical facts stated by the paper:
-- its exact identity and singleton spectral rank calculations, all other
-- sector survival witnesses, and one available place per mandatory sector.
-- Neither the mandatory-pattern conclusion nor any certificate-size bound
-- is an input.
theorem exact_minimum_from_tables {Place : Type} (k h : Nat)
    (pattern : Place → Nat) (survives : Place → Nat → Prop)
    (identity_table : ∀ p d, pattern p = 0 →
      (survives p d ↔ identityRanks k h d))
    (singleton_table : ∀ p i d, 0 < i → i ≤ k → pattern p = i →
      (survives p d ↔ singletonRanks k h i d))
    (other_sector : ∀ p i, k < pattern p → i ≤ k →
      survives p (mandatoryRank h i))
    (goodPlace : Fin (k+1) → Place)
    (goodPattern : ∀ i, pattern (goodPlace i) = i.val) :
    (∀ places, IsCertificate survives places → k+1 ≤ places.length) ∧
    ∃ places, IsCertificate survives places ∧ places.length = k+1 := by
  have hid : ∀ p d, pattern p = 0 →
      (survives p d ↔ ∃ i, 0 < i ∧ i ≤ k ∧ d = mandatoryRank h i) := by
    intro p d hp
    rw [identity_table p d hp]
    constructor
    · intro ⟨i, hi, hik, he⟩
      exact ⟨i, hi, hik, by simpa [mandatoryRank, show i ≠ 0 by omega] using he⟩
    · intro ⟨i, hi, hik, he⟩
      exact ⟨i, hi, hik, by simpa [mandatoryRank, show i ≠ 0 by omega] using he⟩
  refine exact_minimum k h pattern survives ?_ hid ?_ goodPlace goodPattern
  · intro p i hik hne
    by_cases hbig : k < pattern p
    · exact other_sector p i hbig hik
    · by_cases hz : pattern p = 0
      · have hi : 0 < i := by omega
        exact (hid p _ hz).mpr ⟨i, hi, hik, rfl⟩
      · apply (singleton_table p (pattern p) _ (by omega) (by omega) rfl).mpr
        by_cases hi0 : i = 0
        · left
          simp [mandatoryRank, hi0]
        · right; right
          exact ⟨i, by omega, hik, Ne.symm hne, Or.inl (by simp [mandatoryRank, hi0])⟩
  · intro p i hik hp hs
    by_cases hi0 : i = 0
    · have hzero : pattern p = 0 := hp.trans hi0
      obtain ⟨j, hj, _, he⟩ := (identity_table p _ hzero).mp hs
      simp [mandatoryRank, hi0] at he
      omega
    · have hr := (singleton_table p i _ (by omega) hik hp).mp hs
      exact singleton_exclusion h k i (by omega) hik _ hr rfl

#print axioms exact_minimum_from_tables
end Certificates

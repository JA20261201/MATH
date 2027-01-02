import Std

/-!
Finite interval consequences of the residual-pair hypotheses.
This file assumes the pair facts, not any algebraic realization theorem.
All subtraction on natural numbers is truncated at zero.
-/
namespace Delay

def peak {α : Type} (w : α → Nat) : List α → Nat
  | [] => 0
  | b :: bs => max (w b) (peak w bs)

theorem peak_le {α : Type} (w : α → Nat) (bs : List α) (h : Nat) :
    peak w bs ≤ h ↔ ∀ b ∈ bs, w b ≤ h := by
  induction bs with
  | nil => simp [peak]
  | cons b bs ih => simp [peak, Nat.max_le, ih]

theorem le_peak {α : Type} (w : α → Nat) {bs : List α} {b : α}
    (hb : b ∈ bs) : w b ≤ peak w bs :=
  (peak_le w bs _).mp (Nat.le_refl _) b hb

def atLevel (a : Nat) (b : Nat × Nat) : Nat :=
  if b.1 ≤ a ∧ a ≤ b.2 - 2 then b.2 - 1 - a else 0

def D (bs : List (Nat × Nat)) (a : Nat) : Nat := peak (atLevel a) bs

def worst (c : Nat) (bs : List (Nat × Nat)) : Nat :=
  peak (D bs) (List.range (c + 1))

structure Profile (c s : Nat) (bs : List (Nat × Nat)) : Prop where
  size : 3 ≤ s
  room : s ≤ c
  bounds : ∀ b ∈ bs, b.1 + s ≤ b.2 ∧ b.2 ≤ c
  low : ∀ b ∈ bs, b.1 = 0 → b.2 = s
  high : ∀ b ∈ bs, b.2 = c → b.1 = c - s
  spine : ∀ i, i ≤ c - s → (i, i + s) ∈ bs

variable {c s a h : Nat} {bs : List (Nat × Nat)}

theorem spine_le (p : Profile c s bs) (ha : a ≤ c - s) :
    s - 1 ≤ D bs a := by
  have e := le_peak (atLevel a) (p.spine a ha)
  have := p.size
  change s - 1 ≤ peak (atLevel a) bs
  simp only [atLevel] at e
  split at e <;> omega

theorem at_zero (p : Profile c s bs) : D bs 0 = s - 1 := by
  apply Nat.le_antisymm _ (spine_le p (Nat.zero_le _))
  apply (peak_le _ _ _).mpr
  intro b hb
  have := p.low b hb
  unfold atLevel
  split <;> omega

theorem at_tail (p : Profile c s bs) (ha : c - s ≤ a) :
    D bs a = c - 1 - a := by
  apply Nat.le_antisymm
  · apply (peak_le _ _ _).mpr
    intro b hb
    have := p.bounds b hb
    unfold atLevel
    split <;> omega
  · have last := p.spine (c - s) (Nat.le_refl _)
    rw [Nat.sub_add_cancel p.room] at last
    have e := le_peak (atLevel a) last
    change c - 1 - a ≤ peak (atLevel a) bs
    simp only [atLevel] at e
    split at e <;> omega

theorem interior (p : Profile c s bs) (ha : 1 ≤ a) (ht : a < c - s) :
    s - 1 ≤ D bs a ∧ D bs a ≤ c - 2 - a := by
  refine ⟨spine_le p (Nat.le_of_lt ht), ?_⟩
  apply (peak_le _ _ _).mpr
  intro b hb
  have := p.bounds b hb
  have edge := p.high b hb
  unfold atLevel
  split <;> omega

theorem uniform (p : Profile c s bs) (a : Nat) :
    D bs a ≤ max (s - 1) (c - 3) := by
  by_cases ht : c - s ≤ a
  · rw [at_tail p ht]
    omega
  by_cases hz : a = 0
  · rw [hz, at_zero p]
    omega
  have := interior p (a := a) (by omega) (by omega)
  omega

theorem le_worst (ha : a ≤ c) : D bs a ≤ worst c bs :=
  le_peak (D bs) (List.mem_range.mpr (Nat.lt_succ_of_le ha))

theorem worst_bounds (p : Profile c s bs) :
    s - 1 ≤ worst c bs ∧ worst c bs ≤ max (s - 1) (c - 3) := by
  constructor
  · rw [← at_zero p]
    exact le_worst (Nat.zero_le _)
  · exact (peak_le _ _ _).mpr fun a _ => uniform p a

theorem small (p : Profile c s bs) (hc : c ≤ s + 2) :
    worst c bs = s - 1 := by
  have := worst_bounds p
  omega

theorem wide (p : Profile c s bs) (hc : s + 2 ≤ c) (hw : (1, c - 1) ∈ bs) :
    D bs 1 = c - 3 ∧ worst c bs = c - 3 := by
  have e := le_peak (atLevel 1) hw
  have hi := uniform p 1
  have top := (worst_bounds p).2
  have lo := le_worst (bs := bs) (a := 1) (c := c) (by omega)
  have := p.size
  change atLevel 1 (1, c - 1) ≤ D bs 1 at e
  simp only [atLevel] at e
  split at e <;> omega

theorem capped (cap : ∀ b ∈ bs, b.2 ≤ b.1 + h + 1) (a : Nat) :
    D bs a ≤ h := by
  apply (peak_le _ _ _).mpr
  intro b hb
  have := cap b hb
  unfold atLevel
  split <;> omega

theorem witness (cap : ∀ b ∈ bs, b.2 ≤ b.1 + h + 1)
    (hw : (a, a + h + 1) ∈ bs) (ha : a ≤ c) :
    D bs a = h ∧ worst c bs = h := by
  have e := le_peak (atLevel a) hw
  have hi := capped cap a
  have top : worst c bs ≤ h := (peak_le _ _ _).mpr fun t _ => capped cap t
  have lo := le_worst (bs := bs) ha
  change atLevel a (a, a + h + 1) ≤ D bs a at e
  simp only [atLevel] at e
  split at e <;> omega

/-- Insert a single bar into a baseline profile consisting of length-s pairs.
This is an interval-list construction only. -/
theorem insert_bar (p : Profile c s bs) (base : ∀ b ∈ bs, b.2 = b.1 + s)
    (ha : 1 ≤ a) (ht : a < c - s) (lo : s - 1 ≤ h) (hi : h ≤ c - 2 - a) :
    Profile c s ((a, a + h + 1) :: bs) ∧
    D ((a, a + h + 1) :: bs) a = h ∧ worst c ((a, a + h + 1) :: bs) = h := by
  have := p.size
  constructor
  · refine ⟨p.size, p.room, ?_, ?_, ?_, ?_⟩
    · intro b hb
      rcases List.mem_cons.mp hb with rfl | hb
      · simp only
        omega
      · exact p.bounds b hb
    · intro b hb
      rcases List.mem_cons.mp hb with rfl | hb
      · simp only
        omega
      · exact p.low b hb
    · intro b hb
      rcases List.mem_cons.mp hb with rfl | hb
      · simp only
        omega
      · exact p.high b hb
    · exact fun i he => List.mem_cons_of_mem _ (p.spine i he)
  · apply witness _ (List.mem_cons_self) (by omega)
    intro b hb
    rcases List.mem_cons.mp hb with rfl | hb
    · exact Nat.le_refl _
    · have := base b hb
      omega

theorem wide_all (p : Profile c s bs) (hw : (1, c - 1) ∈ bs)
    (ha : 1 ≤ a) (ht : a < c - s) : D bs a = c - 2 - a := by
  apply Nat.le_antisymm (interior p ha ht).2
  have e := le_peak (atLevel a) hw
  have := p.size
  change atLevel a (1, c - 1) ≤ D bs a at e
  simp only [atLevel] at e
  split at e <;> omega

def baseline (c s : Nat) : List (Nat × Nat) :=
  (List.range (c - s + 1)).map (fun i => (i, i + s))

theorem base_spec (hs : 3 ≤ s) (hc : s ≤ c) :
    Profile c s (baseline c s) ∧ ∀ b ∈ baseline c s, b.2 = b.1 + s := by
  have members : ∀ b ∈ baseline c s, b.1 ≤ c - s ∧ b.2 = b.1 + s := by
    intro b hb
    obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hb
    exact ⟨Nat.le_of_lt_succ (List.mem_range.mp hi), rfl⟩
  refine ⟨⟨hs, hc, ?_, ?_, ?_, ?_⟩, fun b hb => (members b hb).2⟩
  · intro b hb
    have := members b hb
    omega
  · intro b hb
    have := members b hb
    omega
  · intro b hb
    have := members b hb
    omega
  · intro i hi
    exact List.mem_map.mpr ⟨i, List.mem_range.mpr (Nat.lt_succ_of_le hi), rfl⟩

/-- Every allowed interior delay is realized at that level and as the
global maximum by a finite list obeying the pair hypotheses. -/
theorem realize (hs : 3 ≤ s) (ha : 1 ≤ a) (ht : a < c - s)
    (lo : s - 1 ≤ h) (hi : h ≤ c - 2 - a) :
    ∃ xs, Profile c s xs ∧ D xs a = h ∧ worst c xs = h := by
  obtain ⟨p, base⟩ := base_spec hs (c := c) (by omega)
  exact ⟨_, insert_bar p base ha ht lo hi⟩

end Delay

#print axioms Delay.peak
#print axioms Delay.peak_le
#print axioms Delay.le_peak
#print axioms Delay.atLevel
#print axioms Delay.D
#print axioms Delay.worst
#print axioms Delay.spine_le
#print axioms Delay.at_zero
#print axioms Delay.at_tail
#print axioms Delay.interior
#print axioms Delay.uniform
#print axioms Delay.le_worst
#print axioms Delay.worst_bounds
#print axioms Delay.small
#print axioms Delay.wide
#print axioms Delay.capped
#print axioms Delay.witness
#print axioms Delay.insert_bar
#print axioms Delay.wide_all
#print axioms Delay.baseline
#print axioms Delay.base_spec
#print axioms Delay.realize

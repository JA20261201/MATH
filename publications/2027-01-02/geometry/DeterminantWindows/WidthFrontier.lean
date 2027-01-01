import Std

/-!
# Integer optimization of the higher-rank width frontier

The geometric/matrix realizability criterion is an external input.
In this file it is encoded exactly as Feasible:
  c ≥ t, h ≥ H;
  if h=d, the square test must pass;
  if a nontrivial determinant is prescribed, each saturated label
  a+b+c=d must have at least one positive block rank below h.

We prove the two-coordinate truncation, the four-corner minimum,
the sharp double-penalty condition, and two distinct comparisons.
Holding the SAME squareOK test fixed, changing only the saturation
flag costs at most one. Changing the actual determinant may change
the square test as well, so that flag-only comparison must NOT be
interpreted as a price for changing determinant. If squareOK can
change, the general numerical bound is two, and it is sharp for
these abstract predicates. No geometric sufficiency of this matrix
criterion is asserted here.
-/
namespace WidthFrontier

structure Label where
  a : Nat
  b : Nat

def maxRank : List Label → Nat
  | [] => 0
  | l :: ls => max (max l.a l.b) (maxRank ls)

theorem maxRank_le_iff (ls : List Label) (h : Nat) :
    maxRank ls ≤ h ↔ ∀ l, l ∈ ls → l.a ≤ h ∧ l.b ≤ h := by
  induction ls with
  | nil =>
    constructor
    · intro _ l hl
      simp at hl
    · intro _
      exact Nat.zero_le h
  | cons l ls ih =>
    change max (max l.a l.b) (maxRank ls) ≤ h ↔
      ∀ j, j ∈ l :: ls → j.a ≤ h ∧ j.b ≤ h
    rw [Nat.max_le, Nat.max_le, ih]
    constructor
    · rintro ⟨hl, ht⟩ j hj
      rcases List.mem_cons.mp hj with he | he
      · simpa [he] using hl
      · exact ht j he
    · intro hAll
      exact ⟨hAll l (by simp), fun j hj => hAll j (by simp [hj])⟩

structure Problem where
  d : Nat
  t : Nat
  labels : List Label
  dpos : 0 < d
  t_le : t ≤ d
  bounds : ∀ l, l ∈ labels → l.a ≤ d ∧ l.b ≤ d
  cover : ∀ l, l ∈ labels → d ≤ l.a + l.b + t
  squareOK : Bool
  squareAuto : maxRank labels < d → squareOK = true

def Problem.H (P : Problem) : Nat := maxRank P.labels

theorem label_le_H (P : Problem) {l : Label} (hl : l ∈ P.labels) :
    l.a ≤ P.H ∧ l.b ≤ P.H :=
  (maxRank_le_iff P.labels P.H).mp (Nat.le_refl _) l hl

theorem H_le_d (P : Problem) : P.H ≤ P.d :=
  (maxRank_le_iff P.labels P.d).mpr P.bounds

def SquareAt (P : Problem) (h : Nat) : Prop :=
  h = P.d → P.squareOK = true

def DeterminantAt (P : Problem) (delta : Bool) (c h : Nat) : Prop :=
  delta = true → ∀ l, l ∈ P.labels → l.a + l.b + c = P.d →
    (0 < l.a ∧ l.a < h) ∨ (0 < l.b ∧ l.b < h)

def Feasible (P : Problem) (delta : Bool) (c h : Nat) : Prop :=
  P.t ≤ c ∧ P.H ≤ h ∧ SquareAt P h ∧ DeterminantAt P delta c h

def HasZeroLabel (P : Problem) : Prop :=
  ∃ l, l ∈ P.labels ∧ l.a = 0 ∧ l.b = 0

theorem zero_label_forces_t (P : Problem) (h : HasZeroLabel P) : P.t = P.d := by
  obtain ⟨l, hl, ha, hb⟩ := h
  have hc := P.cover l hl
  have ht := P.t_le
  omega

theorem square_upper (P : Problem) : SquareAt P (P.H + 1) := by
  intro he
  apply P.squareAuto
  change P.H < P.d
  omega

/-- Increasing c by one above any feasible c removes ALL saturations;
the determinant condition becomes vacuous, and the same h is retained. -/
theorem common_succ_clears (P : Problem) {c h : Nat}
    {delta : Bool} (hF : Feasible P delta c h) (delta' : Bool) :
    Feasible P delta' (c + 1) h := by
  obtain ⟨hc, hh, hs, hd⟩ := hF
  refine ⟨by omega, hh, hs, ?_⟩
  intro hdelta l hl hsat
  have hcov := P.cover l hl
  omega

/-- Every feasible pair can be simultaneously clipped to the two
extra-width choices. If clipping c is active, there is no saturation.
If clipping h is active, any positive rank is below the new h. -/
theorem truncate_feasible (P : Problem) (delta : Bool) {c h : Nat}
    (hF : Feasible P delta c h) :
    Feasible P delta (min c (P.t + 1)) (min h (P.H + 1)) := by
  obtain ⟨hc, hh, hs, hd⟩ := hF
  refine ⟨?_, ?_, ?_, ?_⟩
  · omega
  · omega
  · intro he
    by_cases hsmall : h ≤ P.H + 1
    · rw [Nat.min_eq_left hsmall] at he
      exact hs he
    · have hge : P.H + 1 ≤ h := by omega
      rw [Nat.min_eq_right hge] at he
      apply P.squareAuto
      change P.H < P.d
      omega
  · intro hdelta l hl hsat
    by_cases csmall : c ≤ P.t + 1
    · rw [Nat.min_eq_left csmall] at hsat
      have hw := hd hdelta l hl hsat
      by_cases hsmall : h ≤ P.H + 1
      · rw [Nat.min_eq_left hsmall]
        exact hw
      · have hge : P.H + 1 ≤ h := by omega
        rw [Nat.min_eq_right hge]
        have hlH := label_le_H P hl
        rcases hw with ha | hb
        · exact Or.inl ⟨ha.1, by omega⟩
        · exact Or.inr ⟨hb.1, by omega⟩
    · have hcge : P.t + 1 ≤ c := by omega
      rw [Nat.min_eq_right hcge] at hsat
      have hcov := P.cover l hl
      omega

theorem upper_right_feasible (P : Problem) (delta : Bool) :
    Feasible P delta (P.t + 1) (P.H + 1) := by
  refine ⟨by omega, by omega, square_upper P, ?_⟩
  intro hdelta l hl hsat
  have hcov := P.cover l hl
  omega

/-- The c-raised middle corner has no saturation at any label. -/
theorem common_corner_iff (P : Problem) (delta : Bool) :
    Feasible P delta (P.t + 1) P.H ↔ SquareAt P P.H := by
  constructor
  · intro hf
    exact hf.2.2.1
  · intro hs
    refine ⟨by omega, Nat.le_refl _, hs, ?_⟩
    intro hdelta l hl hsat
    have hcov := P.cover l hl
    omega

/-- The h-raised middle corner has a determinant obstruction exactly
when a label has both ranks zero and the determinant is nontrivial. -/
theorem height_corner_iff (P : Problem) (delta : Bool) :
    Feasible P delta P.t (P.H + 1) ↔
      ¬ (delta = true ∧ HasZeroLabel P) := by
  constructor
  · intro hf hbad
    rcases hbad with ⟨hdelta, hz⟩
    have ht := zero_label_forces_t P hz
    obtain ⟨l, hl, ha, hb⟩ := hz
    have hsat : l.a + l.b + P.t = P.d := by omega
    have hw := hf.2.2.2 hdelta l hl hsat
    omega
  · intro hn
    refine ⟨Nat.le_refl _, by omega, square_upper P, ?_⟩
    intro hdelta l hl hsat
    have hbounds := label_le_H P hl
    by_cases ha : 0 < l.a
    · exact Or.inl ⟨ha, by omega⟩
    · by_cases hb : 0 < l.b
      · exact Or.inr ⟨hb, by omega⟩
      · exact False.elim (hn ⟨hdelta, l, hl, by omega, by omega⟩)

theorem common_corner_failure (P : Problem) (delta : Bool) :
    ¬ Feasible P delta (P.t + 1) P.H ↔
      P.H = P.d ∧ P.squareOK = false := by
  rw [common_corner_iff]
  unfold SquareAt
  constructor
  · intro hn
    by_cases he : P.H = P.d
    · refine ⟨he, ?_⟩
      cases hb : P.squareOK with
      | false => rfl
      | true => exact False.elim (hn (fun _ => hb))
    · exact False.elim (hn (fun hh => False.elim (he hh)))
  · rintro ⟨he, hb⟩ hs
    have ht := hs he
    rw [hb] at ht
    exact Bool.noConfusion ht

theorem height_corner_failure (P : Problem) (delta : Bool) :
    ¬ Feasible P delta P.t (P.H + 1) ↔
      delta = true ∧ HasZeroLabel P := by
  classical
  rw [height_corner_iff]
  exact Classical.not_not

/-- The minimum is found by testing the base and the two middle
corners; the upper-right corner has already been proved feasible. -/
noncomputable def frontierRank (P : Problem) (delta : Bool) : Nat := by
  classical
  exact if Feasible P delta P.t P.H then P.H + P.t
    else if Feasible P delta (P.t + 1) P.H ∨ Feasible P delta P.t (P.H + 1)
      then P.H + P.t + 1
      else P.H + P.t + 2

/-- Construct a minimizing candidate at one of the four corners. -/
theorem frontier_attained (P : Problem) (delta : Bool) :
    ∃ c h, (c = P.t ∨ c = P.t + 1) ∧ (h = P.H ∨ h = P.H + 1) ∧
      Feasible P delta c h ∧ h + c = frontierRank P delta := by
  classical
  by_cases hbase : Feasible P delta P.t P.H
  · refine ⟨P.t, P.H, Or.inl rfl, Or.inl rfl, hbase, ?_⟩
    simp [frontierRank, hbase]
  · by_cases hc : Feasible P delta (P.t + 1) P.H
    · refine ⟨P.t + 1, P.H, Or.inr rfl, Or.inl rfl, hc, ?_⟩
      simp [frontierRank, hbase, hc]
      omega
    · by_cases hh : Feasible P delta P.t (P.H + 1)
      · refine ⟨P.t, P.H + 1, Or.inl rfl, Or.inr rfl, hh, ?_⟩
        simp [frontierRank, hbase, hh]
        omega
      · refine ⟨P.t + 1, P.H + 1, Or.inr rfl, Or.inr rfl,
          upper_right_feasible P delta, ?_⟩
        simp [frontierRank, hbase, hc, hh]
        omega

/-- Truncation proves that no point outside the four corners can lower
the optimum. This theorem also proves the exact lower bound directly. -/
theorem frontier_lower (P : Problem) (delta : Bool) {c h : Nat}
    (hF : Feasible P delta c h) : frontierRank P delta ≤ h + c := by
  classical
  have hc := hF.1
  have hh := hF.2.1
  by_cases hbase : Feasible P delta P.t P.H
  · simp [frontierRank, hbase]
    omega
  · by_cases hmid : Feasible P delta (P.t + 1) P.H ∨ Feasible P delta P.t (P.H + 1)
    · simp [frontierRank, hbase, hmid]
      by_cases hle : P.H + P.t + 1 ≤ h + c
      · exact hle
      · have hec : c = P.t := by omega
        have heh : h = P.H := by omega
        exact False.elim (hbase (by simpa [hec, heh] using hF))
    · simp [frontierRank, hbase, hmid]
      by_cases hle : P.H + P.t + 2 ≤ h + c
      · exact hle
      · have possibilities :
            (c = P.t ∧ h = P.H) ∨
            (c = P.t + 1 ∧ h = P.H) ∨
            (c = P.t ∧ h = P.H + 1) := by omega
        rcases possibilities with he | he | he
        · exact False.elim (hbase (by simpa [he.1, he.2] using hF))
        · exact False.elim (hmid (Or.inl (by simpa [he.1, he.2] using hF)))
        · exact False.elim (hmid (Or.inr (by simpa [he.1, he.2] using hF)))

theorem frontier_range (P : Problem) (delta : Bool) :
    P.H + P.t ≤ frontierRank P delta ∧ frontierRank P delta ≤ P.H + P.t + 2 := by
  obtain ⟨c, h, hc, hh, hF, he⟩ := frontier_attained P delta
  constructor
  · have ht := hF.1
    have hH := hF.2.1
    omega
  · exact by
      have hup := frontier_lower P delta (upper_right_feasible P delta)
      omega

theorem double_penalty_iff_middle_failure (P : Problem) (delta : Bool) :
    frontierRank P delta = P.H + P.t + 2 ↔
      (¬ Feasible P delta (P.t + 1) P.H) ∧
      (¬ Feasible P delta P.t (P.H + 1)) := by
  classical
  constructor
  · intro he
    refine ⟨?_, ?_⟩
    · intro hc
      have hlo := frontier_lower P delta hc
      omega
    · intro hh
      have hlo := frontier_lower P delta hh
      omega
  · rintro ⟨hc, hh⟩
    have hbase : ¬ Feasible P delta P.t P.H := fun hb =>
      hc (common_succ_clears P hb delta)
    have hmid : ¬ (Feasible P delta (P.t + 1) P.H ∨ Feasible P delta P.t (P.H + 1)) := by
      intro h
      rcases h with he | he
      · exact hc he
      · exact hh he
    simp [frontierRank, hbase, hmid]

/-- Sharp double penalty: BOTH middle corners fail exactly in this case.
The zero label forces t=d, and H=0 cannot give a double penalty. -/
theorem exact_double_penalty (P : Problem) (delta : Bool) :
    frontierRank P delta = P.H + P.t + 2 ↔
      delta = true ∧ P.H = P.d ∧ P.squareOK = false ∧
        HasZeroLabel P ∧ P.t = P.d := by
  rw [double_penalty_iff_middle_failure, common_corner_failure, height_corner_failure]
  constructor
  · rintro ⟨⟨hH, hs⟩, hdelta, hz⟩
    exact ⟨hdelta, hH, hs, hz, zero_label_forces_t P hz⟩
  · rintro ⟨hdelta, hH, hs, hz, ht⟩
    exact ⟨⟨hH, hs⟩, hdelta, hz⟩

theorem no_double_penalty_H_zero (P : Problem) (delta : Bool)
    (hH : P.H = 0) : frontierRank P delta ≤ P.H + P.t + 1 := by
  have hd := P.dpos
  have hs : SquareAt P P.H := by
    intro he
    omega
  have hc := (common_corner_iff P delta).mpr hs
  have hlo := frontier_lower P delta hc
  omega

/-- Dropping only the saturation flag, while keeping exactly the
same Problem and its squareOK value, never worsens feasibility. -/
theorem trivial_of_feasible (P : Problem) (delta : Bool) {c h : Nat}
    (hf : Feasible P delta c h) : Feasible P false c h := by
  obtain ⟨hc, hh, hs, hd⟩ := hf
  exact ⟨hc, hh, hs, fun hfalse => Bool.noConfusion hfalse⟩

theorem trivial_upper (P : Problem) : Feasible P false P.t (P.H + 1) := by
  apply (height_corner_iff P false).mpr
  rintro ⟨hfalse, hz⟩
  exact Bool.noConfusion hfalse

theorem trivial_range (P : Problem) :
    P.H + P.t ≤ frontierRank P false ∧ frontierRank P false ≤ P.H + P.t + 1 := by
  refine ⟨(frontier_range P false).1, ?_⟩
  have hh := frontier_lower P false (trivial_upper P)
  omega

/-- FLAG-ONLY comparison with the SAME squareOK value: the saturation
flag costs between zero and one, by the actual one-column operation.
This is not a bound for changing the geometric determinant, since
changing determinant may also change squareOK. -/
theorem determinant_penalty (P : Problem) :
    frontierRank P false ≤ frontierRank P true ∧
      frontierRank P true ≤ frontierRank P false + 1 := by
  constructor
  · obtain ⟨c, h, hc, hh, hf, he⟩ := frontier_attained P true
    rw [← he]
    exact frontier_lower P false (trivial_of_feasible P true hf)
  · obtain ⟨c, h, hc, hh, hf, he⟩ := frontier_attained P false
    have hnew := common_succ_clears P hf true
    have hlo := frontier_lower P true hnew
    omega

/-- Changing the square test as well as the saturation flag permits
a difference of two. Matching labels and t give the same H+t lower
baseline; d and the square test themselves need not be matched for this
numerical comparison. In particular it applies when d,t,labels match
and only the geometric determinant/square test changes. -/
theorem changed_square_gap (P Q : Problem) (delta delta' : Bool)
    (ht : P.t = Q.t) (hl : P.labels = Q.labels) :
    frontierRank P delta ≤ frontierRank Q delta' + 2 ∧
      frontierRank Q delta' ≤ frontierRank P delta + 2 := by
  have hH : P.H = Q.H := congrArg maxRank hl
  have hp := frontier_range P delta
  have hq := frontier_range Q delta'
  constructor <;> omega

/-- This also applies to a minimum over ANY set of determinant choices
with a common H+t baseline, provided the choices include the given
fixed determinant. Only the lower-baseline and inclusion inequalities
are needed; no equality of their square tests is assumed. -/
theorem optional_min_gap (P : Problem) (delta : Bool) (rOptional : Nat)
    (hl : P.H + P.t ≤ rOptional) (hu : rOptional ≤ frontierRank P delta) :
    rOptional ≤ frontierRank P delta ∧ frontierRank P delta ≤ rOptional + 2 := by
  have h := frontier_range P delta
  exact ⟨hu, by omega⟩

/-- In particular compare two determinant choices, a fixed nontrivial
one P and a trivial alternative Q, with possibly different square
tests. Allowing either choice can save up to two. -/
theorem optional_two_choices_gap (P Q : Problem) (ht : P.t = Q.t)
    (hl : P.labels = Q.labels) :
    let rOptional := min (frontierRank P true) (frontierRank Q false)
    rOptional ≤ frontierRank P true ∧ frontierRank P true ≤ rOptional + 2 := by
  let rOptional := min (frontierRank P true) (frontierRank Q false)
  change rOptional ≤ frontierRank P true ∧ frontierRank P true ≤ rOptional + 2
  have hH : P.H = Q.H := congrArg maxRank hl
  have hp := frontier_range P true
  have hq := frontier_range Q false
  have hlower : P.H + P.t ≤ rOptional := by
    dsimp [rOptional]
    omega
  have hupper : rOptional ≤ frontierRank P true := by
    dsimp [rOptional]
    omega
  exact optional_min_gap P true rOptional hlower hupper

/-! A numerical sharpness example only. We do not claim here that
a specified geometric bundle realizes these two different square tests. -/
def sharpExample (square : Bool) : Problem where
  d := 1
  t := 1
  labels := [⟨1, 0⟩, ⟨0, 0⟩]
  dpos := by decide
  t_le := by decide
  bounds := by
    intro l hl
    simp at hl
    rcases hl with h | h
    · subst l; decide
    · subst l; decide
  cover := by
    intro l hl
    simp at hl
    rcases hl with h | h
    · subst l; decide
    · subst l; decide
  squareOK := square
  squareAuto := by simp [maxRank]

theorem changed_square_gap_sharp :
    frontierRank (sharpExample false) true = 4 ∧
      frontierRank (sharpExample true) false = 2 := by
  constructor
  · have hz : HasZeroLabel (sharpExample false) :=
      ⟨⟨0, 0⟩, by simp [sharpExample], rfl, rfl⟩
    have hp := (exact_double_penalty (sharpExample false) true).mpr
      ⟨rfl, rfl, rfl, hz, rfl⟩
    exact hp
  · have hf : Feasible (sharpExample true) false 1 1 := by
      refine ⟨by decide, by decide, fun _ => rfl, ?_⟩
      intro hfalse
      exact Bool.noConfusion hfalse
    have hu := frontier_lower (sharpExample true) false hf
    have hl := (frontier_range (sharpExample true) false).1
    change 2 ≤ frontierRank (sharpExample true) false at hl
    omega

#print axioms maxRank_le_iff
#print axioms label_le_H
#print axioms H_le_d
#print axioms zero_label_forces_t
#print axioms common_succ_clears
#print axioms truncate_feasible
#print axioms upper_right_feasible
#print axioms common_corner_iff
#print axioms height_corner_iff
#print axioms common_corner_failure
#print axioms height_corner_failure
#print axioms frontier_attained
#print axioms frontier_lower
#print axioms frontier_range
#print axioms double_penalty_iff_middle_failure
#print axioms exact_double_penalty
#print axioms no_double_penalty_H_zero
#print axioms trivial_range
#print axioms determinant_penalty
#print axioms changed_square_gap
#print axioms optional_min_gap
#print axioms optional_two_choices_gap
#print axioms changed_square_gap_sharp

end WidthFrontier

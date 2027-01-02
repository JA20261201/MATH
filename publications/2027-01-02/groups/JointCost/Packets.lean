import Std

namespace C329Packets

/-- The advance is n+1 for a full window, or n if a reduced
    window is permitted.  The variable n is one less than row length. -/
def Step (n cap : Nat) (reduce : Nat → Prop) (s t : Nat) : Prop :=
  t ≤ cap ∧ (t = s+n+1 ∨ (reduce s ∧ t = s+n))

def Interval (lo hi : Nat) (S : Nat → Prop) : Prop :=
  ∀ t, S t ↔ lo ≤ t ∧ t ≤ hi

/-- The minimum endpoint is the reduced step when allowed. -/
def low (n s : Nat) (reduced : Bool) : Nat :=
  if reduced then s+n else s+n+1

/-- One packet operation preserves the interval of attainable prefixes.
    The assumption at the left endpoint is exactly feasibility of
    the proposed minimum path at this step. -/
theorem next_interval (n cap lo hi : Nat) (S : Nat → Prop)
    (reduce : Nat → Prop) (r : Bool)
    (hr : reduce lo ↔ r = true)
    (hlohi : lo ≤ hi) (hS : Interval lo hi S)
    (hfeasible : low n lo r ≤ cap) :
    Interval (low n lo r) (min cap (hi+n+1))
      (fun t => ∃ s, S s ∧ Step n cap reduce s t) := by
  intro t
  constructor
  · rintro ⟨s, hs, hcap, hfull | ⟨hred, hshort⟩⟩
    · have hs' := (hS s).mp hs
      cases r <;> simp [low] at * <;> omega
    · have hs' := (hS s).mp hs
      cases r <;> simp [low] at *
      · have hn : s ≠ lo := by
          intro eq
          subst s
          exact hr hred
        omega
      · omega
  · intro ht
    by_cases hf : lo+n+1 ≤ t
    · refine ⟨t-(n+1), (hS _).mpr ?_, ?_⟩
      · omega
      · unfold Step
        omega
    · refine ⟨lo, (hS _).mpr ⟨Nat.le_refl _, hlohi⟩, ?_⟩
      unfold Step
      cases r <;> simp [low] at *
      · omega
      · exact ⟨by omega, Or.inr ⟨hr, by omega⟩⟩


/-- Packet specifications listed in reverse processing order. -/
structure Packet where
  n : Nat
  cap : Nat
  reduce : Nat → Bool

def reach : List Packet → Nat → Prop
  | [], t => t = 0
  | p::ps, t =>
      ∃ s, reach ps s ∧ Step p.n p.cap (fun s => p.reduce s = true) s t

def lower : List Packet → Nat
  | [] => 0
  | p::ps => low p.n (lower ps) (p.reduce (lower ps))

def upper : List Packet → Nat
  | [] => 0
  | p::ps => min p.cap (upper ps + p.n + 1)

/-- Each step of the minimal path lies within its eligible capacity. -/
def feasible : List Packet → Prop
  | [] => True
  | p::ps => feasible ps ∧ lower (p::ps) ≤ p.cap

theorem interval_of_feasible (ps : List Packet) (hf : feasible ps) :
    lower ps ≤ upper ps ∧ Interval (lower ps) (upper ps) (reach ps) := by
  induction ps with
  | nil =>
    simp [lower, upper, Interval, reach]
  | cons p ps ih =>
    rcases hf with ⟨hf, hc⟩
    rcases ih hf with ⟨hb, hr⟩
    have hi := next_interval p.n p.cap (lower ps) (upper ps)
      (reach ps) (fun s => p.reduce s = true) (p.reduce (lower ps))
      Iff.rfl hb hr hc
    constructor
    · have hn : lower (p::ps) ≤ upper ps + p.n + 1 := by
        simp only [lower, low]
        split <;> omega
      simp only [upper]
      omega
    · exact hi

theorem upper_attained (ps : List Packet) (hf : feasible ps) :
    reach ps (upper ps) :=
  (interval_of_feasible ps hf).2 _ |>.mpr
    ⟨(interval_of_feasible ps hf).1, Nat.le_refl _⟩

theorem upper_bounds (ps : List Packet) (hf : feasible ps)
    (t : Nat) (ht : reach ps t) : t ≤ upper ps :=
  ((interval_of_feasible ps hf).2 t |>.mp ht).2

/-- The cut family: either total row demand or an initial capacity
    plus the lengths of all remaining rows. -/
def cuts : List Packet → List Nat
  | [] => [0]
  | p::ps => p.cap :: (cuts ps).map (fun t => t + p.n + 1)

/-- The upper-endpoint recurrence is independent of the reduction rule.
    It gives exactly the minimum cut. -/
theorem upper_cut (ps : List Packet) :
    (∀ c ∈ cuts ps, upper ps ≤ c) ∧ upper ps ∈ cuts ps := by
  induction ps with
  | nil => simp [cuts, upper]
  | cons p ps ih =>
    rcases ih with ⟨hbound, hmem⟩
    constructor
    · intro c hc
      simp only [cuts, List.mem_cons, List.mem_map] at hc
      rcases hc with eq | ⟨x, hx, eq⟩
      · simp only [upper, eq]
        omega
      · have hb := hbound x hx
        simp only [upper]
        omega
    · simp only [cuts, upper, List.mem_cons, List.mem_map]
      by_cases h : p.cap ≤ upper ps + p.n + 1
      · exact Or.inl (Nat.min_eq_left h)
      · exact Or.inr ⟨upper ps, hmem, (Nat.min_eq_right (by omega)).symm⟩


/-- Integer-scaled summation by parts. The entries are pairs of
    nonnegative decreasing weights and nonnegative partial sums. -/
def weightedDiff (base : Int) : List (Int × Int) → Int
  | [] => 0
  | (w,z)::xs => w * (z-base) + weightedDiff z xs

def abelHyp (bound : Int) : List (Int × Int) → Prop
  | [] => True
  | (w,z)::xs => 0 ≤ w ∧ w ≤ bound ∧ 0 ≤ z ∧ abelHyp w xs

theorem abel_aux (xs : List (Int × Int)) (base bound : Int)
    (hb : 0 ≤ base) (hw : 0 ≤ bound) (hx : abelHyp bound xs) :
    0 ≤ weightedDiff base xs + bound * base := by
  induction xs generalizing base bound with
  | nil =>
    simp only [weightedDiff, Int.zero_add]
    exact Int.mul_nonneg hw hb
  | cons p xs ih =>
    obtain ⟨w,z⟩ := p
    rcases hx with ⟨hw', hwle, hz, htail⟩
    have h := ih z w hz hw' htail
    have hm := Int.mul_nonneg (Int.sub_nonneg.mpr hwle) hb
    rw [Int.sub_mul] at hm
    simp only [weightedDiff, Int.mul_sub]
    omega

theorem abel_nonnegative (xs : List (Int × Int)) (bound : Int)
    (hw : 0 ≤ bound) (hx : abelHyp bound xs) :
    0 ≤ weightedDiff 0 xs := by
  have h := abel_aux xs 0 bound (by omega) hw hx
  simpa using h

end C329Packets
#print axioms C329Packets.Step
#print axioms C329Packets.Interval
#print axioms C329Packets.low
#print axioms C329Packets.next_interval

#print axioms C329Packets.reach
#print axioms C329Packets.lower
#print axioms C329Packets.upper
#print axioms C329Packets.feasible
#print axioms C329Packets.interval_of_feasible
#print axioms C329Packets.upper_attained
#print axioms C329Packets.upper_bounds
#print axioms C329Packets.cuts
#print axioms C329Packets.upper_cut

#print axioms C329Packets.weightedDiff
#print axioms C329Packets.abelHyp
#print axioms C329Packets.abel_aux
#print axioms C329Packets.abel_nonnegative

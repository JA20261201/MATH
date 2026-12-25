import Std

namespace WeightedMatching

abbrev Row := List (Nat × Nat)

/-- Each branch selects a labelled edge, avoids already-used columns, and
    hands the enlarged set of used columns to the remaining rows. -/
def choices (F : List Nat → Nat) (used : List Nat) : Row → Nat
  | [] => 0
  | (j,w) :: edges =>
      (if j ∈ used then 0 else w * F (j :: used)) + choices F used edges

def weightSum : Row → Nat
  | [] => 0
  | (_,w) :: edges => w + weightSum edges

/-- A partial row matching can also skip its current row at weight d. -/
def partition (d : Nat) : List Row → List Nat → Nat
  | [], _ => 1
  | r :: rs, used =>
      d * partition d rs used + choices (partition d rs) used r

def unrestricted (d : Nat) : List Row → Nat
  | [] => 1
  | r :: rs => (d + weightSum r) * unrestricted d rs

theorem choices_le (F : List Nat → Nat) (used : List Nat) (B : Nat)
    (h : ∀ u, F u ≤ B) (r : Row) :
    choices F used r ≤ weightSum r * B := by
  induction r with
  | nil => simp [choices, weightSum]
  | cons e es ih =>
    rcases e with ⟨j,w⟩
    simp only [choices, weightSum, Nat.add_mul]
    apply Nat.add_le_add _ ih
    split
    · exact Nat.zero_le _
    · exact Nat.mul_le_mul_left w (h _)

theorem partition_le_unrestricted (d : Nat) (rs : List Row) (used : List Nat) :
    partition d rs used ≤ unrestricted d rs := by
  induction rs generalizing used with
  | nil => simp [partition, unrestricted]
  | cons r rs ih =>
    simp only [partition, unrestricted, Nat.add_mul]
    exact Nat.add_le_add (Nat.mul_le_mul_left d (ih used))
      (choices_le (partition d rs) used (unrestricted d rs) ih r)

theorem shared_column_strict :
    partition 4 [[(0,1)],[(0,1)]] [] = 24 ∧
    unrestricted 4 [[(0,1)],[(0,1)]] = 25 := by decide

#print axioms choices_le
#print axioms partition_le_unrestricted
#print axioms shared_column_strict

/-- Forbidding additional columns and shrinking each continuation cannot
    increase the sum over allowed choices. -/
theorem choices_antitone (F G : List Nat → Nat) (s t : List Nat)
    (hs : ∀ j, j ∈ s → j ∈ t)
    (hF : ∀ j, G (j :: t) ≤ F (j :: s)) (r : Row) :
    choices G t r ≤ choices F s r := by
  induction r with
  | nil => simp [choices]
  | cons e es ih =>
    rcases e with ⟨j,w⟩
    simp only [choices]
    apply Nat.add_le_add _ ih
    by_cases ht : j ∈ t
    · simp [ht]
    · have hnot : j ∉ s := fun hjs => ht (hs j hjs)
      simpa [ht, hnot] using Nat.mul_le_mul_left w (hF j)

theorem partition_antitone (d : Nat) (rs : List Row) (s t : List Nat)
    (hs : ∀ j, j ∈ s → j ∈ t) :
    partition d rs t ≤ partition d rs s := by
  induction rs generalizing s t with
  | nil => simp [partition]
  | cons r rs ih =>
    simp only [partition]
    apply Nat.add_le_add (Nat.mul_le_mul_left d (ih s t hs))
    apply choices_antitone _ _ s t hs _ r
    intro j
    apply ih
    intro a ha
    rcases List.mem_cons.mp ha with hj | hj
    · exact List.mem_cons.mpr (Or.inl hj)
    · exact List.mem_cons.mpr (Or.inr (hs a hj))

#print axioms choices_antitone
#print axioms partition_antitone
end WeightedMatching

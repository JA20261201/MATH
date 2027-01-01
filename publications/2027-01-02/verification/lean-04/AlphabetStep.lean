import Std

/-!
Arithmetic of Hexagon 2612.13386v1, main.tex, Section 4.2 ("Enlarge the alphabet").
This verifies the general integer cost step, not the fact that particular
ordered words and input maps have these costs. Old diagonal costs, old
unit weights and new prefix costs are data. All new weights and costs
below are explicitly constructed from them.
-/
namespace AlphabetStep

def Strict {I : Type} (C : I → I → Int) : Prop :=
  ∀ h s : I, s ≠ h → C h h < C h s

section Construction
variable {I : Type} [DecidableEq I]
variable (C : I → I → Int) (w A : I → Int) (star last : I)

/-- D of the paper, after the old weights have been doubled. -/
def D : Int := 2 * w last - 1

/-- New-slot weight on an old label (A is the undoubled prefix cost). -/
def newWeight (h : I) : Int :=
  if h = star then -D w last else 2 * A h - 2 * C h h - 1

/-- The negative new-letter weights in old slots are the negatives of L. -/
def L (s : I) : Int :=
  if s = last then 0 else max 0 (D w last - 2 * w s + 1)

/-- New diagonal cost of the all-new-letter word, using a slot listing. -/
def newDiagonal (slots : List I) : Int :=
  -(slots.map (L w last)).sum

/-- None is the newly added label/slot.
For old rows/old slots the extra slot adds newWeight.
For old rows/new slot, the star row instead uses the special old prefix
with the last unit replaced by the new letter.
For the new row, changing its unit slot exchanges one old-slot new-letter
weight for the unit weight and adds the new-slot star weight. -/
def newCost (slots : List I) : Option I → Option I → Int
  | some h, some s => 2 * C h s + newWeight C w A star last h
  | some h, none =>
    if h = star then 2 * C star last - 2 * w last - L w last last
    else 2 * A h
  | none, some s =>
    newDiagonal w last slots + L w last s + 2 * w s +
      newWeight C w A star last star
  | none, none => newDiagonal w last slots

theorem oldMargins (slots : List I) (h s : I) :
    newCost C w A star last slots (some h) (some s) -
      newCost C w A star last slots (some h) (some h) =
        2 * (C h s - C h h) := by
  simp only [newCost]
  omega

theorem ordinaryNewMargin (slots : List I) (h : I) (hh : h ≠ star) :
    newCost C w A star last slots (some h) none -
      newCost C w A star last slots (some h) (some h) = 1 := by
  simp [newCost, newWeight, hh]
  omega

theorem specialNewMargin (slots : List I) :
    newCost C w A star last slots (some star) none -
      newCost C w A star last slots (some star) (some star) =
        2 * (C star last - C star star) - 1 := by
  simp [newCost, newWeight, L, D]
  omega

theorem newRowMargin (slots : List I) (s : I) :
    newCost C w A star last slots none (some s) -
      newCost C w A star last slots none none ≥ 1 := by
  simp [newCost, newWeight, D, L]
  split
  · rename_i he
    subst s
    omega
  · simp only [Int.max_def]
    split <;> omega

/-- Every old strict margin stays positive after the enlargement. -/
theorem alphabet_step (slots : List I) (different : last ≠ star)
    (hold : Strict C) : Strict (newCost C w A star last slots) := by
  intro h s hne
  cases h with
  | none =>
    cases s with
    | none => contradiction
    | some s =>
      have hm := newRowMargin C w A star last slots s
      omega
  | some h =>
    cases s with
    | none =>
      by_cases hh : h = star
      · subst h
        have hm := specialNewMargin C w A star last slots
        have ho := hold star last different
        omega
      · have hm := ordinaryNewMargin C w A star last slots h hh
        omega
    | some s =>
      have hdiff : s ≠ h := fun he => hne (congrArg some he)
      have hm := oldMargins C w A star last slots h s
      have ho := hold h s hdiff
      omega

end Construction

/-- Successively adjoining a fresh symbol, starting from four symbols. -/
def Labels : Nat → Type
  | 0 => Fin 4
  | n+1 => Option (Labels n)

instance labelDecEq (n : Nat) : DecidableEq (Labels n) := by
  induction n with
  | zero =>
    change DecidableEq (Fin 4)
    infer_instance
  | succ n ih =>
    change DecidableEq (Option (Labels n))
    letI : DecidableEq (Labels n) := ih
    infer_instance

def first : (n : Nat) → Labels n
  | 0 => ⟨0, by decide⟩
  | n+1 => some (first n)

def final : (n : Nat) → Labels n
  | 0 => ⟨3, by decide⟩
  | _+1 => none

theorem distinct_ends (n : Nat) : final n ≠ first n := by
  cases n with
  | zero =>
    change (⟨3, by decide⟩ : Fin 4) ≠ ⟨0, by decide⟩
    decide
  | succ n =>
    change (none : Option (Labels n)) ≠ some (first n)
    intro h
    cases h

def listing : (n : Nat) → List (Labels n)
  | 0 => List.finRange 4
  | n+1 => (listing n).map some ++ [none]

theorem listing_size (n : Nat) : (listing n).length = n+4 := by
  induction n with
  | zero =>
    change (List.finRange 4).length = 4
    exact List.length_finRange
  | succ n ih =>
    change ((listing n).map some ++ [none]).length = n + 1 + 4
    simp only [List.length_append, List.length_map, List.length_cons, List.length_nil, ih]

/-- A cost schedule can be repeatedly enlarged with arbitrary specified
old unit weights and prefix costs at each step. The initial four-label
matrix is an input, and all subsequent cost matrices are constructed.
This does not manufacture actual ordered-word data corresponding to
the chosen weight/prefix functions. -/
def iterate (base : Labels 0 → Labels 0 → Int)
    (w A : (n : Nat) → Labels n → Int) :
    (n : Nat) → Labels n → Labels n → Int
  | 0 => base
  | n+1 =>
    newCost (iterate base w A n) (w n) (A n) (first n) (final n) (listing n)

theorem iterate_strict (base : Labels 0 → Labels 0 → Int)
    (w A : (n : Nat) → Labels n → Int) (hb : Strict base) (n : Nat) :
    Strict (iterate base w A n) := by
  induction n with
  | zero => exact hb
  | succ n ih =>
    exact alphabet_step (iterate base w A n) (w n) (A n)
      (first n) (final n) (listing n) (distinct_ends n) ih

/-- The undoubled raw exponent matrix in the published four-label table. -/
def baseFour (h s : Labels 0) : Int :=
  (([[-1,0,2,0],[-7,-8,-7,-7],[-4,-3,-5,-4],[-2,-2,-1,-3]]
    : List (List Int))[(show Fin 4 from h).val]!)[(show Fin 4 from s).val]!

theorem baseFour_strict : Strict baseFour := by
  change ∀ h s : Fin 4, s ≠ h → baseFour h h < baseFour h s
  intro h s
  rcases h with ⟨h, hh⟩
  rcases s with ⟨s, hs⟩
  have hcases : h = 0 ∨ h = 1 ∨ h = 2 ∨ h = 3 := by omega
  have scases : s = 0 ∨ s = 1 ∨ s = 2 ∨ s = 3 := by omega
  rcases hcases with h0 | h1 | h2 | h3 <;>
    rcases scases with s0 | s1 | s2 | s3 <;>
    subst_vars <;> simp [baseFour]

theorem all_sizes (w A : (n : Nat) → Labels n → Int) (n : Nat) :
    Strict (iterate baseFour w A n) :=
  iterate_strict baseFour w A baseFour_strict n

#print axioms oldMargins
#print axioms ordinaryNewMargin
#print axioms specialNewMargin
#print axioms newRowMargin
#print axioms alphabet_step
#print axioms listing_size
#print axioms iterate_strict
#print axioms baseFour_strict
#print axioms all_sizes

end AlphabetStep

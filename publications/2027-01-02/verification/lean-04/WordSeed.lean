import Std

/-! The four-label seed of Hexagon 2612.13386v1, Section 4.
Finite input letters (0=unit, 1=x, 2=y, 3=z) and signed slot weights.
The selected coefficient of an ordered word is one exactly if the
nonunit letters in input order equal that word; other inputs give zero.
We verify the numerical seed, not algebraic tensor restriction or extension. -/

namespace WordSeed

abbrev Label := Fin 4

-- Actual published left-hand table, independently of cost data.
def letter (slot label : Label) : Label :=
  ((([ [0,1,2,3], [2,0,1,3], [2,3,0,1], [1,2,3,0] ] :
     List (List Label)).getD slot.val []).getD label.val 0)

-- Actual right-hand table of signed slot weights.
def weight (slot label : Label) : Int :=
  ((([ [-2,-7,0,-2], [1,0,-4,0], [0,0,1,-1], [0,-1,-2,0] ] :
     List (List Int)).getD slot.val []).getD label.val 0)

def input (a b c d : Label) : List Label := [a,b,c,d]

def project (xs : List Label) : List Label :=
  (xs.zipIdx.map (fun pair => letter ⟨pair.2 % 4, Nat.mod_lt _ (by decide)⟩ pair.1))
    |>.filter (fun a => a != 0)

def cost (xs : List Label) : Int :=
  (xs.zipIdx.map (fun pair => weight ⟨pair.2 % 4, Nat.mod_lt _ (by decide)⟩ pair.1)).sum

-- Target words from the article, proved to be exactly the diagonals.
def word (h : Label) : List Label :=
  ([ [2,2,1], [1,3,2], [2,1,3], [3,3,1] ] : List (List Label)).getD h.val []

def diag (h : Label) : List Label := input h h h h

def inverseLetter (j a : Label) : Label :=
  ((List.finRange 4).find? (fun h => letter j h == a)).getD 0

-- Insert a unit into the prescribed word, then invert each actual slot's alphabet.
def schedule (h s : Label) (j : Label) : Label :=
  inverseLetter j
    (if j = s then 0
     else (word h).getD (if j.val < s.val then j.val else j.val-1) 0)

def scheduledInput (h s : Label) : List Label :=
  List.ofFn (schedule h s)

def margin (h : Label) (xs : List Label) : Int :=
  cost xs - cost (diag h)

-- none means zero; some m means t^m with coefficient one.
def entry (h : Label) (xs : List Label) : Option Int :=
  if project xs = word h then some (margin h xs) else none

theorem letter_bijective : ∀ j a b : Label, letter j a = letter j b → a = b := by decide
theorem units : ∀ j h : Label, letter j h = 0 ↔ j = h := by decide
theorem inverse_correct : ∀ j a : Label, letter j (inverseLetter j a) = a := by decide
theorem diagonal_words : ∀ h : Label, project (diag h) = word h := by decide
theorem words_distinct : ∀ h j : Label, word h = word j → h = j := by decide

theorem schedule_unit : ∀ h s j : Label, letter j (schedule h s j) = 0 ↔ j = s := by decide
theorem schedule_projects : ∀ h s : Label, project (scheduledInput h s) = word h := by decide
theorem schedule_unique : ∀ h s t : Label, scheduledInput h s = scheduledInput h t → s = t := by decide
theorem schedule_diagonal : ∀ h : Label, scheduledInput h h = diag h := by decide

-- The following tables are checked outputs, never used for input calculations.
def printedCost (h s : Label) : Int :=
  ((([ [-1,0,2,0], [-7,-8,-7,-7], [-4,-3,-5,-4], [-2,-2,-1,-3] ] :
      List (List Int)).getD h.val []).getD s.val 0)

def printedMargin (h s : Label) : Int :=
  ((([ [0,1,3,1], [1,0,1,1], [1,2,0,1], [1,1,2,0] ] :
      List (List Int)).getD h.val []).getD s.val 0)

def printedInput (h s : Label) : List Label :=
  ((([
    [[0,0,0,0],[2,1,0,0],[2,0,2,0],[2,0,3,3]],
    [[0,2,1,1],[1,1,1,1],[1,3,2,1],[1,3,0,3]],
    [[0,0,3,2],[2,1,3,2],[2,2,2,2],[2,2,1,3]],
    [[0,3,1,0],[3,1,1,0],[3,3,2,0],[3,3,3,3]]
  ] : List (List (List Label))).getD h.val []).getD s.val [])

theorem printed_input_checked :
    ∀ h s : Label, scheduledInput h s = printedInput h s := by decide

theorem cost_table_checked :
    ∀ h s : Label, cost (scheduledInput h s) = printedCost h s := by decide

theorem margin_table_checked :
    ∀ h s : Label, margin h (scheduledInput h s) = printedMargin h s := by decide

theorem strict_min : ∀ h s : Label, s ≠ h → 0 < margin h (scheduledInput h s) := by decide

-- Exhaustion of all 4^4 tuples for every output row.
theorem exhaustive_scheduled :
    ∀ h a b c d : Label, project (input a b c d) = word h ↔
      ∃ s : Label, input a b c d = scheduledInput h s := by decide

theorem exhaustive_unit_and_word :
    ∀ h a b c d : Label, project (input a b c d) = word h →
      ∃ s : Label, input a b c d = scheduledInput h s ∧
        (∀ j : Label, letter j (schedule h s j) = 0 ↔ j = s) := by
  intro h a b c d hp
  obtain ⟨s, hs⟩ := (exhaustive_scheduled h a b c d).mp hp
  exact ⟨s, hs, schedule_unit h s⟩

theorem schedule_nonnegative_zero_iff :
    ∀ h s : Label, 0 ≤ margin h (scheduledInput h s) ∧
      (margin h (scheduledInput h s) = 0 ↔ s = h) := by decide

-- Nonnegative exponent of each selected entry; zero precisely on the diagonal.
theorem all_entries :
    ∀ h a b c d : Label,
      (entry h (input a b c d) = some 0 ↔ input a b c d = diag h) ∧
      (∀ m : Int, entry h (input a b c d) = some m → 0 ≤ m) := by
  intro h a b c d
  by_cases hw : project (input a b c d) = word h
  · obtain ⟨s, hs⟩ := (exhaustive_scheduled h a b c d).mp hw
    rw [entry, ite_eq_left hw, hs]
    have hm := schedule_nonnegative_zero_iff h s
    constructor
    · constructor
      · intro he
        have he' : margin h (scheduledInput h s) = 0 := Option.some.inj he
        rw [hm.2.mp he', schedule_diagonal]
      · intro he
        have he' : s = h := schedule_unique h s h (he.trans (schedule_diagonal h).symm)
        rw [hm.2.mpr he']
    · intro m he
      rw [← Option.some.inj he]
      exact hm.1
  · rw [entry, ite_eq_right hw]
    constructor
    · constructor
      · intro he
        contradiction
      · intro he
        exact False.elim (hw (he ▸ diagonal_words h))
    · intro m he
      contradiction

#print axioms letter_bijective
#print axioms units
#print axioms inverse_correct
#print axioms diagonal_words
#print axioms words_distinct
#print axioms schedule_unit
#print axioms schedule_projects
#print axioms schedule_unique
#print axioms schedule_diagonal
#print axioms printed_input_checked
#print axioms cost_table_checked
#print axioms margin_table_checked
#print axioms strict_min
#print axioms exhaustive_scheduled
#print axioms exhaustive_unit_and_word
#print axioms schedule_nonnegative_zero_iff
#print axioms all_entries

end WordSeed

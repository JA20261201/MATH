import Std

namespace PatternExtraction

inductive Atom (L : Type) where
  | zero
  | unit
  | letter (x : L)

/-- The ordered unscaled product: a zero atom kills the entire word,
a unit contributes no letter, and a letter prepends itself to the
product of the remaining slots. -/
def extract {J L : Type} (f : J → Atom L) : List J → Option (List L)
  | [] => some []
  | j::js => match f j with
    | .zero => none
    | .unit => extract f js
    | .letter x => (extract f js).map (List.cons x)

def outside {J : Type} (own : J → Bool) (slots : List J) : Nat :=
  (slots.filter (fun j => !(own j))).length

/-- When the target letter is unavailable at owning slots, every
nonzero pure target word has length at most the number of other slots. -/
theorem length_bound {J L : Type} (slots : List J)
    (own : J → Bool) (f : J → Atom L) (z : L)
    (hown : ∀ j ∈ slots, own j = true → f j ≠ .letter z)
    (w : List L) (hw : extract f slots = some w)
    (hp : ∀ x ∈ w, x = z) : w.length ≤ outside own slots := by
  induction slots generalizing w with
  | nil => simp [extract] at hw; subst w; simp [outside]
  | cons j js ih =>
    have ht : ∀ i ∈ js, own i = true → f i ≠ .letter z :=
      fun i hi => hown i (by simp [hi])
    cases hf : f j with
    | zero => simp [extract,hf] at hw
    | unit =>
      have hb := ih ht w (by simpa [extract,hf] using hw) hp
      cases ho : own j <;> simp [outside,ho] at * <;> omega
    | letter x =>
      cases he : extract f js with
      | none => simp [extract,hf,he] at hw
      | some tail =>
        have hw' : x::tail = w := by simpa [extract,hf,he] using hw
        subst w
        have hx := hp x (by simp)
        subst x
        have ho : own j = false := by
          cases hv : own j
          · rfl
          · exact False.elim (hown j (by simp) hv hf)
        have hb := ih ht tail he (fun y hy => hp y (by simp [hy]))
        simp [outside,ho] at *
        omega

/-- If the product uses the maximal possible number of target letters,
every owning slot must be a unit and every other slot must be the
target letter itself. -/
theorem saturated_atoms {J L : Type} (slots : List J)
    (own : J → Bool) (f : J → Atom L) (z : L)
    (hown : ∀ j ∈ slots, own j = true → f j ≠ .letter z)
    (w : List L) (hw : extract f slots = some w)
    (hp : ∀ x ∈ w, x = z) (hlen : w.length = outside own slots) :
    ∀ j ∈ slots, f j = if own j then .unit else .letter z := by
  induction slots generalizing w with
  | nil => simp
  | cons j js ih =>
    have ht : ∀ i ∈ js, own i = true → f i ≠ .letter z :=
      fun i hi => hown i (by simp [hi])
    cases hf : f j with
    | zero => simp [extract,hf] at hw
    | unit =>
      have htail : extract f js = some w := by simpa [extract,hf] using hw
      have hb := length_bound js own f z ht w htail hp
      have ho : own j = true := by
        cases hv : own j
        · simp [outside,hv] at *
          omega
        · rfl
      have hlen' : w.length = outside own js := by simpa [outside,ho] using hlen
      have hrest := ih ht w htail hp hlen'
      intro i hi
      rcases List.mem_cons.mp hi with rfl | hr
      · simp [ho,hf]
      · exact hrest i hr
    | letter x =>
      cases he : extract f js with
      | none => simp [extract,hf,he] at hw
      | some tail =>
        have hw' : x::tail = w := by simpa [extract,hf,he] using hw
        subst w
        have hx := hp x (by simp)
        subst x
        have ho : own j = false := by
          cases hv : own j
          · rfl
          · exact False.elim (hown j (by simp) hv hf)
        have hlen' : tail.length = outside own js := by
          simp [outside,ho] at *
          omega
        have hrest := ih ht tail he (fun y hy => hp y (by simp [hy])) hlen'
        intro i hi
        rcases List.mem_cons.mp hi with rfl | hr
        · simp [ho,hf]
        · exact hrest i hr

/-- The designated configuration contributes exactly one target letter
at each nonowning slot and no letter elsewhere, in the original order. -/
theorem pure_extract {J L : Type} (slots : List J)
    (own : J → Bool) (f : J → Atom L) (z : L)
    (hf : ∀ j ∈ slots, f j = if own j then .unit else .letter z) :
    extract f slots = some (List.replicate (outside own slots) z) := by
  induction slots with
  | nil => rfl
  | cons j js ih =>
    have ht : ∀ i ∈ js, f i = if own i then .unit else .letter z :=
      fun i hi => hf i (by simp [hi])
    have hj := hf j (by simp)
    cases ho : own j
    · simp [ho] at hj
      simp [extract,hj,ih ht,outside,ho,List.replicate_succ]
    · simp [ho] at hj
      simp [extract,hj,ih ht,outside,ho]

/-- Extraction criterion for a genuine ordered slot list and arbitrary
input labels. The gate assumptions describe the actual unscaled
atom table, not an assumed global word-uniqueness property. -/
theorem extraction_iff {J H L : Type} (slots : List J)
    (own : J → Bool) (atom : J → H → Atom L) (h : H) (z : L)
    (target : ∀ j ∈ slots, atom j h = if own j then .unit else .letter z)
    (noLetter : ∀ j ∈ slots, own j = true → ∀ v, atom j v ≠ .letter z)
    (unitOnly : ∀ j ∈ slots, own j = true → ∀ v, atom j v = .unit → v = h)
    (letterOnly : ∀ j ∈ slots, own j = false → ∀ v, atom j v = .letter z → v = h)
    (inputs : J → H) :
    extract (fun j => atom j (inputs j)) slots =
      some (List.replicate (outside own slots) z) ↔
      ∀ j ∈ slots, inputs j = h := by
  constructor
  · intro hw
    have hp : ∀ x ∈ List.replicate (outside own slots) z, x = z := by
      intro x hx
      exact (List.mem_replicate.mp hx).2
    have hs := saturated_atoms slots own (fun j => atom j (inputs j)) z
      (fun j hj ho => noLetter j hj ho (inputs j)) _ hw hp (by simp)
    intro j hj
    have hj' := hs j hj
    cases ho : own j
    · exact letterOnly j hj ho _ (by simpa [ho] using hj')
    · exact unitOnly j hj ho _ (by simpa [ho] using hj')
  · intro hall
    apply pure_extract slots own _ z
    intro j hj
    rw [hall j hj]
    exact target j hj

#print axioms PatternExtraction.length_bound
#print axioms PatternExtraction.saturated_atoms
#print axioms PatternExtraction.pure_extract
#print axioms PatternExtraction.extraction_iff

end PatternExtraction

import Solution
open OACutChallenge
namespace OAIndependentAudit
abbrev ZeroWord : Word 2 (Fin 2) := fun _ => 0
def Single (x : Word 2 (Fin 2)) := x = ZeroWord
theorem projected : ProjectionInjective Single := by
  intro x y hx hy
  exact fun _ _ _ => hx.trans hy.symm
noncomputable instance : Fintype (Code Single) := Fintype.ofFinite _
theorem one_word : Fintype.card (Code Single) = 1 := by
  apply Fintype.card_eq_one_iff.mpr
  refine ⟨⟨ZeroWord, rfl⟩, ?_⟩
  intro w
  apply Subtype.ext
  exact w.property
-- Six is composite; 36 is a multiple of 6*6 but not of 6*6^2. The
-- full-array output would be 4, deliberately different from the actual 1.
example : IsLeast (Feasible Single 6 36 3) 1 := by
  have h : IsLeast (Feasible Single 6 36 3) (Fintype.card (Code Single)) := by
    apply partial_two (m := 6) (by decide) projected <;> decide
  simpa only [one_word] using h
example : IsLeast (Feasible Single 6 216 4) 1 := by
  have h : IsLeast (Feasible Single 6 216 4) (Fintype.card (Code Single)) := by
    apply partial_three (m := 6) (by decide) projected <;> decide
  simpa only [one_word] using h
end OAIndependentAudit

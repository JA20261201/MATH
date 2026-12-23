import CHExample

/-!
# Triangles in the cyclic three-part family

Forward edges advance the first coordinate by at most r on a cycle of length
3r + 1. Three such advances cannot complete a turn. The only triangles are
therefore the vertical cycles, with one vertex from each part.
-/

open Finset
open scoped Classical
noncomputable section
namespace CH.Example

def whole (r : ℕ) : Finset (ℕ × ℕ) :=
  block r 0 ∪ block r 1 ∪ block r 2

theorem mem_whole {r : ℕ} {v : ℕ × ℕ} :
    v ∈ whole r ↔ v.1 < 3 * r + 1 ∧ v.2 < 3 := by
  simp only [whole, block, mem_union, mem_product, mem_range, mem_singleton]
  omega

private def advance (r x y : ℕ) : Prop :=
  (x ≤ y ∧ y ≤ x + r) ∨ (x ≤ y + (3*r+1) ∧ y + (3*r+1) ≤ x + r)

private lemma edge_advance {r : ℕ} {a b : ℕ × ℕ}
    (ha : a.1 < 3*r+1) (hb : b.1 < 3*r+1) (e : edge r a b) :
    advance r a.1 b.1 := by
  unfold advance
  rcases e with ⟨_, h⟩ | ⟨h, _⟩
  · by_cases le : a.1 ≤ b.1
    · have eq : b.1 + (3*r+1) - a.1 = (b.1 - a.1) + (3*r+1) := by omega
      rw [eq, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)] at h
      exact .inl ⟨le, by omega⟩
    · rw [Nat.mod_eq_of_lt (by omega)] at h
      exact .inr ⟨by omega, by omega⟩
  · exact .inl ⟨h.le, by omega⟩

private lemma closed_three {r x y z : ℕ}
    (a : advance r x y) (b : advance r y z) (c : advance r z x) :
    x = y ∧ y = z := by
  unfold advance at a b c
  omega

private lemma vertical {r : ℕ} {a b : ℕ × ℕ} (h : a.1 = b.1) :
    edge r a b ↔ b.2 = (a.2 + 1) % 3 := by
  simp [edge, h]

theorem oriented_whole (r : ℕ) : Oriented (edge r) (whole r) := by
  intro a ha b hb e f
  have xa := (mem_whole.mp ha).1
  have xb := (mem_whole.mp hb).1
  have h := (closed_three (edge_advance xa xb e) (edge_advance xb xa f)
    (.inl ⟨le_rfl, Nat.le_add_right _ _⟩)).1
  have he := (vertical h).mp e
  have hf := (vertical h.symm).mp f
  omega

/-- The order of the three vertices is recorded up to cyclic rotation. -/
theorem triangle_iff {r : ℕ} {a b c : ℕ × ℕ}
    (ha : a ∈ whole r) (hb : b ∈ whole r) (hc : c ∈ whole r) :
    edge r a b ∧ edge r b c ∧ edge r c a ↔
      a.1 = b.1 ∧ b.1 = c.1 ∧
      ((a.2 = 0 ∧ b.2 = 1 ∧ c.2 = 2) ∨
       (a.2 = 1 ∧ b.2 = 2 ∧ c.2 = 0) ∨
       (a.2 = 2 ∧ b.2 = 0 ∧ c.2 = 1)) := by
  have xa := (mem_whole.mp ha).1
  have xb := (mem_whole.mp hb).1
  have xc := (mem_whole.mp hc).1
  constructor
  · rintro ⟨e,f,g⟩
    obtain ⟨s,t⟩ := closed_three (edge_advance xa xb e)
      (edge_advance xb xc f) (edge_advance xc xa g)
    refine ⟨s,t,?_⟩
    have he := (vertical s).mp e
    have hf := (vertical t).mp f
    have hg := (vertical (s.trans t).symm).mp g
    omega
  · rintro ⟨s,t,h⟩
    rw [vertical s, vertical t, vertical (s.trans t).symm]
    omega

/-- Each vertex belongs to exactly one directed triangle. Specifying
the starting vertex removes the ambiguity from cyclic rotations. -/
theorem unique_through {r : ℕ} {a : ℕ × ℕ} (ha : a ∈ whole r) :
    ∃! p : (ℕ × ℕ) × (ℕ × ℕ), p.1 ∈ whole r ∧ p.2 ∈ whole r ∧
      edge r a p.1 ∧ edge r p.1 p.2 ∧ edge r p.2 a := by
  obtain ⟨xa,ya⟩ := mem_whole.mp ha
  let b := (a.1, (a.2 + 1) % 3)
  let c := (a.1, (a.2 + 2) % 3)
  have hb : b ∈ whole r := mem_whole.mpr ⟨xa, Nat.mod_lt _ (by decide)⟩
  have hc : c ∈ whole r := mem_whole.mpr ⟨xa, Nat.mod_lt _ (by decide)⟩
  refine ⟨(b,c), ⟨hb,hc,(triangle_iff ha hb hc).mpr ⟨rfl,rfl,?_⟩⟩, ?_⟩
  · dsimp [b, c]
    omega
  · rintro ⟨u,v⟩ ⟨hu,hv,es⟩
    obtain ⟨h₁,h₂,h₃⟩ := (triangle_iff ha hu hv).mp es
    dsimp only at h₃
    apply Prod.ext
    · exact Prod.ext h₁.symm (show u.2 = (a.2 + 1) % 3 by omega)
    · exact Prod.ext (h₁.trans h₂).symm (show v.2 = (a.2 + 2) % 3 by omega)

/-- Deleting any one of the parts destroys every directed triangle. -/
theorem free_two_blocks (r i j : ℕ) (hi : i < 3) (hj : j < 3) :
    Free (edge r) (block r i ∪ block r j) := by
  have sub : block r i ∪ block r j ⊆ whole r := by
    intro v hv
    rw [mem_whole]
    simp only [block, mem_union, mem_product, mem_range, mem_singleton] at hv
    omega
  intro a ha b hb c hc e f g
  have h := (triangle_iff (sub ha) (sub hb) (sub hc)).mp ⟨e,f,g⟩
  simp only [block, mem_union, mem_product, mem_range, mem_singleton] at ha hb hc
  omega

#print axioms CH.Example.oriented_whole
#print axioms CH.Example.triangle_iff
#print axioms CH.Example.unique_through
#print axioms CH.Example.free_two_blocks

end CH.Example

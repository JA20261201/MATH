import CHArithmetic

/-!
# A computable lower bound on expansion

To test a proposed boundary bound K, enumerate possible atom sizes h.
Only a positive degree remainder below h/3 can lower the boundary below
the degree. The atom and its exterior must also fit in the graph.
-/

open Finset

namespace CH

/-- All candidate atom sizes give a boundary of at least K. -/
def Allows (m a K : ℕ) : Prop :=
  K ≤ a ∧ ∀ h : Fin m, h.val ∣ m → 0 < a % h.val → 3*(a % h.val) < h.val →
    2*h.val + (a-a%h.val) ≤ m → K ≤ a-a%h.val

instance (m a K : ℕ) : Decidable (Allows m a K) := by
  unfold Allows
  infer_instance

theorem allows_16_5_4 : Allows 16 5 4 := by decide
theorem allows_18_5_5 : Allows 18 5 5 := by decide

open scoped Classical

variable {α : Type*} [DecidableEq α] {R : α → α → Prop}
    {V : Finset α} {r K : ℕ}

private theorem allowed_bound (ar : Allows V.card r K) (o : Oriented R V)
    (f : Free R V) (p : Blocks R V r) : K ≤ p.κ := by
  by_cases small : p.κ < r
  · obtain ⟨eq,pos,lt⟩ := p.remainder o f small
    have size := p.hle
    have hp := p.hp
    have exactSize : r - r % p.h = p.κ := by omega
    rw [← exactSize]
    exact ar.2 ⟨p.h,by omega⟩ p.vdiv pos lt (by change 2*p.h + (r-r%p.h) ≤ _; omega)
  exact ar.1.trans (le_of_not_gt small)

/-- The arithmetic test certifies expansion by K in either atom orientation. -/
theorem expands_allowed (ar : Allows V.card r K) (o : Oriented R V)
    (f : Free R V) (t : VT R V) (g : Reg R V r) : Expands R V K := by
  intro T sub ne ext
  have size : 2 ≤ V.card := by
    have := card_pos.mpr ne
    have := card_le_card (sub_reach R sub)
    omega
  rcases getBlocks size o t g with ⟨⟨p⟩⟩ | ⟨⟨p⟩⟩
  · exact (allowed_bound ar o f p).trans (p.lower T sub ne ext)
  · exact (allowed_bound ar o.rev f.rev p).trans (p.lower_rev T sub ne ext)

end CH

#print axioms CH.allows_16_5_4
#print axioms CH.allows_18_5_5
#print axioms CH.expands_allowed

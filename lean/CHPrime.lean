import CHParts
import Mathlib.Data.Nat.Prime.Defs

/-!
# Expansion in vertex-transitive oriented graphs of prime order

At prime order a smallest atom in either orientation has just one vertex.
This yields the full degree as a lower bound on every proper boundary.
-/

open Finset
open scoped Classical
noncomputable section
namespace CH

variable {α : Type*} [DecidableEq α] {R : α → α → Prop} {X V : Finset α} {r : ℕ}

/-- Every nonempty set whose closed out-neighborhood misses a vertex
has at least `r` vertices in its external out-boundary. -/
def Expands (R : α → α → Prop) (X : Finset α) (r : ℕ) : Prop :=
  ∀ T ⊆ X, T.Nonempty → (reach R X T).card < X.card → r ≤ (bd R X T).card

private theorem prime_bound (pr : Nat.Prime X.card) (o : Oriented R X)
    (p : Blocks R X r) : r ≤ p.κ := by
  have one : p.h = 1 := by
    rcases pr.eq_one_or_self_of_dvd p.h p.vdiv with h | h
    · exact h
    · have := p.hle
      have := p.hp
      omega
  obtain ⟨v, hv⟩ := card_pos.mp pr.pos
  obtain ⟨J, hJ, hvJ⟩ := p.cover v hv
  obtain ⟨_, size, _, reg, _⟩ := p.part J hJ
  have loop : v ∉ out R J v := fun h =>
    o v hv v hv (mem_filter.mp h).2 (mem_filter.mp h).2
  have sub : insert v (out R J v) ⊆ J := insert_subset hvJ (filter_subset _ _)
  have le := card_le_card sub
  rw [card_insert_of_notMem loop, (reg v hvJ).1, size, one] at le
  have := p.deg
  omega

/-- A vertex-transitive oriented graph of prime order expands by its degree. -/
theorem expands_prime (pr : Nat.Prime X.card) (o : Oriented R X) (t : VT R X)
    (g : Reg R X r) : Expands R X r := by
  intro T s ne ext
  rcases getBlocks pr.two_le o t g with ⟨⟨p⟩⟩ | ⟨⟨p⟩⟩
  · exact (prime_bound pr o p).trans (p.lower T s ne ext)
  · exact (prime_bound pr o.rev p).trans (p.lower_rev T s ne ext)

/-- The out-neighbors in an expanding part leave room for only a
bounded number of in-neighbors if there is no directed triangle. -/
theorem incoming_expand (s : X ⊆ V) (o : Oriented R V) (f : Free R V)
    (e : Expands R X r) {v : α} (hv : v ∈ V) (b : 0 < (out R X v).card) :
    (out (flip R) X v).card + min (out R X v).card (X.card - r) ≤ X.card - r := by
  have gap : Gap R (out R X v) (out (flip R) X v) := by
    constructor
    · refine disjoint_left.mpr fun u hu hu' => ?_
      obtain ⟨ux, vu⟩ := mem_filter.mp hu
      exact o v hv u (s ux) vu (mem_filter.mp hu').2
    · intro u hu w hw uw
      obtain ⟨ux, vu⟩ := mem_filter.mp hu
      obtain ⟨wx, wv⟩ := mem_filter.mp hw
      exact f v hv u (s ux) w (s wx) vu uw wv
  have sub : out R X v ⊆ X := filter_subset _ _
  have sub' : out (flip R) X v ⊆ X := filter_subset _ _
  have bound := gap_card sub sub' gap
  by_cases pos : 0 < (out (flip R) X v).card
  · have ext : (reach R X (out R X v)).card < X.card := by
      rw [← bd_card R sub]
      omega
    have := e _ sub (card_pos.mp b) ext
    omega
  · omega

end CH

#print axioms CH.expands_prime
#print axioms CH.incoming_expand

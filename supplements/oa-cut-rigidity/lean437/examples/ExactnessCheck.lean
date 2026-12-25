import Solution
-- Negative control: raising the claimed minimum by one is mathematically
-- incompatible with the actually attained witness. This is a sanity check on
-- how the least-element formulation is used, not a novelty claim.
open OACutChallenge
example {α : Type} [Fintype α] {k : ℕ} {T : Word k α → Prop}
    (hk : 2 ≤ k) (H : IsFullOA T) {m : ℤ} (hm : 2 ≤ m) {b q : ℕ}
    (hb : 1 ≤ b) (hbq : 2*b < q) :
    ¬ IsLeast (Feasible T (m^b) (m^q) 4) (Fintype.card α ^ k + 1) := by
  have correct := full_three hk H hm hb hbq
  intro wrong
  have bad : Fintype.card α ^ k + 1 ≤ Fintype.card α ^ k := wrong.2 correct.1
  omega

import Std

/-! Algebra-free transfer for general test contexts. Two potentially overlapping updates
on the test space suffice precisely when they commute modulo separation. The oppositely
ordered composites are due to transfer reversing composition. -/

namespace Cycle14.ContextTransfer

universe u v t
variable {X : Type u} {S : Type v} {W : Sort t}

theorem reverse_composition
    (B : X → S → W) (f g : X → X) (p q : S → S)
    (hf : ∀ x y, B (f x) y = B x (p y))
    (hg : ∀ x y, B (g x) y = B x (q y)) (x : X) (y : S) :
    B (f (g x)) y = B x (q (p y)) :=
  (hf (g x) y).trans (hg x (p y))

/-- No nondegeneracy needed: commutation is transported in both directions
exactly at the level of observable slices. -/
theorem observable_commutation_iff
    (B : X → S → W) (f g : X → X) (p q : S → S)
    (hf : ∀ x y, B (f x) y = B x (p y))
    (hg : ∀ x y, B (g x) y = B x (q y)) :
    (∀ x y, B (f (g x)) y = B (g (f x)) y) ↔
    (∀ x y, B x (p (q y)) = B x (q (p y))) := by
  have a := reverse_composition B f g p q hf hg
  have b := reverse_composition B g f q p hg hf
  constructor
  · intro h x y
    exact (b x y).symm.trans ((h x y).symm.trans (a x y))
  · intro h x y
    exact (a x y).trans ((h x y).symm.trans (b x y).symm)

/-- For a pairing separating both variables, third slots are not necessary:
the necessary and sufficient test is commutation of the two adjoint updates. -/
theorem separated_commutation_iff
    (B : X → S → W)
    (leftSep : ∀ ⦃a b : X⦄, (∀ y, B a y = B b y) → a = b)
    (rightSep : ∀ ⦃a b : S⦄, (∀ x, B x a = B x b) → a = b)
    (f g : X → X) (p q : S → S)
    (hf : ∀ x y, B (f x) y = B x (p y))
    (hg : ∀ x y, B (g x) y = B x (q y)) :
    (∀ x, f (g x) = g (f x)) ↔ (∀ y, p (q y) = q (p y)) := by
  have e := observable_commutation_iff B f g p q hf hg
  constructor
  · intro h y
    apply rightSep
    intro x
    exact e.mp (fun x' y' => congrArg (fun a => B a y') (h x')) x y
  · intro h x
    apply leftSep
    intro y
    exact e.mpr (fun x' y' => congrArg (B x') (h y')) x y

#print axioms reverse_composition
#print axioms observable_commutation_iff
#print axioms separated_commutation_iff

end Cycle14.ContextTransfer

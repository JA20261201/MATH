import Std

/-!
# Cross-slot commutation, and the necessity of a third transfer slot

An algebra-free form of the centroid step in Critical-Symmetry-Breaking.
Distinct slot types and arbitrary output are allowed. In particular the
remaining arguments of a tensor can be absorbed into its output type.
No permutation invariance is assumed in this module. Deriving the two
transfer identities from the permutation in the paper is a separate step.
-/

namespace Cycle14.SlotTransfer

universe u v w t

variable {X : Type u} {Y : Type v} {Z : Type w} {W : Sort t}

/-- Inputs indistinguishable by every contraction against slots two and three. -/
def SameSlice (B : X → Y → Z → W) (a b : X) : Prop :=
  ∀ y z, B a y z = B b y z

/-- First-slot conciseness in point-separation form; no subtraction required. -/
def SeparatesFirst (B : X → Y → Z → W) : Prop :=
  ∀ ⦃a b : X⦄, SameSlice B a b → a = b

theorem separatesFirst_iff_curried_injective (B : X → Y → Z → W) :
    SeparatesFirst B ↔ (∀ ⦃a b : X⦄, B a = B b → a = b) := by
  constructor
  · intro h a b e
    apply h
    intro y z
    exact congrArg (fun k : Y → Z → W => k y z) e
  · intro h a b e
    apply h
    exact funext (fun y => funext (fun z => e y z))

/-- The operators need only transfer to *different* auxiliary slots.
No separation, additivity, field, or finite dimensionality is required. -/
theorem commute_mod_slice
    (B : X → Y → Z → W) (f g : X → X) (p : Y → Y) (q : Z → Z)
    (hf : ∀ x y z, B (f x) y z = B x (p y) z)
    (hg : ∀ x y z, B (g x) y z = B x y (q z)) (x : X) :
    SameSlice B (f (g x)) (g (f x)) := by
  intro y z
  calc
    B (f (g x)) y z = B (g x) (p y) z := hf (g x) y z
    _ = B x (p y) (q z) := hg x (p y) z
    _ = B (f x) y (q z) := (hf x y (q z)).symm
    _ = B (g (f x)) y z := (hg (f x) y z).symm

/-- First-slot injectivity upgrades equality of all slices to commutation. -/
theorem commute_of_transfers
    (B : X → Y → Z → W) (hs : SeparatesFirst B)
    (f g : X → X) (p : Y → Y) (q : Z → Z)
    (hf : ∀ x y z, B (f x) y z = B x (p y) z)
    (hg : ∀ x y z, B (g x) y z = B x y (q z)) (x : X) :
    f (g x) = g (f x) :=
  hs (commute_mod_slice B f g p q hf hg x)

/-- The transference also descends to equality of indistinguishable inputs. -/
theorem preserves_slice_left
    (B : X → Y → Z → W) (f : X → X) (p : Y → Y)
    (hf : ∀ x y z, B (f x) y z = B x (p y) z)
    {a b : X} (h : SameSlice B a b) : SameSlice B (f a) (f b) := by
  intro y z
  exact (hf a y z).trans ((h (p y) z).trans (hf b y z).symm)

theorem preserves_slice_right
    (B : X → Y → Z → W) (g : X → X) (q : Z → Z)
    (hg : ∀ x y z, B (g x) y z = B x y (q z))
    {a b : X} (h : SameSlice B a b) : SameSlice B (g a) (g b) := by
  intro y z
  exact (hg a y z).trans ((h y (q z)).trans (hg b y z).symm)

namespace TwoSlotControl

abbrev Plane := Int × Int

/-- A genuine integer trilinear form on Z² × Z² × Z. -/
def form (x y : Plane) (z : Int) : Int := (x.1 * y.1 + x.2 * y.2) * z
def proj (x : Plane) : Plane := (x.1, 0)
def swap (x : Plane) : Plane := (x.2, x.1)

theorem form_separates : SeparatesFirst form := by
  intro a b h
  have h₁ := h ((1, 0) : Plane) 1
  have h₂ := h ((0, 1) : Plane) 1
  apply Prod.ext
  · simpa [form] using h₁
  · simpa [form] using h₂

theorem proj_transfer (x y : Plane) (z : Int) :
    form (proj x) y z = form x (proj y) z := by
  simp [form, proj]

theorem swap_transfer (x y : Plane) (z : Int) :
    form (swap x) y z = form x (swap y) z := by
  unfold form swap
  exact congrArg (fun k : Int => k * z) (Int.add_comm _ _)

/-- Both operators move to the *same* auxiliary slot but do not commute. -/
theorem not_commuting :
    proj (swap ((1, 0) : Plane)) ≠ swap (proj ((1, 0) : Plane)) := by decide

end TwoSlotControl

#print axioms commute_mod_slice
#print axioms commute_of_transfers
#print axioms separatesFirst_iff_curried_injective
#print axioms preserves_slice_left
#print axioms preserves_slice_right
#print axioms TwoSlotControl.form_separates
#print axioms TwoSlotControl.proj_transfer
#print axioms TwoSlotControl.swap_transfer
#print axioms TwoSlotControl.not_commuting

end Cycle14.SlotTransfer


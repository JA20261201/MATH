import Std

/-! The finite partition-count argument in the gluing estimate, without
Mathlib. For a decreasing list of row lengths, the first t rows occupy
exactly min(t,h_i) boxes in column i. -/
namespace Cycle18.GluingBoxes

def above (a : Nat) : List Nat → Nat
  | [] => 0
  | x::xs => (if a < x then 1 else 0) + above a xs

def boxes (p : Nat) : List Nat → Nat
  | [] => 0
  | x::xs => min p x + boxes p xs

def layers (t : Nat) (xs : List Nat) : Nat → Nat
  | 0 => 0
  | p+1 => layers t xs p + min t (above p xs)

theorem noAbove (a : Nat) (xs : List Nat) (h : ∀ x ∈ xs, x ≤ a) :
    above a xs = 0 := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    have hx := h x (by simp)
    have ht : ∀ y ∈ xs, y ≤ a := fun y hy => h y (by simp [hy])
    simp [above, Nat.not_lt.mpr hx, ih ht]

theorem above_take (a t : Nat) (xs : List Nat) (hs : xs.Pairwise (· ≥ ·)) :
    above a (xs.take t) = min t (above a xs) := by
  induction xs generalizing t with
  | nil => simp [above]
  | cons x xs ih =>
    obtain ⟨hx,ht⟩ := List.pairwise_cons.mp hs
    cases t with
    | zero => simp [above]
    | succ t =>
      by_cases h : a<x
      · simp only [List.take_succ_cons, above, ite_eq_left h, ih t ht]
        omega
      · have hz := noAbove a xs (fun y hy => Nat.le_trans (hx y hy) (Nat.le_of_not_gt h))
        simp [List.take_succ_cons, above, h, ih t ht, hz]

theorem boxes_zero (xs : List Nat) : boxes 0 xs = 0 := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp [boxes,ih]

theorem boxes_succ (p : Nat) (xs : List Nat) :
    boxes (p+1) xs = boxes p xs + above p xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp only [boxes,above,ih]
    split <;> omega

theorem ferrers (p t : Nat) (xs : List Nat) (hs : xs.Pairwise (· ≥ ·)) :
    layers t xs p = boxes p (xs.take t) := by
  induction p with
  | zero => exact (boxes_zero _).symm
  | succ p ih =>
    rw [layers,ih,boxes_succ,above_take p t xs hs]

#print axioms above_take
#print axioms boxes_succ
#print axioms ferrers
end Cycle18.GluingBoxes


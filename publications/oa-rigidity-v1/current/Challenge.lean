import Mathlib.Basic.Complex.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Pi
import Mathlib.Order.Bounds.Defs
import Mathlib.Data.Fintype.BigOperators

/-! A reviewer-facing statement of the two simultaneous-cut theorems.
It refers to ONE complex tensor and ONE shared pair of errors, and to ordinary
complex CP decompositions, not to independent matrix-rank tests on each cut.
The witnesses and universal lower bound are expressed as a least element.
No new conjecture or improvement of the published threshold is asserted here. -/

noncomputable section
open scoped BigOperators

namespace OACutChallenge
universe u
abbrev Word (k : ℕ) (α : Type u) := Fin (2*k) → α
abbrev Tensor (k : ℕ) (α : Type u) := Word k α → ℂ
variable {α : Type u} {k : ℕ}
abbrev Code (T : Word k α → Prop) := {w // T w}
abbrev Cut (k : ℕ) := {S : Finset (Fin (2*k)) // S.card = k}

def IsFullOA (T : Word k α → Prop) : Prop :=
  ∀ c : Cut k, Function.Bijective
    (fun w : Code T => fun i : c.val => w.val i.val)

def ProjectionInjective (T : Word k α → Prop) : Prop :=
  ∀ ⦃x y : Word k α⦄, T x → T y → ∀ S : Finset (Fin (2*k)),
    S.card = k → (∀ i ∈ S, x i = y i) → x = y

def indicator (T : Word k α → Prop) : Tensor k α := by
  classical
  exact fun w => if T w then 1 else 0

def CPAtMost (A : Tensor k α) (r : ℕ) : Prop :=
  ∃ f : Fin r → Fin (2*k) → α → ℂ, ∀ w : Word k α,
    A w = ∑ t : Fin r, ∏ i : Fin (2*k), f t i (w i)

variable [Fintype α]

/-- Z encodes the exact d-grid; B is the unrestricted integer lift; E is a
single complex perturbation under a strict squared Frobenius budget. -/
def Budget (T : Word k α → Prop) (d Q : ℤ) (cap : ℝ) (A : Tensor k α) : Prop :=
  ∃ (Z B : Word k α → ℤ) (E : Word k α → ℂ),
    (∀ w, (Z w : ℂ) = (d : ℂ) * A w) ∧
    (∀ w, A w = indicator T w + (Q : ℂ) * (B w : ℂ) + E w) ∧
    (d : ℝ)^2 * (∑ w, Complex.normSq (E w)) < cap

/-- Feasibility of a length-r sum of separable complex tensors. -/
def Feasible (T : Word k α → Prop) (d Q : ℤ) (cap : ℝ) : Set ℕ :=
  {r | ∃ A : Tensor k α, Budget T d Q cap A ∧ CPAtMost A r}

/-- The strict two-error threshold for arbitrary finite high-distance
partial arrays. A common admissible tensor attains the number of codewords. -/
def PartialTwo : Prop :=
  ∀ {α : Type u} [Fintype α] {k : ℕ} {T : Word k α → Prop} [Fintype (Code T)],
    2 ≤ k → ProjectionInjective T → ∀ {m d Q : ℤ},
    2 ≤ m → d ≠ 0 → m ∣ d → m*d ∣ Q →
    IsLeast (Feasible T d Q 3) (Fintype.card (Code T))

/-- If the grid loses at least one base-m digit, two errors cannot lower
the minimum CP rank of a full orthogonal array. -/
def FullTwo : Prop :=
  ∀ {α : Type u} [Fintype α] {k : ℕ} {T : Word k α → Prop},
    2 ≤ k → IsFullOA T → ∀ {m : ℤ}, 2 ≤ m → ∀ {b q : ℕ}, 1 ≤ b → b < q →
    IsLeast (Feasible T (m^b) (m^q) 3) (Fintype.card α ^ k)

/-- For up to three errors and a partial array, strengthen the divisibility
condition. Existence of a minimizer is part of the conclusion. -/
def PartialThree : Prop :=
  ∀ {α : Type u} [Fintype α] {k : ℕ} {T : Word k α → Prop} [Fintype (Code T)],
    2 ≤ k → ProjectionInjective T → ∀ {m d Q : ℤ},
    2 ≤ m → d ≠ 0 → m ∣ d → m*d^2 ∣ Q →
    IsLeast (Feasible T d Q 4) (Fintype.card (Code T))

/-- In the full-array case the minimum is exactly |α|^k. The base can be composite. -/
def FullThree : Prop :=
  ∀ {α : Type u} [Fintype α] {k : ℕ} {T : Word k α → Prop},
    2 ≤ k → IsFullOA T → ∀ {m : ℤ}, 2 ≤ m → ∀ {b q : ℕ}, 1 ≤ b → 2*b < q →
    IsLeast (Feasible T (m^b) (m^q) 4) (Fintype.card α ^ k)

end OACutChallenge

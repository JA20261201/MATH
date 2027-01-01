import Std

namespace SeparatorPurity
open Lean.Grind

variable {F : Type} [Field F]

/-- Genuine finite sums over the supplied list, including multiplicities. -/
def fsum {I : Type} (xs : List I) (f : I → F) : F :=
  (xs.map f).sum

theorem fsum_congr {I : Type} (xs : List I) (f g : I → F)
    (h : ∀ i ∈ xs, f i = g i) : fsum xs f = fsum xs g := by
  unfold fsum
  exact congrArg List.sum (List.map_congr_left h)

theorem fsum_scale {I : Type} (xs : List I) (f : I → F) (a : F) :
    fsum xs (fun i => a*f i) = a*fsum xs f := by
  induction xs with
  | nil =>
    simp [fsum,Semiring.mul_zero]
  | cons i rest ih =>
    change a*f i + fsum rest (fun j => a*f j) = a*(f i+fsum rest f)
    rw [ih]
    grind

theorem fsum_add {I : Type} (xs : List I) (f g : I → F) :
    fsum xs (fun i => f i+g i) = fsum xs f + fsum xs g := by
  induction xs with
  | nil => simp [fsum]; grind
  | cons i rest ih =>
    change f i+g i+fsum rest (fun j => f j+g j) =
      f i+fsum rest f+(g i+fsum rest g)
    rw [ih]
    grind

theorem fsum_swap {I J : Type} (xs : List I) (ys : List J) (f : I → J → F) :
    fsum xs (fun i => fsum ys (f i)) =
      fsum ys (fun j => fsum xs (fun i => f i j)) := by
  induction xs with
  | nil =>
    change 0 = fsum ys (fun _ => 0)
    induction ys with
    | nil => rfl
    | cons j rest ih =>
      change 0 = (0:F)+fsum rest (fun _ => 0)
      rw [← ih]
      grind
  | cons i rest ih =>
    change fsum ys (f i)+fsum rest (fun s => fsum ys (f s)) =
      fsum ys (fun j => f i j+fsum rest (fun s => f s j))
    rw [ih,fsum_add]

/-- The normalized weighted evaluation of a row on a genuine finite
list of choices for the other slots. -/
def test {Y : Type} (choices : List Y) (weight : Y → F) (a : Y → F) : F :=
  fsum choices (fun y => weight y*a y)

theorem test_scale {Y : Type} (choices : List Y) (weight a : Y → F) (b : F) :
    test choices weight (fun y => b*a y) = b*test choices weight a := by
  unfold test
  rw [← fsum_scale]
  apply fsum_congr
  intro y _
  grind

/-- Push the finite separating test through the component sum and scalar
factor at the remaining slot. The same row identity must hold for
every actual tuple in the test, not merely a presumed contracted row. -/
theorem test_components {C X Y : Type} (components : List C) (choices : List Y)
    (weight : Y → F) (scalar : C → X → F)
    (remaining : C → Y → F) (x : X) :
    test choices weight
      (fun y => fsum components (fun c => scalar c x*remaining c y)) =
      fsum components (fun c => scalar c x*test choices weight (remaining c)) := by
  unfold test
  calc
    _ = fsum choices (fun y =>
          fsum components (fun c => weight y*(scalar c x*remaining c y))) := by
      apply fsum_congr
      intro y _
      rw [fsum_scale]
    _ = fsum components (fun c =>
          fsum choices (fun y => weight y*(scalar c x*remaining c y))) :=
      fsum_swap choices components _
    _ = _ := by
      apply fsum_congr
      intro c _
      exact test_scale choices weight (remaining c) (scalar c x)

theorem fsum_zero {C : Type} (xs : List C) :
    fsum xs (fun _ => (0:F)) = 0 := by
  induction xs with
  | nil => rfl
  | cons x rest ih =>
    change (0:F)+fsum rest (fun _ => 0) = 0
    rw [ih]
    grind

/-- The one nonzero component survives an actual duplicate-free sum. -/
theorem fsum_unique {C : Type} (components : List C) (hn : components.Nodup)
    (c : C) (hc : c ∈ components) (f : C → F)
    (hz : ∀ d ∈ components, d ≠ c → f d = 0) :
    fsum components f = f c := by
  induction components with
  | nil => simp at hc
  | cons d ds ih =>
    have hn' := List.nodup_cons.mp hn
    change f d+fsum ds f = f c
    by_cases hd : d = c
    · subst d
      have hzero : fsum ds f = 0 := by
        calc
          _ = fsum ds (fun _ => (0:F)) := by
            apply fsum_congr
            intro e he
            apply hz e (by simp [he])
            intro heq
            exact hn'.1 (heq ▸ he)
          _ = 0 := fsum_zero ds
      rw [hzero]
      grind
    · have htail : c ∈ ds := (List.mem_cons.mp hc).resolve_left (Ne.symm hd)
      rw [hz d (by simp) hd,ih hn'.2 htail (fun e he => hz e (by simp [he]))]
      grind

/-- The row of a diagonal tensor obtained from all but one slot. -/
def targetProduct {J X : Type} (slots : List J) (coordinate : J → X → F)
    (tuple : J → X) : F :=
  (slots.map (fun j => coordinate j (tuple j))).prod

/-- Apply a finite normalized separating test to the actual original
row equations. If every other component has zero tested coefficient,
the surviving component's remaining scalar column is a nonzero
multiple of the diagonal coordinate. No proportionality or inverse
matrix is assumed. The remaining functions may be arbitrary; this
includes the ordered multilinear evaluations in the application. -/
theorem proportional_scalar {C J X : Type} (components : List C)
    (hn : components.Nodup) (c : C) (hc : c ∈ components)
    (slots : List J) (restCoord : J → X → F)
    (choices : List (J → X)) (weight : (J → X) → F)
    (coord : X → F) (x0 : X) (hx0 : coord x0 = 1)
    (scalar : C → X → F) (remaining : C → (J → X) → F)
    (identity : ∀ x y, coord x*targetProduct slots restCoord y =
        fsum components (fun d => scalar d x*remaining d y))
    (htarget : test choices weight (targetProduct slots restCoord) = 1)
    (hsep : ∀ d ∈ components, d ≠ c → test choices weight (remaining d) = 0) :
    ∃ a : F, a ≠ 0 ∧ ∀ x, scalar c x = a*coord x := by
  let alpha := test choices weight (remaining c)
  have hrow (x : X) : coord x = scalar c x*alpha := by
    have he : test choices weight (fun y => coord x*targetProduct slots restCoord y) =
        test choices weight (fun y =>
          fsum components (fun d => scalar d x*remaining d y)) := by
      apply congrArg (test choices weight)
      funext y
      exact identity x y
    rw [test_scale,htarget,Semiring.mul_one,test_components] at he
    rw [fsum_unique components hn c hc _ (fun d hd hdc => by
      rw [hsep d hd hdc,Semiring.mul_zero])] at he
    exact he
  have hprod : (1:F) = scalar c x0*alpha := hx0.symm.trans (hrow x0)
  have ha : alpha ≠ 0 := by
    intro he
    rw [he,Semiring.mul_zero] at hprod
    exact Field.zero_ne_one hprod.symm
  have hinv := Field.mul_inv_cancel ha
  refine ⟨alpha⁻¹, ?_, ?_⟩
  · intro he
    rw [he,Semiring.mul_zero] at hinv
    exact Field.zero_ne_one hinv
  · intro x
    have he := hrow x
    calc
      scalar c x = (scalar c x)*(alpha*alpha⁻¹) := by rw [hinv,Semiring.mul_one]
      _ = (scalar c x*alpha)*alpha⁻¹ := by rw [Semiring.mul_assoc]
      _ = alpha⁻¹*coord x := by rw [← he]; grind

#print axioms SeparatorPurity.fsum_congr
#print axioms SeparatorPurity.fsum_scale
#print axioms SeparatorPurity.fsum_add
#print axioms SeparatorPurity.fsum_swap
#print axioms SeparatorPurity.test_scale
#print axioms SeparatorPurity.test_components
#print axioms SeparatorPurity.fsum_zero
#print axioms SeparatorPurity.fsum_unique
#print axioms SeparatorPurity.proportional_scalar

end SeparatorPurity

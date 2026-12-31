import Cycle14DiagonalCentroid

/-! A cyclic contraction preserves separation in an untouched slot.
This proves Step 3 from explicit, algebraic inputs, not from hypotheses
asserting full diagonal support. It does not derive cyclicity or the
integral critical flag from the analytic height bounds. -/
namespace Cycle15Cyclic
open Cycle14Diagonal

abbrev V (d : Nat) := Fin d → Rat
def vz (d : Nat) : V d := fun _ => 0
def plus {d} (a b : V d) : V d := fun i => a i + b i
def scale {d} (k : Rat) (a : V d) : V d := fun i => k * a i

/-- Smallest rational subspace containing the anchor and closed under N.
For linear N this is exactly the span of its orbit of the anchor. -/
inductive Generated {d} (N : V d → V d) (v : V d) : V d → Prop where
  | anchor : Generated N v v
  | zero : Generated N v (vz d)
  | plus {x y} : Generated N v x → Generated N v y → Generated N v (plus x y)
  | scale (k : Rat) {x} : Generated N v x → Generated N v (scale k x)
  | step {x} : Generated N v x → Generated N v (N x)

def orbitSum {d} (N : V d → V d) (v : V d) : List (Rat × Nat) → V d
  | [] => vz d
  | (k,j)::xs => plus (scale k (iter N j v)) (orbitSum N v xs)

theorem generated_iter {d} (N : V d → V d) (v : V d) (j : Nat) :
    Generated N v (iter N j v) := by
  induction j with
  | zero => exact .anchor
  | succ j ih => exact .step ih

theorem generated_orbitSum {d} (N : V d → V d) (v : V d) (xs : List (Rat × Nat)) :
    Generated N v (orbitSum N v xs) := by
  induction xs with
  | nil => exact .zero
  | cons a xs ih => exact .plus (.scale _ (generated_iter _ _ _)) ih

theorem generated_of_orbitSpans {d} (N : V d → V d) (v : V d)
    (hc : ∀ x, ∃ xs, orbitSum N v xs = x) (x : V d) : Generated N v x := by
  obtain ⟨xs,hxs⟩ := hc x
  exact hxs ▸ generated_orbitSum N v xs

/-- No symmetry, linearity in the tested slot, or equal slot dimensions
is needed for this propagation step. -/
structure FirstLinear {d} {Y Z C : Type} (B : V d → Y → Z → C → Rat) : Prop where
  map_zero : ∀ y z c, B (vz d) y z c = 0
  map_add : ∀ x x' y z c, B (plus x x') y z c = B x y z c + B x' y z c
  map_smul : ∀ k x y z c, B (scale k x) y z c = k * B x y z c

theorem propagate {d} {Y Z C : Type} {B : V d → Y → Z → C → Rat}
    {N : V d → V d} {M : Z → Z} {v : V d} (hl : FirstLinear B)
    (hmove : ∀ x y z c, B (N x) y z c = B x y (M z) c)
    {y y' : Y} (hv : ∀ z c, B v y z c = B v y' z c)
    {x : V d} (hx : Generated N v x) : ∀ z c, B x y z c = B x y' z c := by
  induction hx with
  | anchor => exact hv
  | zero => intro z c; rw [hl.map_zero, hl.map_zero]
  | plus _ _ ih₁ ih₂ => intro z c; rw [hl.map_add, hl.map_add, ih₁ z c, ih₂ z c]
  | scale k _ ih => intro z c; rw [hl.map_smul, hl.map_smul, ih z c]
  | step _ ih => intro z c; rw [hmove, hmove, ih (M z) c]

theorem cyclic_contraction_separates {d} {Y Z C : Type} {B : V d → Y → Z → C → Rat}
    {N : V d → V d} {M : Z → Z} {v : V d} (hl : FirstLinear B)
    (hmove : ∀ x y z c, B (N x) y z c = B x y (M z) c)
    (hgen : ∀ x, Generated N v x)
    (hsep : ∀ y y', (∀ x z c, B x y z c = B x y' z c) → y = y')
    {y y' : Y} (hv : ∀ z c, B v y z c = B v y' z c) : y = y' :=
  hsep y y' (fun x => propagate hl hmove hv (hgen x))

abbrev Tail (d m : Nat) := V d × { u : List (V d) // u.length = m }

private theorem missing_coordinate {d} {w : V d} {j : Fin d} (hj : w j = 0)
    (z t : V d) (u : List (V d)) :
    form w (basis j) z t u = form w (vz d) z t u := by
  unfold form
  apply congrArg (finSum _)
  funext i
  by_cases h : i = j
  · subst i; simp [hj, vz]
  · simp [basis,h,vz]

/-- A diagonal contraction at a cyclic vector of a second-slot concise
form has no missing coordinates. The tail is exactly the prescribed arity. -/
theorem fullSupport {d m} {B : V d → V d → V d → Tail d m → Rat}
    {N : V d → V d} {v w : V d} (hl : FirstLinear B)
    (hm13 : ∀ x y z c, B (N x) y z c = B x y (N z) c)
    (hgen : ∀ x, Generated N v x)
    (hsep : ∀ y y', (∀ x z c, B x y z c = B x y' z c) → y = y')
    (hs : ∀ y z (c : Tail d m), B v y z c = form w y z c.1 c.2.1) :
    ∀ j, w j ≠ 0 := by
  intro j hj
  have he : (basis j : V d) = vz d := by
    apply cyclic_contraction_separates hl hm13 hgen hsep
    intro z c
    rw [hs, hs]
    exact missing_coordinate hj z c.1 c.2.1
  have bad := congrFun he j
  simp [basis, vz] at bad

/-- The complete algebraic obstruction for order ≥4 from a cyclic anchor.
The numerical estimates giving existence of that anchor are separate. -/
theorem algebraic_obstruction {d m} {B : V d → V d → V d → Tail d m → Rat}
    {N : V d → V d} {v w : V d} (hl : FirstLinear B)
    (hm12 : ∀ x y z c, B (N x) y z c = B x (N y) z c)
    (hm13 : ∀ x y z c, B (N x) y z c = B x y (N z) c)
    (hgen : ∀ x, Generated N v x)
    (hsep : ∀ y y', (∀ x z c, B x y z c = B x y' z c) → y = y')
    (hs : ∀ y z (c : Tail d m), B v y z c = form w y z c.1 c.2.1)
    (hn : ∃ n, ∀ x, iter N n x = (fun _ => 0)) : N = (fun _ _ => 0) := by
  have hw := fullSupport hl hm13 hgen hsep hs
  apply nilpotent_fullSupport_zero (m := m) hw _ hn
  intro y z t u hu
  let c : Tail d m := (t, ⟨u,hu⟩)
  exact (hs (N y) z c).symm.trans
    (((hm12 v y z c).symm.trans (hm13 v y z c)).trans (hs y (N z) c))

#print axioms generated_iter
#print axioms generated_orbitSum
#print axioms generated_of_orbitSpans
#print axioms propagate
#print axioms cyclic_contraction_separates
#print axioms fullSupport
#print axioms algebraic_obstruction
end Cycle15Cyclic

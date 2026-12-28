import Cycle15CyclicSupport

/-! Cubic target: high powers of a transferable nilpotent have totally
isotropic image for the diagonal bilinear contraction. This is the
algebraic antisymmetry obstruction, not the construction of the critical
flag or the computation of the Witt index from a rank certificate. -/
namespace Cycle15Cubic
open Cycle14Diagonal Cycle15Cyclic

def pairing {d} (w x y : V d) : Rat := finSum d (fun i => w i * x i * y i)

private theorem fsum_zero (d : Nat) : finSum d (fun _ => (0 : Rat)) = 0 := by
  induction d with
  | zero => rfl
  | succ n ih => simp [finSum, ih, Lean.Grind.Semiring.add_zero]

private theorem fsum_multiply (d : Nat) (f : Fin d → Rat) (k : Rat) :
    finSum d (fun i => k * f i) = k * finSum d f := by
  induction d with
  | zero => simp [finSum]
  | succ n ih =>
    change k * f 0 + finSum n (fun i => k * f i.succ) =
      k * (f 0 + finSum n (fun i => f i.succ))
    rw [ih]; grind

theorem pairing_zero_left {d} (w y : V d) : pairing w (vz d) y = 0 := by
  simp [pairing, vz, fsum_zero]

theorem pairing_scale {d} (w x y : V d) (k l : Rat) :
    pairing w (scale k x) (scale l y) = (k*l) * pairing w x y := by
  unfold pairing scale
  rw [← fsum_multiply]
  apply congrArg (finSum d)
  funext i; grind

theorem iterate_add {d} (N : V d → V d) (j k : Nat) (x : V d) :
    iter N (j+k) x = iter N k (iter N j x) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [Nat.add_succ, iter, ih]; rfl

theorem transfer_iter {d} {w : V d} {N : V d → V d}
    (hm : ∀ x y, pairing w (N x) y = pairing w x (N y))
    (j : Nat) (x y : V d) : pairing w (iter N j x) y = pairing w x (iter N j y) := by
  induction j generalizing x y with
  | zero => rfl
  | succ j ih =>
    calc
      pairing w (iter N (j+1) x) y = pairing w (iter N j x) (N y) := hm _ _
      _ = pairing w x (iter N j (N y)) := ih _ _
      _ = pairing w x (iter N (j+1) y) := by
        have h := iterate_add N 1 j y
        rw [Nat.add_comm] at h
        exact congrArg (pairing w x) h.symm

theorem high_powers_orthogonal {d} {w : V d} {N : V d → V d} {D : Nat}
    (hm : ∀ x y, pairing w (N x) y = pairing w x (N y))
    (hn : ∀ x, iter N D x = vz d)
    (a b : Nat) (h : D ≤ a+b) (x y : V d) :
    pairing w (iter N a x) (iter N b y) = 0 := by
  rw [← transfer_iter hm b, ← iterate_add]
  have e : a+b = (a+b-D)+D := by omega
  rw [e,iterate_add N _ D,hn,pairing_zero_left]

/-- All rational multiples of terminal-orbit vectors are isotropic; for a
regular flag with D≥2 this applies to the socle h ∈ ℚ·N^(D-1)v. -/
theorem socle_isotropic {d} {w : V d} {N : V d → V d} {D : Nat}
    (hm : ∀ x y, pairing w (N x) y = pairing w x (N y))
    (hn : ∀ x, iter N D x = vz d) (hD : 2 ≤ D)
    (v : V d) (c : Rat) :
    pairing w (scale c (iter N (D-1) v)) (scale c (iter N (D-1) v)) = 0 := by
  rw [pairing_scale, high_powers_orthogonal hm hn _ _ (by omega)]
  simp

/-- Substituting the actual critical-limit relation a_i=-d_i·h_i
turns isotropy of h into the asserted rational diagonal cubic equation. -/
theorem socle_cubic_vanishes {d} {w weights h : V d} {N : V d → V d} {D : Nat}
    (hm : ∀ x y, pairing w (N x) y = pairing w x (N y))
    (hn : ∀ x, iter N D x = vz d) (hD : 2 ≤ D)
    (v : V d) (c : Rat) (hh : h = scale c (iter N (D-1) v))
    (hw : ∀ i, w i = -(weights i * h i)) :
    finSum d (fun i => weights i * h i * h i * h i) = 0 := by
  have hi : pairing w h h = 0 := hh ▸ socle_isotropic hm hn hD v c
  have e : pairing w h h = (-1) * finSum d (fun i => weights i * h i * h i * h i) := by
    unfold pairing
    rw [← fsum_multiply]
    apply congrArg (finSum d)
    funext i; rw [hw]; grind
  rw [e] at hi; grind

#print axioms pairing_zero_left
#print axioms pairing_scale
#print axioms iterate_add
#print axioms transfer_iter
#print axioms high_powers_orthogonal
#print axioms socle_isotropic
#print axioms socle_cubic_vanishes
end Cycle15Cubic

import Solution
import CHFiniteTransfer

/-!
# Directed triangles at finite orders

The density theorem is Anders Houlberg's CH96a.exists_directed_triangle.
See check.sh for the pinned Lean 4.36.0 build. The product argument and
finite arithmetic are in CHPower and CHFiniteTransfer respectively.
-/

open Finset
open scoped Classical
noncomputable section
namespace CH

theorem bound96a : Forcing 16933 50000 := by
  apply forcing_fin
  intro n hn E o deg
  apply CH96a.exists_directed_triangle n hn E o
  intro i
  have le : (16933:ℝ)*(n:ℝ) ≤ 50000 * ({j : Fin n | E i j}.ncard : ℝ) := by
    exact_mod_cast deg i
  linarith

variable {A : Type} {G : A → A → Prop} {W : Finset A}

/-- The shifted threshold is strict, including when the denominator divides n-1. -/
theorem triangle_shifted {d : ℕ} (ne : W.Nonempty) (o : Oriented G W)
    (deg : ∀ v ∈ W, d ≤ (out G W v).card) (close : 16933*(W.card-1) < 50000*d) :
    ¬ Free G W :=
  forcing_shift bound96a A G W d ne o deg close

theorem triangle_finite (ne : W.Nonempty) (o : Oriented G W)
    (deg : ∀ v ∈ W, W.card ≤ 3*(out G W v).card) (size : InRange W.card) :
    ¬ Free G W :=
  finite_transfer bound96a ne o deg size

theorem triangle_65 (ne : W.Nonempty) (o : Oriented G W)
    (deg : ∀ v ∈ W, W.card ≤ 3*(out G W v).card) (size : W.card ≤ 65) :
    ¬ Free G W :=
  triangle_finite ne o deg (.inl size)

/-- This includes three copies of any 16-vertex interior with arbitrary cross arcs. -/
theorem triangle_48 (size : W.card = 48) (o : Oriented G W)
    (deg : ∀ v ∈ W, 16 ≤ (out G W v).card) : ¬ Free G W :=
  triangle_65 (card_pos.mp (by omega)) o (fun v hv => by have := deg v hv; omega) (by omega)

end CH

#print axioms CH.bound96a
#print axioms CH.triangle_shifted
#print axioms CH.triangle_finite
#print axioms CH.triangle_65
#print axioms CH.triangle_48

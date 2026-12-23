import CHPrime
import Mathlib.Algebra.Group.Fin.Basic

/-!
# A transitive part need not expand by its degree

On four cyclically ordered fibers put a directed four-cycle in each fiber
and all arcs to the next fiber. The degree is five, but the boundary of a
whole fiber consists of just the four vertices of the next one.
-/

open Finset
open scoped Classical
noncomputable section
namespace CH.Example

/-- The lexicographic product of a directed four-cycle with itself. -/
def fiberEdge (x y : Fin 4 × Fin 4) : Prop :=
  y.1 = x.1 + 1 ∨ (y.1 = x.1 ∧ y.2 = x.2 + 1)

private theorem fiber_vt : VT fiberEdge univ := by
  intro x _ y _
  let a := y.1 - x.1
  let b := y.2 - x.2
  let e := (Equiv.addLeft a).prodCongr (Equiv.addLeft b)
  refine ⟨e,?_,fun v => by simp,?_⟩
  · change (a + x.1, b + x.2) = y
    simp [a,b]
  intro u _ v _
  change (a + v.1 = a + u.1 + 1 ∨
    (a + v.1 = a + u.1 ∧ b + v.2 = b + u.2 + 1)) ↔ fiberEdge u v
  simp only [add_assoc, add_left_cancel_iff, fiberEdge]

/-- A closed walk of three weak forward steps modulo four is constant. -/
private theorem short_walk : ∀ a b c : Fin 4,
    (b = a + 1 ∨ b = a) → (c = b + 1 ∨ c = b) → (a = c + 1 ∨ a = c) → b = a := by
  decide

private theorem first_step {x y : Fin 4 × Fin 4} (h : fiberEdge x y) :
    y.1 = x.1 + 1 ∨ y.1 = x.1 := h.imp_right And.left

private theorem second_step {x y : Fin 4 × Fin 4} (h : fiberEdge x y) (e : y.1 = x.1) :
    y.2 = x.2 + 1 := by
  have ne : ∀ i : Fin 4, i ≠ i+1 := by decide
  exact (h.resolve_left (fun d => ne _ (e.symm.trans d))).2

private theorem fiber_oriented : Oriented fiberEdge univ := by
  intro x _ y _ h k
  have yx := short_walk _ _ _ (first_step h) (first_step k) (Or.inr rfl)
  have a := second_step h yx
  have b := second_step k yx.symm
  have impossible : ∀ i j : Fin 4, j = i+1 → i ≠ j+1 := by decide
  exact impossible _ _ a b

private theorem fiber_free : Free fiberEdge univ := by
  intro x _ y _ z _ h k l
  have yx := short_walk _ _ _ (first_step h) (first_step k) (first_step l)
  have zy := short_walk _ _ _ (first_step k) (first_step l) (first_step h)
  have a := second_step h yx
  have b := second_step k zy
  have c := second_step l (zy.trans yx).symm
  have impossible : ∀ i j k : Fin 4, j = i+1 → k = j+1 → i ≠ k+1 := by decide
  exact impossible _ _ _ a b c

private theorem fiber_reg : Reg fiberEdge univ 5 := by
  obtain ⟨r,g⟩ := fiber_vt.reg
  have eq : out fiberEdge univ (0,0) = insert (0,1) ({1} ×ˢ (univ : Finset (Fin 4))) := by
    ext x
    simp [out, fiberEdge, Prod.ext_iff]
    rw [or_comm]
    exact or_congr Iff.rfl eq_comm
  have deg := (g (0,0) (mem_univ _)).1
  rw [eq, card_insert_of_notMem (by simp), card_product, card_singleton,
    card_univ, Fintype.card_fin] at deg
  exact (show r = 5 by omega) ▸ g

/-- The 16-vertex transitive triangle-free example has degree five and
fails the expansion hypothesis at the fiber with first coordinate zero. -/
theorem nonexpanding : Oriented fiberEdge univ ∧ Free fiberEdge univ ∧
    VT fiberEdge univ ∧ Reg fiberEdge univ 5 ∧
    (univ : Finset (Fin 4 × Fin 4)).card = 16 ∧ ¬ Expands fiberEdge univ 5 := by
  have size : (univ : Finset (Fin 4 × Fin 4)).card = 16 := by
    rw [card_univ, Fintype.card_prod, Fintype.card_fin]
  refine ⟨fiber_oriented, fiber_free, fiber_vt, fiber_reg, size, ?_⟩
  let F : Fin 4 → Finset (Fin 4 × Fin 4) := fun i => {i} ×ˢ univ
  have count (i : Fin 4) : (F i).card = 4 := by simp [F]
  have sub : bd fiberEdge univ (F 0) ⊆ F 1 := by
    intro y hy
    obtain ⟨hy,miss⟩ := mem_sdiff.mp hy
    obtain ⟨x,hx,e⟩ := (mem_filter.mp hy).2.resolve_left miss
    have x0 : x.1 = 0 := mem_singleton.mp (mem_product.mp hx).1
    rcases first_step e with h | h
    · exact mem_product.mpr ⟨mem_singleton.mpr (by simpa [x0] using h), mem_univ _⟩
    · exact (miss (mem_product.mpr ⟨mem_singleton.mpr (h.trans x0), mem_univ _⟩)).elim
  have b := (card_le_card sub).trans_eq (count 1)
  have a := bd_card fiberEdge (subset_univ (F 0))
  rw [count] at a
  intro e
  have c := e (F 0) (subset_univ _) (card_pos.mp (by rw [count]; decide)) (by omega)
  omega

end CH.Example

#print axioms CH.Example.nonexpanding

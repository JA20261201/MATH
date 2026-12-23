import CHPair
import CHRow
import CHOpposite
import CHCyclicBound

/-!
# Equality in the three-part counting argument

The hypotheses concern only the three induced graphs and the minimum
outdegree of the union. Counting at most m-r arcs per vertex into each
other part forces equality in every row and for every unordered pair.
-/

open Finset
open scoped Classical
noncomputable section
namespace CH

variable {α : Type*} [DecidableEq α] {R : α → α → Prop} {X Y Z V : Finset α}
    {m r : ℕ}

/-- Data for a putative counterexample on three equal expanding parts.
The cardinality equation and cover ensure the parts are disjoint. -/
structure Triple (R : α → α → Prop) (X Y Z V : Finset α) (m r : ℕ) : Prop where
  cover : X ∪ Y ∪ Z = V
  total : V.card = 3*m
  sx : X.card = m
  sy : Y.card = m
  sz : Z.card = m
  large : 3*r < m
  o : Oriented R V
  d : MinThird R V
  f : Free R V
  rx : Reg R X r
  ry : Reg R Y r
  rz : Reg R Z r
  ex : Expands R X r
  ey : Expands R Y r
  ez : Expands R Z r

namespace Triple

variable (h : Triple R X Y Z V m r)
include h

theorem rot : Triple R Y Z X V m r :=
  ⟨by rw [union_comm _ X, ← union_assoc, h.cover], h.total, h.sy, h.sz, h.sx,
   h.large,h.o,h.d,h.f,h.ry,h.rz,h.rx,h.ey,h.ez,h.ex⟩

theorem swap : Triple R Y X Z V m r :=
  ⟨by rw [union_comm Y X,h.cover],h.total,h.sy,h.sx,h.sz,
   h.large,h.o,h.d,h.f,h.ry,h.rx,h.rz,h.ey,h.ex,h.ez⟩

theorem sub : X ⊆ V := (subset_union_left.trans subset_union_left).trans h.cover.subset

theorem reverse_safe (bad : ¬ Safe R X Y (m-r)) : Safe R Y X (m-r) := by
  unfold Safe at bad
  push Not at bad
  obtain ⟨x,hx,zero,big⟩ := bad
  intro y hy z
  by_contra! e
  exact no_opposite h.cover h.sx h.sy h.sz h.large h.o h.f h.d h.total h.rx h.ry h.rz
    hx hy big.le e.le zero z

theorem pair_cap :
    clipped R X Y (m-r) + clipped R Y X (m-r) ≤ m*(m-r) := by
  by_cases ok : Safe R X Y (m-r)
  · exact (pair_safe h.sub h.rot.sub h.sx h.sy h.o h.f h.ey ok).1
  rw [add_comm]
  exact (pair_safe h.rot.sub h.sub h.sy h.sx h.o h.f h.ex (h.reverse_safe ok)).1

theorem tight :
    clipped R X Y (m-r) + clipped R Y X (m-r) = m*(m-r) ∧
    clipped R X Y (m-r) + clipped R X Z (m-r) = m*(m-r) ∧
    clipped R X Y (m-r) = clipped R Y Z (m-r) := by
  have a := h.pair_cap
  have b := h.rot.pair_cap
  have c := h.rot.rot.pair_cap
  have x := (row_balance h.cover h.sx h.total h.rx h.d).1
  have y := (row_balance h.rot.cover h.sy h.total h.ry h.d).1
  have z := (row_balance h.rot.rot.cover h.sz h.total h.rz h.d).1
  omega

theorem row {x : α} (hx : x ∈ X) :
    min (out R Y x).card (m-r) + min (out R Z x).card (m-r) = m-r :=
  (row_balance h.cover h.sx h.total h.rx h.d).2 h.tight.2.1.le x hx

/-- On a side where the cap holds, each incoming degree from Y
equals the truncated outgoing degree to the third part. -/
theorem match_degree (ok : Safe R X Y (m-r)) {x : α} (hx : x ∈ X) :
    (out (flip R) Y x).card = min (out R Z x).card (m-r) := by
  have := (pair_safe h.sub h.rot.sub h.sx h.sy h.o h.f h.ey ok).2 h.tight.1.ge x hx
  have := h.row hx
  omega

/-- A violation forces a lower bound on each of the three cyclic flows. -/
theorem flow_floor (bad : ¬ Safe R X Y (m-r)) :
    (m-r)*(m-2*r+1) ≤ clipped R X Y (m-r) := by
  unfold Safe at bad
  push Not at bad
  obtain ⟨x,hx,zero,big⟩ := bad
  have rowx := h.row hx
  have sends : m-r ≤ (out R Z x).card := by omega
  have := rectangle_bound h.rot.sub h.rot.rot.sub h.sy h.sz h.large h.f (h.sub hx) big sends
  have := h.rot.tight.1
  have := h.tight.2.2
  omega

/-- An upper bound for the same flow, by counting triples of vertices. -/
theorem flow_ceiling : 3 * clipped R X Y (m-r) ≤ 2*m*m := by
  have a (U W : Finset α) : clipped R U W (m-r) ≤ arcs R U W :=
    sum_le_sum (fun _ _ => min_le_left _ _)
  have := h.tight.2.2
  have := h.rot.tight.2.2
  have := a X Y
  have := a Y Z
  have := a Z X
  have := cyclic_bound h.cover h.sx h.sy h.sz (Nat.zero_le _ |>.trans_lt h.large) h.f
  omega

end Triple
end CH

#print axioms CH.Triple.reverse_safe
#print axioms CH.Triple.tight
#print axioms CH.Triple.row
#print axioms CH.Triple.match_degree
#print axioms CH.Triple.flow_floor
#print axioms CH.Triple.flow_ceiling

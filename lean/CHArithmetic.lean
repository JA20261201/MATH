import CHFullDegree

/-!
# Arithmetic expansion and three transitive parts

The order of an atom divides the order of the graph and the size of
its boundary. If this boundary is smaller than the degree, the remainder
of the degree modulo the atom size is strictly between zero and one third
of that size. This gives a test involving only the two integer parameters.
-/

open Finset
open scoped Classical
noncomputable section
namespace CH

/-- No proper divisor h of m leaves a positive remainder below h/3. -/
def Arithmetic (m r : ℕ) : Prop :=
  ∀ h : ℕ, h ∣ m → h < m → r % h = 0 ∨ h ≤ 3 * (r % h)

variable {α : Type*} [DecidableEq α] {R : α → α → Prop}
    {X Y Z V : Finset α} {m r : ℕ}

theorem Blocks.inner_lt (p : Blocks R V r) (o : Oriented R V) (f : Free R V) :
    3*p.a < p.h := by
  obtain ⟨v,hv⟩ := card_pos.mp (show 0 < V.card by have := p.hle; have := p.hp; omega)
  obtain ⟨J,hJ,hvJ⟩ := p.cover v hv
  obtain ⟨sub,size,t,g,_⟩ := p.part J hJ
  rw [← size]
  exact vt_bound ⟨v,hvJ⟩ (o.sub sub) (f.sub sub) t g

/-- The arithmetic obstruction witnessed by an atom with small boundary. -/
theorem Blocks.remainder (p : Blocks R V r) (o : Oriented R V) (f : Free R V)
    (small : p.κ < r) :
    r % p.h = r - p.κ ∧ 0 < r % p.h ∧ 3 * (r % p.h) < p.h := by
  have h := p.inner_lt o f
  have d := p.deg
  have eq : r % p.h = r - p.κ := by
    calc
      _ = (r - p.κ + p.κ) % p.h := by rw [Nat.sub_add_cancel small.le]
      _ = _ := by
        rw [Nat.add_mod, Nat.mod_eq_zero_of_dvd p.kdiv, Nat.add_zero, Nat.mod_mod,
          Nat.mod_eq_of_lt (show r - p.κ < p.h by omega)]
  exact ⟨eq,by omega,by omega⟩

private theorem arithmetic_bound (ar : Arithmetic V.card r) (o : Oriented R V)
    (f : Free R V) (p : Blocks R V r) : r ≤ p.κ := by
  by_contra! small
  have := p.remainder o f small
  have := ar p.h p.vdiv (by have := p.hle; have := p.hp; omega)
  omega

/-- A test for expansion allowing composite orders. -/
theorem expands_arithmetic (ar : Arithmetic V.card r) (o : Oriented R V)
    (f : Free R V) (t : VT R V) (g : Reg R V r) : Expands R V r := by
  intro T sub ne ext
  have size : 2 ≤ V.card := by
    have := card_pos.mpr ne
    have := card_le_card (sub_reach R sub)
    omega
  rcases getBlocks size o t g with ⟨⟨p⟩⟩ | ⟨⟨p⟩⟩
  · exact (arithmetic_bound ar o f p).trans (p.lower T sub ne ext)
  · exact (arithmetic_bound ar o.rev f.rev p).trans (p.lower_rev T sub ne ext)

/-- Three vertex-transitive parts. No condition on the arcs between parts. -/
theorem triangle_three_arithmetic
    (xy : Disjoint X Y) (rest : Disjoint (X ∪ Y) Z)
    (sx : X.card = m) (sy : Y.card = m) (sz : Z.card = m) (pos : 0 < m)
    (ar : Arithmetic m r) (o : Oriented R (X ∪ Y ∪ Z)) (d : MinThird R (X ∪ Y ∪ Z))
    (rx : Reg R X r) (ry : Reg R Y r) (rz : Reg R Z r)
    (tx : VT R X) (ty : VT R Y) (tz : VT R Z) :
    ¬ Free R (X ∪ Y ∪ Z) := by
  intro f
  have expand (W : Finset α) (sub : W ⊆ X ∪ Y ∪ Z) (size : W.card = m)
      (t : VT R W) (g : Reg R W r) : Expands R W r :=
    expands_arithmetic (by rwa [size]) (o.sub sub) (f.sub sub) t g
  exact triangle_three_expanding_all xy rest sx sy sz pos o d rx ry rz
    (expand _ (subset_union_left.trans subset_union_left) sx tx rx)
    (expand _ (subset_union_right.trans subset_union_left) sy ty ry)
    (expand _ subset_union_right sz tz rz) f

end CH

#print axioms CH.Blocks.remainder
#print axioms CH.expands_arithmetic
#print axioms CH.triangle_three_arithmetic

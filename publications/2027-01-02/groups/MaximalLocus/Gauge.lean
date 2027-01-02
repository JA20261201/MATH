import Std

/-!
Filtered conjugation in characteristic two.

V is the total additive space, K the increasing filtration by Koszul
degree. In one step, E is a nonempty contraction product, c a coefficient
operator, D the scaled derivative, T the operator being removed and F
the scaled contraction replacing it. The scaled derivative rule, the
commutation rules, additivity and degree bounds are inputs. We prove
the conjugation and its filtered iteration, not the construction of
these operators or of the spectral sequence.
-/
namespace Gauge

class Two (V : Type) extends Add V, Zero V where
  assoc (x y z : V) : x + y + z = x + (y + z)
  comm (x y : V) : x + y = y + x
  zeroRight (x : V) : x + 0 = x
  twice (x : V) : x + x = 0

variable {V : Type} [Two V]
open Two

def Additive (f : V → V) : Prop := ∀ x y, f (x + y) = f x + f y

def Filtered (K : Int → V → Prop) (f : V → V) : Prop :=
  ∀ n x, K n x → K n (f x) ∧ K (n - 1) (f x + x)

structure Flag (K : Int → V → Prop) : Prop where
  zeroMem : ∀ n, K n 0
  sumMem : ∀ n x y, K n x → K n y → K n (x + y)
  incl : ∀ n x, K (n - 1) x → K n x

structure Move (K : Int → V → Prop) (Q R : V → V) where
  E : V → V
  c : V → V
  D : V → V
  T : V → V
  F : V → V
  B : V → V
  addE : Additive E
  addC : Additive c
  addD : Additive D
  addQ : Additive Q
  square : ∀ x, E (E x) = 0
  cE : ∀ x, c (E x) = E (c x)
  dE : ∀ x, D (E x) = E (D x)
  qE : ∀ x, Q (E x) = E (Q x)
  qC : ∀ x, Q (c x) = c (Q x)
  rule : ∀ x, D (Q x) = Q (D x) + (T x + F x)
  old : ∀ x, Q x = B x + E (c (T x))
  new : ∀ x, R x = B x + E (c (F x))
  lower : ∀ n x, K n x → K (n - 1) (E (c (D x)))

theorem cancel (x y : V) : x + (x + y) = y := by
  rw [← assoc, twice, comm, zeroRight]

theorem sandwich (x y : V) : x + y + x = y := by
  rw [comm x y, assoc, twice, zeroRight]

theorem regroup (x y z w : V) : (x + y) + (z + w) = (x + z) + (y + w) := by
  rw [assoc x y, ← assoc y z, comm y z, assoc z y, ← assoc x z]

variable {K : Int → V → Prop} {Q R S : V → V}

def lift (m : Move K Q R) (x : V) : V := m.E (m.c (m.D x))
def swap (m : Move K Q R) (x : V) : V := x + lift m x

theorem lift_add (m : Move K Q R) : Additive (lift m) := by
  intro x y
  unfold lift
  rw [m.addD, m.addC, m.addE]

theorem swap_add (m : Move K Q R) : Additive (swap m) := by
  intro x y
  unfold swap
  rw [lift_add m, regroup]

theorem lift_square (m : Move K Q R) (x : V) : lift m (lift m x) = 0 := by
  unfold lift
  rw [m.dE, m.cE, m.square]

theorem involution (m : Move K Q R) (x : V) : swap m (swap m x) = x := by
  unfold swap
  rw [lift_add m, lift_square, zeroRight, assoc, twice, zeroRight]

theorem graded_identity (h : Flag K) (m : Move K Q R) : Filtered K (swap m) := by
  intro n x hx
  have hl : K (n - 1) (lift m x) := m.lower n x hx
  unfold swap
  exact ⟨h.sumMem _ _ _ hx (h.incl _ _ hl), by rw [sandwich]; exact hl⟩

theorem commutator (m : Move K Q R) (x : V) :
    lift m (Q x) = Q (lift m x) + (m.E (m.c (m.T x)) + m.E (m.c (m.F x))) := by
  unfold lift
  rw [m.rule, m.addC, m.addC, m.addE, m.addE, m.qE, m.qC]

theorem conjugation (m : Move K Q R) (x : V) : swap m (Q (swap m x)) = R x := by
  change Q (x + lift m x) + lift m (Q (x + lift m x)) = R x
  rw [m.addQ, lift_add m, commutator m x]
  have vanish : lift m (Q (lift m x)) = 0 := by
    unfold lift
    rw [m.qE, m.dE, m.cE, m.square]
  rw [vanish, zeroRight, assoc, cancel, m.old x, m.new, assoc, cancel]

theorem chain (m : Move K Q R) (x : V) : swap m (Q x) = R (swap m x) := by
  rw [← conjugation m (swap m x), involution]

theorem preserves_square (m : Move K Q R) (h : ∀ x, Q (Q x) = 0) (x : V) :
    R (R x) = 0 := by
  have hz : swap m 0 = 0 := by
    have t := swap_add m 0 0
    rwa [zeroRight, twice] at t
  rw [← conjugation m x, ← chain m, h, hz]

inductive Moves (K : Int → V → Prop) : (V → V) → (V → V) → Prop where
  | stop (Q : V → V) : Moves K Q Q
  | step {Q R S : V → V} : Move K Q R → Moves K R S → Moves K Q S

theorem add_comp {f g : V → V} (hf : Additive f) (hg : Additive g) :
    Additive (g ∘ f) := by
  intro x y
  change g (f (x + y)) = g (f x) + g (f y)
  rw [hf x y, hg (f x) (f y)]

theorem filter_comp (h : Flag K) {f g : V → V} (hf : Filtered K f)
    (hg : Filtered K g) : Filtered K (g ∘ f) := by
  intro n x hx
  obtain ⟨a,b⟩ := hf n x hx
  obtain ⟨c,d⟩ := hg n (f x) a
  have t := h.sumMem _ _ _ d b
  rw [assoc, cancel] at t
  exact ⟨c,t⟩

theorem iteration (h : Flag K) (p : Moves K Q R) :
    ∃ f g : V → V, Additive f ∧ Additive g ∧ Filtered K f ∧ Filtered K g ∧
      (∀ x, g (f x) = x) ∧ (∀ y, f (g y) = y) ∧
      (∀ x, f (Q x) = R (f x)) ∧ (∀ y, g (R y) = Q (g y)) := by
  induction p with
  | stop Q =>
    have hi : Filtered K id := by
      intro n x hx
      exact ⟨hx, by rw [id_eq, twice]; exact h.zeroMem _⟩
    exact ⟨id,id,fun _ _ => rfl,fun _ _ => rfl,hi,hi,
      fun _ => rfl,fun _ => rfl,fun _ => rfl,fun _ => rfl⟩
  | step m _ ih =>
    obtain ⟨f,g,af,ag,ff,fg,gf,fg',cf,cg⟩ := ih
    have fs := graded_identity h m
    have a := swap_add m
    refine ⟨f ∘ swap m,swap m ∘ g,add_comp a af,add_comp ag a,
      filter_comp h fs ff,filter_comp h fg fs,?_,?_,?_,?_⟩
    · intro x
      rw [Function.comp_apply, Function.comp_apply, gf, involution]
    · intro x
      rw [Function.comp_apply, Function.comp_apply, involution, fg']
    · intro x
      rw [Function.comp_apply, Function.comp_apply, chain, cf]
    · intro x
      rw [Function.comp_apply, Function.comp_apply]
      rw [cg, ← conjugation m (g x), involution]

end Gauge

#print axioms Gauge.Additive
#print axioms Gauge.Filtered
#print axioms Gauge.cancel
#print axioms Gauge.sandwich
#print axioms Gauge.regroup
#print axioms Gauge.lift
#print axioms Gauge.swap
#print axioms Gauge.lift_add
#print axioms Gauge.swap_add
#print axioms Gauge.lift_square
#print axioms Gauge.involution
#print axioms Gauge.graded_identity
#print axioms Gauge.commutator
#print axioms Gauge.conjugation
#print axioms Gauge.chain
#print axioms Gauge.preserves_square
#print axioms Gauge.add_comp
#print axioms Gauge.filter_comp
#print axioms Gauge.iteration

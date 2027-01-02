import Std

/-!
Compression at filtration t. The page-two input is stated in its
representative form: for p > t, a p-chain whose differential drops
at least two steps is a boundary modulo the previous filtration,
using a primitive of filtration at most p+1. No spectral sequence
construction, Tor calculation or group action is assumed in the proof
of the implications below. Applying it to a concrete filtered complex
requires verifying this input.
-/
namespace Compression

class Two (X : Type) extends Add X, Zero X where
  assoc (x y z : X) : x + y + z = x + (y + z)
  comm (x y : X) : x + y = y + x
  unit (x : X) : 0 + x = x
  twice (x : X) : x + x = 0

open Two
variable {X Y : Type} [Two X] [Two Y]

theorem cancel (x y : X) : x + (x + y) = y := by
  rw [← assoc, twice, unit]

theorem regroup (x y z w : X) : (x+y)+(z+w) = (x+z)+(y+w) := by
  rw [assoc x y, ← assoc y z, comm y z, assoc z y, ← assoc x z]

structure Flag (X : Type) [Two X] where
  mem : Int → X → Prop
  mono : ∀ {p q x}, p ≤ q → mem p x → mem q x
  zero : ∀ p, mem p 0
  add : ∀ {p x y}, mem p x → mem p y → mem p (x+y)
  exhaustive : ∀ x, ∃ p, mem p x

structure Complex (F : Flag X) (t : Int) where
  d : X → X
  add : ∀ x y, d (x+y) = d x + d y
  square : ∀ x, d (d x) = 0
  preserve : ∀ {p x}, F.mem p x → F.mem p (d x)
  page : ∀ p, t < p → ∀ z, F.mem p z → F.mem (p-2) (d z) →
    ∃ y, F.mem (p+1) y ∧ F.mem (p-1) (z + d y)

variable {F : Flag X} {G : Flag Y} {t : Int}
variable (A B C : Complex F t)

theorem zero : A.d 0 = 0 := by
  have h := A.add 0 0
  rwa [unit, twice] at h

theorem descend (u : Int) (hu : t ≤ u) (n : Nat)
    (x : X) (hx : F.mem (u+n) x) (hd : F.mem (u-1) (A.d x)) :
    ∃ y, F.mem u (x + A.d y) := by
  induction n generalizing x with
  | zero =>
    refine ⟨0, ?_⟩
    rw [zero, comm, unit]
    exact F.mono (by omega) hx
  | succ n ih =>
    obtain ⟨w, _, hw⟩ := A.page (u+(n.succ : Int)) (by omega) x hx
      (F.mono (by omega) hd)
    obtain ⟨v, hv⟩ := ih (x + A.d w) (F.mono (by omega) hw) (by
      rw [A.add, A.square, comm, unit]
      exact hd)
    exact ⟨w+v, by rw [A.add, ← assoc]; exact hv⟩

theorem compress (u : Int) (hu : t ≤ u)
    (x : X) (hd : F.mem (u-1) (A.d x)) :
    ∃ y, F.mem u (x + A.d y) := by
  obtain ⟨p, hp⟩ := F.exhaustive x
  exact descend A u hu (p-u).toNat x (F.mono (by omega) hp) hd

theorem relations (x : X) (hx : F.mem t x) :
    (∃ v, A.d v = x) ↔ ∃ v, F.mem (t+1) v ∧ A.d v = x := by
  constructor
  · rintro ⟨v, rfl⟩
    obtain ⟨w, hw⟩ := compress A (t+1) (by omega) v (F.mono (by omega) hx)
    exact ⟨v + A.d w, hw, by rw [A.add, A.square, comm, unit]⟩
  · rintro ⟨v, _, h⟩
    exact ⟨v,h⟩

def cycles := {x : X // A.d x = 0}

def related (x y : cycles A) : Prop := ∃ v, A.d v = x.val + y.val

def modBoundaries : Setoid (cycles A) where
  r := related A
  iseqv := by
    constructor
    · intro x
      exact ⟨0, by rw [zero, twice]⟩
    · intro x y
      rintro ⟨v,h⟩
      exact ⟨v, by rw [h, comm]⟩
    · intro x y z
      rintro ⟨v,h⟩ ⟨w,g⟩
      exact ⟨v+w, by rw [A.add, h, g, assoc, cancel]⟩

def H := Quotient (modBoundaries A)

def cls (x : X) (h : A.d x = 0) : H A :=
  Quotient.mk (modBoundaries A) ⟨x,h⟩

theorem cls_eq (x y : X) (hx : A.d x = 0) (hy : A.d y = 0) :
    cls A x hx = cls A y hy ↔ ∃ v, A.d v = x+y :=
  ⟨fun e => Quotient.exact e, fun e => Quotient.sound e⟩

theorem representative (a : H A) :
    ∃ x, F.mem t x ∧ ∃ h : A.d x = 0, cls A x h = a := by
  refine Quotient.inductionOn a ?_
  rintro ⟨x,hx⟩
  obtain ⟨y, hy⟩ := compress A t (by omega) x (by rw [hx]; exact F.zero _)
  have h : A.d (x + A.d y) = 0 := by rw [A.add, A.square, hx, unit]
  refine ⟨x + A.d y, hy, h, (cls_eq A _ _ h hx).mpr ⟨y,?_⟩⟩
  rw [comm (x + A.d y), cancel]

def Agree : Prop := ∀ x, F.mem (t+1) x → A.d x = B.d x

theorem transfer (h : Agree A B) (x : X) (l : F.mem t x)
    (c : A.d x = 0) : B.d x = 0 := by
  rw [← h x (F.mono (by omega) l), c]

theorem identify (h : Agree A B)
    (x y : X) (lx : F.mem t x) (ly : F.mem t y)
    (cx : A.d x = 0) (cy : A.d y = 0)
    (bx : B.d x = 0) (by' : B.d y = 0)
    (e : cls A x cx = cls A y cy) : cls B x bx = cls B y by' := by
  obtain ⟨v,hv,hx⟩ := (relations A (x+y) (F.add lx ly)).mp ((cls_eq A _ _ cx cy).mp e)
  exact (cls_eq B _ _ bx by').mpr ⟨v, by rw [← h v hv, hx]⟩

theorem common (h : Agree A B) (a : H A) :
    ∃ b : H B, ∀ x, F.mem t x → ∀ (c : A.d x = 0) (c' : B.d x = 0),
      cls A x c = a → cls B x c' = b := by
  obtain ⟨y, ly, cy, ey⟩ := representative A a
  refine ⟨cls B y (transfer A B h y ly cy), ?_⟩
  intro x lx c c' e
  exact identify A B h x y lx ly c cy c' _ (e.trans ey.symm)

noncomputable def compareH (h : Agree A B) (a : H A) : H B :=
  Classical.choose (common A B h a)

theorem compare_cls (h : Agree A B) (x : X) (l : F.mem t x)
    (c : A.d x = 0) (c' : B.d x = 0) :
    compareH A B h (cls A x c) = cls B x c' :=
  (Classical.choose_spec (common A B h (cls A x c)) x l c c' rfl).symm

theorem inverse (h : Agree A B) (g : Agree B A) :
    Function.LeftInverse (compareH B A g) (compareH A B h) := by
  intro a
  obtain ⟨x, l, c, rfl⟩ := representative A a
  have c' := transfer A B h x l c
  rw [compare_cls A B h x l c c', compare_cls B A g x l c' c]

theorem compose (h : Agree A B) (g : Agree B C) (j : Agree A C) (a : H A) :
    compareH B C g (compareH A B h a) = compareH A C j a := by
  obtain ⟨x, l, c, rfl⟩ := representative A a
  have b := transfer A B h x l c
  have d := transfer A C j x l c
  rw [compare_cls A B h x l c b, compare_cls B C g x l b d, compare_cls A C j x l c d]

def sumCycles (x y : cycles A) : cycles A :=
  ⟨x.val + y.val, by rw [A.add, x.property, y.property, unit]⟩

def addH (a b : H A) : H A :=
  Quotient.liftOn₂ a b
    (fun x y => Quotient.mk (modBoundaries A) (sumCycles A x y))
    (by
      intro x y z w hx hy
      obtain ⟨v,hv⟩ := hx
      obtain ⟨u,hu⟩ := hy
      apply Quotient.sound
      refine ⟨v+u, ?_⟩
      change A.d (v+u) = (x.val + y.val) + (z.val + w.val)
      rw [A.add, hv, hu, regroup])

theorem add_cls (x y : X) (c : A.d x = 0) (d : A.d y = 0) :
    addH A (cls A x c) (cls A y d) =
      cls A (x+y) (by rw [A.add, c, d, unit]) := rfl

theorem additive (h : Agree A B) (a b : H A) :
    compareH A B h (addH A a b) =
      addH B (compareH A B h a) (compareH A B h b) := by
  obtain ⟨x, l, c, rfl⟩ := representative A a
  obtain ⟨y, k, d, rfl⟩ := representative A b
  have c' := transfer A B h x l c
  have d' := transfer A B h y k d
  rw [add_cls, compare_cls A B h x l c c', compare_cls A B h y k d d', add_cls]
  exact compare_cls A B h (x+y) (F.add l k) _ _

structure Chain (P : Complex F t) (R : Complex G t) (f : X → Y) : Prop where
  add : ∀ x y, f (x+y) = f x + f y
  chain : ∀ x, R.d (f x) = f (P.d x)
  preserve : ∀ {p x}, F.mem p x → G.mem p (f x)

variable (P R : Complex G t) (f : X → Y)

theorem image_cycle (m : Chain A P f) (x : X) (c : A.d x = 0) :
    P.d (f x) = 0 := by
  have h := m.add 0 0
  rw [unit, twice] at h
  rw [m.chain, c, h]

def mapH (m : Chain A P f) : H A → H P :=
  Quotient.lift
    (fun x : cycles A => cls P (f x.val) (image_cycle A P f m x.val x.property))
    (by
      intro x y h
      obtain ⟨v, hv⟩ := h
      apply (cls_eq P _ _ _ _).mpr
      exact ⟨f v, by rw [m.chain, hv, m.add]⟩)

theorem map_cls (m : Chain A P f) (x : X) (c : A.d x = 0) :
    mapH A P f m (cls A x c) =
      cls P (f x) (image_cycle A P f m x c) := rfl

theorem natural (h : Agree A B) (g : Agree P R)
    (m : Chain A P f) (n : Chain B R f) (a : H A) :
    compareH P R g (mapH A P f m a) = mapH B R f n (compareH A B h a) := by
  obtain ⟨x, l, c, rfl⟩ := representative A a
  have c' := transfer A B h x l c
  rw [map_cls, compare_cls A B h x l c c', map_cls]
  exact compare_cls P R g (f x) (m.preserve l) _ _

theorem unique (h : Agree A B) (j : H A → H B)
    (same : ∀ x, F.mem t x → ∀ (c : A.d x = 0) (b : B.d x = 0),
      j (cls A x c) = cls B x b) :
    ∀ a, j a = compareH A B h a := by
  intro a
  obtain ⟨x, l, c, rfl⟩ := representative A a
  have b := transfer A B h x l c
  rw [same x l c b, compare_cls A B h x l c b]

theorem iso (h : Agree A B) :
    ∃ j : H B → H A, Function.LeftInverse j (compareH A B h) ∧
      Function.LeftInverse (compareH A B h) j := by
  have g : Agree B A := fun x l => (h x l).symm
  exact ⟨compareH B A g, inverse A B h g, inverse B A g h⟩

end Compression

#print axioms Compression.cancel
#print axioms Compression.regroup
#print axioms Compression.zero
#print axioms Compression.descend
#print axioms Compression.compress
#print axioms Compression.relations
#print axioms Compression.cycles
#print axioms Compression.related
#print axioms Compression.modBoundaries
#print axioms Compression.H
#print axioms Compression.cls
#print axioms Compression.cls_eq
#print axioms Compression.representative
#print axioms Compression.Agree
#print axioms Compression.transfer
#print axioms Compression.identify
#print axioms Compression.common
#print axioms Compression.compareH
#print axioms Compression.compare_cls
#print axioms Compression.inverse
#print axioms Compression.compose
#print axioms Compression.sumCycles
#print axioms Compression.addH
#print axioms Compression.add_cls
#print axioms Compression.additive
#print axioms Compression.image_cycle
#print axioms Compression.mapH
#print axioms Compression.map_cls
#print axioms Compression.natural
#print axioms Compression.unique
#print axioms Compression.iso

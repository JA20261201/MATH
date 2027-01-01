import Std

/-!
Endpoint constraints after removing the componentwise orders of vanishing.
A negative degree gives two zero endpoints, degree zero ties its endpoints,
and positive degree allows two independent endpoints. A missing edge imposes
no constraint. The passage from sheaves to these constraints is not encoded.

To track linearity without field dependencies, give the fibre a family of
binary operations. In a vector space take mix a x y = x + a • y. The changes
of variables preserve zero and every mix on the ambient endpoint space.
For plain pointed sets, take an empty family.
-/

namespace Gluing

structure Fibre where
  V : Type
  C : Type
  z : V
  mix : C → V → V → V

structure Iso (A : Fibre) where
  f : A.V → A.V
  back : A.V → A.V
  left : ∀ x, back (f x) = x
  right : ∀ x, f (back x) = x
  zero : f A.z = A.z
  add : ∀ c x y, f (A.mix c x y) = A.mix c (f x) (f y)

variable {A : Fibre}

theorem Iso.inj (p : Iso A) {x y : A.V} : p.f x = p.f y ↔ x = y := by
  constructor
  · intro h
    exact (p.left x).symm.trans ((congrArg p.back h).trans (p.left y))
  · intro h
    rw [h]

theorem Iso.atZero (p : Iso A) (x : A.V) : p.f x = A.z ↔ x = A.z := by
  calc
    _ ↔ p.f x = p.f A.z := by rw [p.zero]
    _ ↔ _ := p.inj

def one (A : Fibre) : Iso A :=
  ⟨id, id, fun _ => rfl, fun _ => rfl, rfl, fun _ _ _ => rfl⟩

def Iso.rev (p : Iso A) : Iso A where
  f := p.back
  back := p.f
  left := p.right
  right := p.left
  zero := (p.atZero _).mp (p.right _)
  add c x y := by
    apply p.inj.mp
    rw [p.right, p.add, p.right, p.right]

def Iso.after (p q : Iso A) : Iso A where
  f x := p.f (q.f x)
  back x := q.back (p.back x)
  left x := by rw [p.left, q.left]
  right x := by rw [q.right, p.right]
  zero := by rw [q.zero, p.zero]
  add c x y := by rw [q.add, p.add]

/-- Propagate a gauge at a right endpoint to the next left endpoint. -/
def step (g p q : Iso A) := q.rev.after (g.after p)

theorem step_eq (g p q : Iso A) (x : A.V) :
    g.f (p.f x) = q.f ((step g p q).f x) :=
  (q.right _).symm

inductive Kind
  | low | tied | free

structure Shape where
  a : Kind
  b : Kind
  c : Kind
  ab : Bool
  bc : Bool
  ca : Bool

structure Edges (A : Fibre) where
  ab : Iso A
  bc : Iso A
  ca : Iso A

structure Ends (V : Type) where
  a : V
  a' : V
  b : V
  b' : V
  c : V
  c' : V

def component (A : Fibre) (k : Kind) (x y : A.V) : Prop :=
  match k with
  | .low => x = A.z ∧ y = A.z
  | .tied => x = y
  | .free => True

def edge (e : Bool) (p : Iso A) (x y : A.V) := e = true → x = p.f y

def Sol (s : Shape) (p : Edges A) (v : Ends A.V) :=
  component A s.a v.a v.a' ∧ component A s.b v.b v.b' ∧ component A s.c v.c v.c' ∧
  edge s.ab p.ab v.a' v.b ∧ edge s.bc p.bc v.b' v.c ∧ edge s.ca p.ca v.c' v.a

def full : Shape := ⟨.tied, .tied, .tied, true, true, true⟩

def act (g : Ends (Iso A)) (v : Ends A.V) : Ends A.V :=
  ⟨g.a.f v.a, g.a'.f v.a', g.b.f v.b, g.b'.f v.b', g.c.f v.c, g.c'.f v.c'⟩

def undo (g : Ends (Iso A)) : Ends (Iso A) :=
  ⟨g.a.rev, g.a'.rev, g.b.rev, g.b'.rev, g.c.rev, g.c'.rev⟩

def origin (A : Fibre) : Ends A.V := ⟨A.z, A.z, A.z, A.z, A.z, A.z⟩

def blend (A : Fibre) (k : A.C) (x y : Ends A.V) : Ends A.V :=
  ⟨A.mix k x.a y.a, A.mix k x.a' y.a', A.mix k x.b y.b,
   A.mix k x.b' y.b', A.mix k x.c y.c, A.mix k x.c' y.c'⟩

theorem undo_act (g : Ends (Iso A)) (v : Ends A.V) :
    act (undo g) (act g v) = v := by
  simp only [act, undo, Iso.rev, Iso.left]

theorem act_undo (g : Ends (Iso A)) (v : Ends A.V) :
    act g (act (undo g) v) = v := by
  simp only [act, undo, Iso.rev, Iso.right]

theorem act_zero (g : Ends (Iso A)) : act g (origin A) = origin A := by
  simp only [act, origin, Iso.zero]

theorem act_blend (g : Ends (Iso A)) (k : A.C) (x y : Ends A.V) :
    act g (blend A k x y) = blend A k (act g x) (act g y) := by
  simp only [act, blend, Iso.add]

def Links (e : Bool) (g h p q : Iso A) :=
  e = true → ∀ y, g.f (p.f y) = q.f (h.f y)

def Good (s : Shape) (p q : Edges A) (g : Ends (Iso A)) :=
  (s.a = .tied → g.a = g.a') ∧ (s.b = .tied → g.b = g.b') ∧
  (s.c = .tied → g.c = g.c') ∧ Links s.ab g.a' g.b p.ab q.ab ∧
  Links s.bc g.b' g.c p.bc q.bc ∧ Links s.ca g.c' g.a p.ca q.ca

theorem component_iff (k : Kind) (g h : Iso A) (x y : A.V)
    (agree : k = .tied → g = h) :
    component A k (g.f x) (h.f y) ↔ component A k x y := by
  cases k with
  | low => exact and_congr (g.atZero _) (h.atZero _)
  | tied => rw [agree rfl]; exact h.inj
  | free => exact Iff.rfl

theorem edge_iff (e : Bool) (g h p q : Iso A) (x y : A.V) (compat : Links e g h p q) :
    edge e q (g.f x) (h.f y) ↔ edge e p x y := by
  constructor
  · intro hv he
    exact g.inj.mp ((hv he).trans (compat he y).symm)
  · intro hv he
    exact (congrArg g.f (hv he)).trans (compat he y)

theorem good_iff (s : Shape) (p q : Edges A) (g : Ends (Iso A)) (hg : Good s p q g)
    (v : Ends A.V) : Sol s q (act g v) ↔ Sol s p v := by
  obtain ⟨a,b,c,ab,bc,ca⟩ := hg
  exact and_congr (component_iff _ _ _ _ _ a) (and_congr (component_iff _ _ _ _ _ b)
    (and_congr (component_iff _ _ _ _ _ c) (and_congr (edge_iff _ _ _ _ _ _ _ ab)
      (and_congr (edge_iff _ _ _ _ _ _ _ bc) (edge_iff _ _ _ _ _ _ _ ca)))))

theorem gauges (s : Shape) (p q : Edges A) (broken : s ≠ full) :
    ∃ g, Good s p q g := by
  let i := one A
  let ab := fun g => step g p.ab q.ab
  let bc := fun g => step g p.bc q.bc
  let ca := fun g => step g p.ca q.ca
  by_cases ha : s.a = .tied
  · by_cases hb : s.b = .tied
    · by_cases hc : s.c = .tied
      · by_cases hab : s.ab = true
        · by_cases hbc : s.bc = true
          · have hca : s.ca ≠ true := by
              intro ht
              apply broken
              cases s
              simp_all [full]
            exact ⟨⟨i,i,ab i,ab i,bc (ab i),bc (ab i)⟩, fun _ => rfl, fun _ => rfl,
              fun _ => rfl, fun _ => step_eq _ _ _, fun _ => step_eq _ _ _,
              fun h => False.elim (hca h)⟩
          · exact ⟨⟨ca i,ca i,ab (ca i),ab (ca i),i,i⟩,
              fun _ => rfl, fun _ => rfl, fun _ => rfl, fun _ => step_eq _ _ _,
              fun h => False.elim (hbc h), fun _ => step_eq _ _ _⟩
        · exact ⟨⟨ca (bc i),ca (bc i),i,i,bc i,bc i⟩,
            fun _ => rfl, fun _ => rfl, fun _ => rfl, fun h => False.elim (hab h),
            fun _ => step_eq _ _ _, fun _ => step_eq _ _ _⟩
      · exact ⟨⟨ca i,ca i,ab (ca i),ab (ca i),bc (ab (ca i)),i⟩,
          fun _ => rfl, fun _ => rfl, fun h => False.elim (hc h),
          fun _ => step_eq _ _ _, fun _ => step_eq _ _ _, fun _ => step_eq _ _ _⟩
    · exact ⟨⟨ca (bc i),ca (bc i),ab (ca (bc i)),i,bc i,bc i⟩,
        fun _ => rfl, fun h => False.elim (hb h), fun _ => rfl,
        fun _ => step_eq _ _ _, fun _ => step_eq _ _ _, fun _ => step_eq _ _ _⟩
  · exact ⟨⟨ca (bc (ab i)),i,ab i,ab i,bc (ab i),bc (ab i)⟩,
      fun h => False.elim (ha h), fun _ => rfl, fun _ => rfl,
      fun _ => step_eq _ _ _, fun _ => step_eq _ _ _, fun _ => step_eq _ _ _⟩

/-- The entire endpoint solution set is carried to the other by a
coordinatewise change of variables preserving zero and all mixtures. -/
theorem broken_iso (s : Shape) (p q : Edges A) (h : s ≠ full) :
    ∃ g : Ends (Iso A),
    (∀ v, Sol s q (act g v) ↔ Sol s p v) ∧
    (∀ w, Sol s p (act (undo g) w) ↔ Sol s q w) ∧
    (∀ v, act (undo g) (act g v) = v) ∧
    (∀ w, act g (act (undo g) w) = w) ∧
    act g (origin A) = origin A ∧
    ∀ k x y, act g (blend A k x y) = blend A k (act g x) (act g y) := by
  obtain ⟨g,hg⟩ := gauges s p q h
  refine ⟨g, good_iff s p q g hg, ?_, undo_act g, act_undo g, act_zero g, act_blend g⟩
  intro w
  have t := good_iff s p q g hg (act (undo g) w)
  rw [act_undo] at t
  exact t.symm

def loop (p : Edges A) (x : A.V) := p.ab.f (p.bc.f (p.ca.f x))

def build (p : Edges A) (x : A.V) : Ends A.V :=
  ⟨x, x, p.bc.f (p.ca.f x), p.bc.f (p.ca.f x), p.ca.f x, p.ca.f x⟩

theorem build_zero (p : Edges A) : build p A.z = origin A := by
  simp only [build, origin, Iso.zero]

theorem build_blend (p : Edges A) (k : A.C) (x y : A.V) :
    build p (A.mix k x y) = blend A k (build p x) (build p y) := by
  simp only [build, blend, Iso.add]

theorem loop_sol (p : Edges A) (v : Ends A.V) :
    Sol full p v ↔ loop p v.a = v.a ∧ build p v.a = v := by
  constructor
  · rintro ⟨ha,hb,hc,hab,hbc,hca⟩
    have ea : v.a = v.a' := ha
    have eb : v.b = v.b' := hb
    have ec : v.c = v.c' := hc
    have ca : v.c = p.ca.f v.a := ec.trans (hca rfl)
    have bc : v.b = p.bc.f (p.ca.f v.a) :=
      eb.trans ((hbc rfl).trans (congrArg p.bc.f ca))
    constructor
    · exact ((ea.trans (hab rfl)).trans (congrArg p.ab.f bc)).symm
    · unfold build
      rw [← bc, ← ca]
      cases v
      simp_all
  · rintro ⟨hfix,hbuild⟩
    have h : Sol full p (build p v.a) :=
      ⟨rfl, rfl, rfl, fun _ => hfix.symm, fun _ => rfl, fun _ => rfl⟩
    rw [hbuild] at h
    exact h

/-- A full cycle is parametrized by a single fixed point of its monodromy.
The projection to the first endpoint and build are inverse on solutions. -/
theorem loop_iso (p : Edges A) :
    (∀ x, Sol full p (build p x) ↔ loop p x = x) ∧
    (∀ x, (build p x).a = x) ∧
    (∀ v, Sol full p v → loop p v.a = v.a ∧ build p v.a = v) ∧
    build p A.z = origin A ∧
    ∀ k x y, build p (A.mix k x y) = blend A k (build p x) (build p y) := by
  refine ⟨?_, fun _ => rfl, fun v => (loop_sol p v).mp, build_zero p, build_blend p⟩
  intro x
  rw [loop_sol]
  exact ⟨fun h => h.1, fun h => ⟨h, rfl⟩⟩

end Gluing

#print axioms Gluing.Iso.inj
#print axioms Gluing.Iso.atZero
#print axioms Gluing.step_eq
#print axioms Gluing.undo_act
#print axioms Gluing.act_undo
#print axioms Gluing.act_zero
#print axioms Gluing.act_blend
#print axioms Gluing.component_iff
#print axioms Gluing.edge_iff
#print axioms Gluing.good_iff
#print axioms Gluing.gauges
#print axioms Gluing.broken_iso
#print axioms Gluing.build_zero
#print axioms Gluing.build_blend
#print axioms Gluing.loop_sol
#print axioms Gluing.loop_iso

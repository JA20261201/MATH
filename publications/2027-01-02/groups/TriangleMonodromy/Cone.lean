import Std

/-!
Cone calculations for restrictions in characteristic two.
No assumptions on dimension or freeness are used. The last section
takes the coefficient identities of a linear exterior multiplier as
input. It does not construct exterior algebras, the full resolution
or the geometric restriction map.
-/

namespace Cone

variable {V : Type}

def Boundary (H : V → V) (a : V) : Prop := ∃ b, H b = a

def ExactAt (z : V) (H : V → V) : Prop :=
  ∀ a, H a = z → Boundary H a

def Hole (z : V) (H : V → V) (a : V) : Prop :=
  H a = z ∧ ¬ Boundary H a

theorem notExact (z : V) (H : V → V) :
    ¬ ExactAt z H ↔ ∃ a, Hole z H a := by
  constructor
  · intro h
    apply Classical.byContradiction
    intro hnone
    apply h
    intro a ha
    apply Classical.byContradiction
    intro hbad
    exact hnone ⟨a, ha, hbad⟩
  · rintro ⟨a, ha, hbad⟩ hex
    exact hbad (hex a ha)

variable {z : V} {add : V → V → V} {H f : V → V}

/-- Characteristic-two cancellation and only the operator laws needed here. -/
structure Laws (z : V) (add : V → V → V) (H f : V → V) : Prop where
  right : ∀ a, add a z = a
  cancel : ∀ a b, add a (add a b) = b
  hzero : H z = z
  fzero : f z = z
  square : ∀ a, H (H a) = z
  linear : ∀ a b, H (add a b) = add (H a) (H b)
  commute : ∀ a, H (f a) = f (H a)

def D (add : V → V → V) (H f : V → V) (w : V × V) : V × V :=
  (H w.1, add (f w.1) (H w.2))

theorem vanish (s : Laws z add H f) (a b : V) :
    add a b = z ↔ b = a := by
  constructor
  · intro h
    calc
      b = add a (add a b) := (s.cancel a b).symm
      _ = a := by rw [h, s.right]
  · intro h
    rw [h]
    simpa only [s.right] using s.cancel a z

theorem differential (s : Laws z add H f) (w : V × V) :
    D add H f (D add H f w) = (z,z) := by
  apply Prod.ext
  · exact s.square w.1
  · change add (f (H w.1)) (H (add (f w.1) (H w.2))) = z
    rw [s.linear, s.commute, s.square, s.right]
    exact (vanish s _ _).mpr rfl

theorem cycle (s : Laws z add H f) (u v : V) :
    D add H f (u,v) = (z,z) ↔ H u = z ∧ H v = f u := by
  change (H u, add (f u) (H v)) = (z,z) ↔ _
  rw [Prod.mk.injEq, vanish s]

theorem exactCone (s : Laws z add H f) (e : ExactAt z H) :
    ExactAt (z,z) (D add H f) := by
  rintro ⟨u,v⟩ h
  obtain ⟨hu,hv⟩ := (cycle s u v).mp h
  obtain ⟨a,ha⟩ := e u hu
  have hc : H (add (f a) v) = z := by
    rw [s.linear, s.commute, ha, hv]
    exact (vanish s _ _).mpr rfl
  obtain ⟨b,hb⟩ := e _ hc
  refine ⟨(a,b), ?_⟩
  change (H a, add (f a) (H b)) = (u,v)
  rw [ha, hb, s.cancel]

/-- For a nonzero class of H, either it or its image under f is a
nonzero class killed by f, provided f squares to zero. -/
theorem killedClass (s : Laws z add H f) (sq : ∀ a, f (f a) = z)
    (bad : ¬ ExactAt z H) :
    ∃ a, Hole z H a ∧ Boundary H (f a) := by
  obtain ⟨v,hv,hb⟩ := (notExact z H).mp bad
  by_cases h : Boundary H (f v)
  · exact ⟨v, ⟨hv,hb⟩, h⟩
  · have hfv : H (f v) = z := by rw [s.commute, hv, s.fzero]
    exact ⟨f v, ⟨hfv,h⟩, z, s.hzero.trans (sq v).symm⟩

theorem coneHole (s : Laws z add H f) (sq : ∀ a, f (f a) = z)
    (bad : ¬ ExactAt z H) :
    ∃ w, Hole (z,z) (D add H f) w := by
  obtain ⟨a,⟨ha,hb⟩,b,he⟩ := killedClass s sq bad
  refine ⟨(a,b), (cycle s a b).mpr ⟨ha,he⟩, ?_⟩
  rintro ⟨w, hw⟩
  exact hb ⟨w.1, congrArg Prod.fst hw⟩

theorem exactIff (s : Laws z add H f) (sq : ∀ a, f (f a) = z) :
    ExactAt (z,z) (D add H f) ↔ ExactAt z H := by
  constructor
  · intro h
    apply Classical.byContradiction
    intro bad
    exact (notExact _ _).mpr (coneHole s sq bad) h
  · exact exactCone s

theorem bottom (z : V) (add : V → V → V) (H f : V → V) (a : V) :
    Boundary (D add H f) (z,a) ↔
      ∃ u v, H u = z ∧ add (f u) (H v) = a := by
  constructor
  · rintro ⟨⟨u,v⟩,h⟩
    exact ⟨u,v,congrArg Prod.fst h,congrArg Prod.snd h⟩
  · rintro ⟨u,v,h,e⟩
    exact ⟨(u,v), Prod.ext h e⟩

/-- An omega multiple is a boundary as soon as it is the image of
another omega multiple under f (in applications f is the residual
scalar multiplier, possibly with higher exterior terms). -/
theorem containsConstant {R : Type} (s : Laws z add H f)
    (omega : R → V) (c : R → R)
    (k : ∀ b, H (omega b) = z)
    (act : ∀ b, f (omega b) = omega (c b)) (b : R) :
    Boundary (D add H f) (z,omega (c b)) := by
  apply (bottom z add H f _).mpr
  refine ⟨omega b,z,k b,?_⟩
  rw [s.hzero, s.right, act]

/- Linear special case. omega sends a scalar to the top exterior
monomial; top picks its coefficient. For every extra variable i,
prev i extracts the coefficient of the monomial omitting only i,
and lift i inserts a scalar there. The functions mul i multiply
by the linear coefficients. A list of all indices may be empty. -/
variable {R I : Type}

def total (zero : R) (plus : R → R → R) (g : I → R) : List I → R
  | [] => zero
  | i :: is => plus (g i) (total zero plus g is)

structure Coeff (z : V) (add : V → V → V) (H f : V → V)
    (zero : R) (plus : R → R → R) (c : R → R)
    (indices : List I) (mul : I → R → R) where
  omega : R → V
  top : V → R
  prev : I → V → R
  lift : I → R → V
  retract : ∀ a, top (omega a) = a
  ozero : omega zero = z
  oadd : ∀ a b, omega (plus a b) = add (omega a) (omega b)
  tadd : ∀ a b, top (add a b) = plus (top a) (top b)
  htop : ∀ v, top (H v) =
    total zero plus (fun i => mul i (prev i v)) indices
  hprev : ∀ i a, H (lift i a) = omega (mul i a)
  homega : ∀ a, H (omega a) = z
  ftop : ∀ v, top (f v) = c (top v)
  fomega : ∀ a, f (omega a) = omega (c a)

variable {zero : R} {plus : R → R → R} {c : R → R}
  {indices : List I} {mul : I → R → R}

theorem realize (s : Laws z add H f)
    (t : Coeff z add H f zero plus c indices mul)
    (b : I → R) (is : List I) :
    ∃ v, H v = t.omega (total zero plus (fun i => mul i (b i)) is) := by
  induction is with
  | nil => exact ⟨z, s.hzero.trans t.ozero.symm⟩
  | cons i is ih =>
    obtain ⟨v,hv⟩ := ih
    refine ⟨add (t.lift i (b i)) v, ?_⟩
    rw [s.linear, t.hprev, hv, total, t.oadd]

theorem linearBottom (s : Laws z add H f)
    (t : Coeff z add H f zero plus c indices mul) (a : R) :
    Boundary (D add H f) (z,t.omega a) ↔
      ∃ (x : R) (b : I → R),
        a = plus (c x) (total zero plus (fun i => mul i (b i)) indices) := by
  rw [bottom]
  constructor
  · rintro ⟨u,v,_,hv⟩
    refine ⟨t.top u,fun i => t.prev i v, ?_⟩
    have e := congrArg t.top hv
    rw [t.retract, t.tadd, t.ftop, t.htop] at e
    exact e.symm
  · rintro ⟨x,b,rfl⟩
    obtain ⟨v,hv⟩ := realize s t b indices
    refine ⟨t.omega x,v,t.homega x,?_⟩
    rw [t.fomega, hv, t.oadd]

end Cone

#print axioms Cone.notExact
#print axioms Cone.vanish
#print axioms Cone.differential
#print axioms Cone.cycle
#print axioms Cone.exactCone
#print axioms Cone.killedClass
#print axioms Cone.coneHole
#print axioms Cone.exactIff
#print axioms Cone.bottom
#print axioms Cone.containsConstant
#print axioms Cone.realize
#print axioms Cone.linearBottom

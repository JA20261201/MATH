import Std

/- Degree-one restriction for one concrete C₂ × C₂ module in characteristic two.
   A class is represented by a crossed homomorphism; equality of classes is
   expressed pointwise up to one common principal coboundary. -/
namespace Nonlift

abbrev G := Bool × Bool
def mul (g h : G) : G := (g.1 ^^ h.1, g.2 ^^ h.2)
def P (p : Bool) : G := (p, false)
def Q (q : Bool) : G := (false, q)

structure V where
  a : Bool
  b : Bool
  c : Bool
  d : Bool
  deriving DecidableEq

def zero : V := ⟨false, false, false, false⟩
def add (v w : V) : V := ⟨v.a ^^ w.a, v.b ^^ w.b, v.c ^^ w.c, v.d ^^ w.d⟩

theorem groupLaws (g h k : G) :
    mul (mul g h) k = mul g (mul h k) ∧ mul g h = mul h g ∧
    mul (false, false) g = g ∧ mul g g = (false, false) := by
  simp [mul, Bool.xor_comm, Bool.xor_left_comm]

theorem vectorLaws (u v w : V) :
    add (add u v) w = add u (add v w) ∧ add u v = add v u ∧
    add zero u = u ∧ add u u = zero := by
  simp [add, zero, Bool.xor_comm, Bool.xor_left_comm]

/-- The two generators add b to a, respectively (d,b) to (a,c). -/
def act (g : G) (v : V) : V :=
  ⟨v.a ^^ (g.1 && v.b) ^^ (g.2 && v.d), v.b, v.c ^^ (g.2 && v.b), v.d⟩

theorem action (g h : G) (v : V) :
    act (false, false) v = v ∧ act (mul g h) v = act g (act h v) := by
  simp [act, mul, Bool.and_xor_distrib_right,
    Bool.xor_comm, Bool.xor_left_comm]

theorem additive (g : G) (v w : V) : act g (add v w) = add (act g v) (act g w) := by
  simp [act, add, Bool.and_xor_distrib_left, Bool.xor_left_comm]

def Global (z : G → V) : Prop :=
  ∀ g h : G, z (mul g h) = add (z g) (act g (z h))

def Local (f : Bool → V) : Prop :=
  ∀ p r : Bool, f (p ^^ r) = add (f p) (act (P p) (f r))

def delta (w : V) (g : G) : V := add (act g w) w

def Same (f k : Bool → V) : Prop :=
  ∃ w : V, ∀ p : Bool, f p = add (k p) (delta w (P p))

/-- Q commutes with P, so conjugation on the argument is trivial. -/
def Fixed (f : Bool → V) : Prop :=
  ∀ q : Bool, Same (fun p => act (Q q) (f p)) f

def Lifts (f : Bool → V) : Prop :=
  ∃ z : G → V, Global z ∧ Same (fun p => z (P p)) f

theorem principal (w : V) : Global (delta w) := by
  intro g h
  unfold delta
  rw [(action g h w).2, additive]
  let a := act g w
  let b := act g (act h w)
  change add b w = add (add a w) (add b a)
  rw [(vectorLaws b a zero).2.1, ← (vectorLaws (add a w) a b).1,
    (vectorLaws a w zero).2.1, (vectorLaws w a a).1, (vectorLaws a zero zero).2.2.2,
    (vectorLaws w zero zero).2.1, (vectorLaws w zero zero).2.2.1,
    (vectorLaws w b zero).2.1]

theorem restrict (z : G → V) (hz : Global z) : Local (fun p => z (P p)) := by
  intro p r
  exact hz (P p) (P r)

theorem deltaP (w : V) (p : Bool) :
    delta w (P p) = ⟨p && w.b, false, false, false⟩ := by
  simp [delta, P, act, add, Bool.xor_comm]

theorem localShape {f : Bool → V} (hf : Local f) :
    f false = zero ∧ (f true).b = false := by
  have h0 := hf false false
  change f false = add (f false) (act (false, false) (f false)) at h0
  rw [(action (P false) (P false) (f false)).1,
    (vectorLaws (f false) zero zero).2.2.2] at h0
  have h1 := hf true true
  change f false = _ at h1
  rw [h0] at h1
  have ha := congrArg V.a h1
  simp [zero, P, add, act] at ha
  exact ⟨h0, ha⟩

theorem sameIff {f k : Bool → V} (hf : Local f) (hk : Local k) :
    Same f k ↔ (f true).c = (k true).c ∧ (f true).d = (k true).d := by
  constructor
  · rintro ⟨w, hw⟩
    rw [hw true, deltaP]
    simp [add]
  · rintro ⟨hc, hd⟩
    refine ⟨⟨false, (k true).a ^^ (f true).a, false, false⟩, ?_⟩
    intro p
    rw [deltaP]
    cases p
    · rw [(localShape hf).1, (localShape hk).1]
      rfl
    · have hb := (localShape hf).2.trans (localShape hk).2.symm
      simp [add, ← hc, ← hd, ← hb]

theorem translate {f : Bool → V} (hf : Local f) (q : Bool) :
    Local (fun p => act (Q q) (f p)) := by
  intro p r
  have hc : mul (Q q) (P p) = mul (P p) (Q q) := (groupLaws (Q q) (P p) (P r)).2.1
  dsimp only
  rw [hf p r, additive, ← (action (Q q) (P p) (f r)).2, hc,
    (action (P p) (Q q) (f r)).2]

theorem allFixed {f : Bool → V} (hf : Local f) : Fixed f := by
  intro q
  apply (sameIff (translate hf q) hf).2
  simp [act, (localShape hf).2]

/-- The relation Q² = 1 forces the second bit of z(Q) to vanish.
    Commutativity then forces the fourth bit of z(P) to vanish. -/
theorem obstruction {z : G → V} (hz : Global z) : (z (P true)).d = false := by
  have h0 : z (false, false) = zero := (localShape (restrict z hz)).1
  have hq := hz (Q true) (Q true)
  rw [(groupLaws (Q true) (P true) (P false)).2.2.2, h0] at hq
  have hb : (z (Q true)).b = false := by
    have hc := congrArg V.c hq
    simpa [Q, act, add, zero] using hc
  have hc : add (z (P true)) (act (P true) (z (Q true))) =
      add (z (Q true)) (act (Q true) (z (P true))) :=
    (hz (P true) (Q true)).symm.trans (hz (Q true) (P true))
  have ha := congrArg V.a hc
  change ((z (P true)).a ^^ ((z (Q true)).a ^^ (true && (z (Q true)).b) ^^
    (false && (z (Q true)).d))) = ((z (Q true)).a ^^
    ((z (P true)).a ^^ (false && (z (P true)).b) ^^ (true && (z (P true)).d))) at ha
  rw [hb] at ha
  have key : ∀ a b : Bool, a = (b ^^ a) → b = false := by decide
  apply key (z (Q true)).a
  simpa [Bool.xor_left_comm, Bool.xor_comm] using ha

theorem liftIff {f : Bool → V} (hf : Local f) :
    Lifts f ↔ (f true).d = false := by
  constructor
  · rintro ⟨z, hz, he⟩
    have hd := ((sameIff (restrict z hz) hf).1 he).2
    exact hd.symm.trans (obstruction hz)
  · intro hd
    refine ⟨fun g => f g.1, ?_, (sameIff hf hf).2 ⟨rfl, rfl⟩⟩
    intro g h
    change f (g.1 ^^ h.1) = add (f g.1) (act g (f h.1))
    rw [hf g.1 h.1]
    cases h with
    | mk p q =>
      cases p
      · simp [(localShape hf).1, zero, act]
      · simp [P, act, hd, (localShape hf).2]

/-- The canonical representatives c e₃ + d e₄ at the generator of P. -/
def rep (c d p : Bool) : V := ⟨false, false, p && c, p && d⟩

theorem repLocal (c d : Bool) : Local (rep c d) := by
  intro p r
  simp [rep, P, act, add, Bool.and_xor_distrib_right]

theorem complete {f : Bool → V} (hf : Local f) :
    Same f (rep (f true).c (f true).d) := by
  apply (sameIff hf (repLocal _ _)).2
  simp [rep]

theorem classification (c d : Bool) :
    Local (rep c d) ∧ Fixed (rep c d) ∧
    (Same (rep c d) (fun _ => zero) ↔ c = false ∧ d = false) ∧
    (Lifts (rep c d) ↔ d = false) := by
  have h := repLocal c d
  have hk : Local (fun _ => zero) := by
    intro p r
    simp [act, zero, add]
  refine ⟨h, allFixed h, ?_, ?_⟩
  · simpa [rep, zero] using sameIff h hk
  · simpa [rep] using liftIff h

theorem e4_nonlift :
    Local (rep false true) ∧ Fixed (rep false true) ∧
    ¬ Same (rep false true) (fun _ => zero) ∧ ¬ Lifts (rep false true) := by
  obtain ⟨hl, hf, hn, he⟩ := classification false true
  exact ⟨hl, hf, fun h => Bool.noConfusion (hn.mp h).2, fun h => Bool.noConfusion (he.mp h)⟩

theorem e3_lift :
    Local (rep true false) ∧ Fixed (rep true false) ∧
    ¬ Same (rep true false) (fun _ => zero) ∧ Lifts (rep true false) := by
  obtain ⟨hl, hf, hn, he⟩ := classification true false
  exact ⟨hl, hf, fun h => Bool.noConfusion (hn.mp h).1, he.mpr rfl⟩

end Nonlift

#print axioms Nonlift.groupLaws
#print axioms Nonlift.vectorLaws
#print axioms Nonlift.action
#print axioms Nonlift.additive
#print axioms Nonlift.principal
#print axioms Nonlift.restrict
#print axioms Nonlift.deltaP
#print axioms Nonlift.localShape
#print axioms Nonlift.sameIff
#print axioms Nonlift.translate
#print axioms Nonlift.allFixed
#print axioms Nonlift.obstruction
#print axioms Nonlift.liftIff
#print axioms Nonlift.repLocal
#print axioms Nonlift.complete
#print axioms Nonlift.classification
#print axioms Nonlift.e4_nonlift
#print axioms Nonlift.e3_lift

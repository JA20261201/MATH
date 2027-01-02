import Std

/-!
Filtered cancellation for a split quadratic block, over characteristic two.
The input here starts AFTER the graded decomposition E ⊕ P ⊕ qP:
P and E below already include tensoring by the residual factor Z.  On E
the degree shift r is included in the filtration; on qP we insert the
shift 2 explicitly.  No existence of the initial splitting is assumed
as a Lean axiom or proved here.
-/
namespace Split322

class Two (X : Type) extends Zero X, Add X where
  zeroL : ∀ x : X, 0 + x = x
  zeroR : ∀ x : X, x + 0 = x
  assoc : ∀ x y z : X, (x + y) + z = x + (y + z)
  comm : ∀ x y : X, x + y = y + x
  dup : ∀ x : X, x + x = 0

open Two
variable {X Y : Type} [Two X] [Two Y]

instance prodTwo : Two (X × Y) where
  zero := (0, 0)
  add u v := (u.1 + v.1, u.2 + v.2)
  zeroL x := Prod.ext (zeroL x.1) (zeroL x.2)
  zeroR x := Prod.ext (zeroR x.1) (zeroR x.2)
  assoc x y z := Prod.ext (assoc x.1 y.1 z.1) (assoc x.2 y.2 z.2)
  comm x y := Prod.ext (comm x.1 y.1) (comm x.2 y.2)
  dup x := Prod.ext (dup x.1) (dup x.2)

theorem cancel (x y : X) : x + y + y = x := by
  rw [assoc, dup, zeroR]

theorem shuffle (x y z w : X) : (x + y) + (z + w) = (x + z) + (y + w) := by
  rw [assoc x, ← assoc y, comm y z, assoc z, assoc x]

/-- An additive square-zero operator raising a decreasing filtration by k. -/
structure Block (X : Type) [Two X] (k : Int) where
  f : X → X
  F : Int → X → Prop
  linear : ∀ x y, f (x + y) = f x + f y
  fzero : f 0 = 0
  sq : ∀ x, f (f x) = 0
  mono : ∀ {i j x}, i ≤ j → F j x → F i x
  addF : ∀ {i x y}, F i x → F i y → F i (x + y)
  zeroF : ∀ i, F i 0
  shift : ∀ {i x}, F i x → F (i + k) (f x)

variable {k : Int} (A : Block X k)

/-- Equality of representatives modulo im f + F^{t+1}. -/
def Same (t : Int) (u v : X) : Prop :=
  ∃ h e, A.F (t + 1) e ∧ u = v + (A.f h + e)

def Lifts (t s : Int) (u : X) : Prop :=
  ∃ v, A.F (s + 2) (A.f v) ∧ Same A t u v

def Global (t : Int) (u : X) : Prop :=
  ∃ v, A.f v = 0 ∧ Same A t u v

theorem trans {t : Int} {u v w : X} (h : Same A t u v) (g : Same A t v w) :
    Same A t u w := by
  obtain ⟨a, b, hb, rfl⟩ := h
  obtain ⟨c, d, hd, rfl⟩ := g
  exact ⟨c + a, d + b, A.addF hd hb, by rw [assoc w, shuffle (A.f c) d, A.linear]⟩

theorem globalLifts {t : Int} {u : X} (h : Global A t u) (s : Int) :
    Lifts A t s u := by
  obtain ⟨v, hv, g⟩ := h
  exact ⟨v, by rw [hv]; exact A.zeroF _, g⟩

variable (P : Block X 3) (E : Block Y 3)

/-- The block P ⊕ qP, with operator (x,y) ↦ (fx,x+fy). -/
def pair : Block (X × X) 2 where
  f p := (P.f p.1, p.1 + P.f p.2)
  F i p := P.F i p.1 ∧ P.F (i - 2) p.2
  linear u v := Prod.ext (P.linear u.1 v.1) (by
    change u.1 + v.1 + P.f (u.2 + v.2) = u.1 + P.f u.2 + (v.1 + P.f v.2)
    rw [P.linear, shuffle])
  fzero := Prod.ext P.fzero (show (0 : X) + P.f 0 = 0 by rw [zeroL, P.fzero])
  sq u := Prod.ext (P.sq u.1) (by
    change P.f u.1 + P.f (u.1 + P.f u.2) = 0
    rw [P.linear, P.sq, zeroR, dup])
  mono h g := ⟨P.mono h g.1, P.mono (by omega) g.2⟩
  addF h g := ⟨P.addF h.1 g.1, P.addF h.2 g.2⟩
  zeroF i := ⟨P.zeroF i, P.zeroF _⟩
  shift h := ⟨P.mono (by omega) (P.shift h.1),
    P.addF (P.mono (by omega) h.1) (P.mono (by omega) (P.shift h.2))⟩

def shear (p : X × X) : X × X := (p.1 + P.f p.2, p.2)

theorem shearLinear (p q : X × X) : shear P (p + q) = shear P p + shear P q := by
  refine Prod.ext ?_ rfl
  change p.1 + q.1 + P.f (p.2 + q.2) = p.1 + P.f p.2 + (q.1 + P.f q.2)
  rw [P.linear, shuffle]

theorem involution (p : X × X) : shear P (shear P p) = p :=
  Prod.ext (cancel p.1 (P.f p.2)) rfl

theorem shearMem {i : Int} {p : X × X} (h : (pair P).F i p) :
    (pair P).F i (shear P p) :=
  ⟨P.addF h.1 (P.mono (by omega) (P.shift h.2)), h.2⟩

theorem filtered (i : Int) (p : X × X) :
    (pair P).F i (shear P p) ↔ (pair P).F i p := by
  refine ⟨fun h => ?_, shearMem P⟩
  have g := shearMem P h
  rw [involution] at g
  exact g

theorem conjugacy (p : X × X) :
    shear P ((pair P).f p) = (0, (shear P p).1) := by
  refine Prod.ext ?_ rfl
  change P.f p.1 + P.f (p.1 + P.f p.2) = 0
  rw [P.linear, P.sq, zeroR, dup]

theorem pairBound (t : Int) (p : X × X) :
    (pair P).F (t + 3) ((pair P).f p) ↔ P.F (t + 1) (p.1 + P.f p.2) := by
  rw [← filtered P, conjugacy]
  change (P.F (t + 3) 0 ∧ P.F (t + 3 - 2) (p.1 + P.f p.2)) ↔ _
  rw [show t + 3 - 2 = t + 1 by omega, and_iff_right (P.zeroF _)]

/-- Stronger than a cycle correction: the low-degree part is a boundary. -/
theorem cancelPair {t : Int} {p : X × X} (h : (pair P).F (t + 3) ((pair P).f p)) :
    Same (pair P) t p 0 := by
  refine ⟨(p.2, 0), (p.1 + P.f p.2, 0), ⟨(pairBound P t p).mp h, P.zeroF _⟩, ?_⟩
  rw [zeroL]
  apply Prod.ext
  · change p.1 = P.f p.2 + (p.1 + P.f p.2)
    rw [← assoc, comm (P.f p.2), cancel]
  · change p.2 = p.2 + P.f 0 + 0
    rw [P.fzero, zeroR, zeroR]

/-- Direct statement in ker d + F^{t+1}, with an explicit boundary witness. -/
theorem cyclePair {t : Int} {p : X × X} (h : (pair P).F (t + 3) ((pair P).f p)) :
    ∃ z e, (pair P).f z = 0 ∧ (pair P).F (t + 1) e ∧ p = z + e := by
  obtain ⟨a, e, he, hw⟩ := cancelPair P h
  rw [zeroL] at hw
  exact ⟨(pair P).f a, e, (pair P).sq a, he, hw⟩

/-- P ⊕ qP ⊕ E after the initial graded splitting. -/
def total : Block ((X × X) × Y) 2 where
  f u := ((pair P).f u.1, E.f u.2)
  F i u := (pair P).F i u.1 ∧ E.F i u.2
  linear u v := Prod.ext ((pair P).linear u.1 v.1) (E.linear u.2 v.2)
  fzero := Prod.ext (pair P).fzero E.fzero
  sq u := Prod.ext ((pair P).sq u.1) (E.sq u.2)
  mono h g := ⟨(pair P).mono h g.1, E.mono h g.2⟩
  addF h g := ⟨(pair P).addF h.1 g.1, E.addF h.2 g.2⟩
  zeroF i := ⟨(pair P).zeroF i, E.zeroF i⟩
  shift g := ⟨(pair P).shift g.1, E.mono (by omega) (E.shift g.2)⟩

theorem sameTotal (t : Int) (u v : (X × X) × Y) :
    Same (total P E) t u v ↔ Same (pair P) t u.1 v.1 ∧ Same E t u.2 v.2 := by
  constructor
  · rintro ⟨a, b, hb, rfl⟩
    exact ⟨⟨a.1, b.1, hb.1, rfl⟩, ⟨a.2, b.2, hb.2, rfl⟩⟩
  · rintro ⟨⟨a, b, hb, ha⟩, ⟨c, d, hd, hc⟩⟩
    exact ⟨(a, c), (b, d), ⟨hb, hd⟩, Prod.ext ha hc⟩

/-- At every strictly higher stage the image consists precisely of zero in
the pair quotient together with the corresponding residual image. -/
theorem reduce {t s : Int} (ht : t < s) (u : (X × X) × Y) :
    Lifts (total P E) t s u ↔ Same (pair P) t u.1 0 ∧ Lifts E t s u.2 := by
  constructor
  · rintro ⟨v, hv, h⟩
    obtain ⟨hp, he⟩ := (sameTotal P E t u v).mp h
    have g : (pair P).F (t + 3) ((pair P).f v.1) :=
      (pair P).mono (j := s + 2) (by omega) hv.1
    exact ⟨trans (pair P) hp (cancelPair P g), ⟨v.2, hv.2, he⟩⟩
  · rintro ⟨hp, v, hv, he⟩
    have g : (pair P).F (s + 2) ((pair P).f 0) := by
      rw [(pair P).fzero]
      exact (pair P).zeroF _
    exact ⟨(0, v), ⟨g, hv⟩, (sameTotal P E _ _ _).mpr ⟨hp, he⟩⟩

/-- The E-filtration has degrees only in [r,r+c]. -/
structure Support (r c : Int) : Prop where
  low : ∀ y, E.F r y
  high : ∀ {i y}, r + c < i → E.F i y → y = 0

variable {r c t s : Int}

theorem residual {y : Y} (b : Support E r c) (cut : t < r ∨ r + c < s + 2)
    (h : Lifts E t s y) : Global E t y := by
  obtain ⟨v, hv, he⟩ := h
  rcases cut with ht | hs
  · have g : Same E t v 0 :=
      ⟨0, v, E.mono (by omega) (b.low v), by rw [E.fzero, zeroL, zeroL]⟩
    exact ⟨0, E.fzero, trans E he g⟩
  · exact ⟨v, b.high hs hv, he⟩

/-- Stage-dependent extension: t below r requires only one more step,
and above r one may stop as soon as s+2 exceeds the top degree. -/
theorem extension (b : Support E r c) (ht : t < s) (cut : t < r ∨ r + c < s + 2)
    (u : (X × X) × Y) : Lifts (total P E) t s u ↔ Global (total P E) t u := by
  constructor
  · intro h
    obtain ⟨hp, he⟩ := (reduce P E ht u).mp h
    obtain ⟨v, hv, he'⟩ := residual E b cut he
    exact ⟨(0, v), Prod.ext (pair P).fzero hv, (sameTotal P E _ _ _).mpr ⟨hp, he'⟩⟩
  · exact fun h => globalLifts (total P E) h s

def horizon (c : Int) : Int := max 1 (c - 1)

theorem bound (b : Support E r c) (t : Int) (u : (X × X) × Y) :
    Lifts (total P E) t (t + horizon c) u ↔ Global (total P E) t u := by
  unfold horizon
  exact extension P E b (by omega) (by omega) u

theorem forever (b : Support E r c) (t : Int) (u : (X × X) × Y) :
    Lifts (total P E) t (t + horizon c) u ↔ ∀ s, t ≤ s → Lifts (total P E) t s u := by
  constructor
  · exact fun h s _ => globalLifts (total P E) ((bound P E b t u).mp h) s
  · exact fun h => h _ (by unfold horizon; omega)

end Split322
#print axioms Split322.prodTwo
#print axioms Split322.cancel
#print axioms Split322.shuffle
#print axioms Split322.Same
#print axioms Split322.Lifts
#print axioms Split322.Global
#print axioms Split322.trans
#print axioms Split322.globalLifts
#print axioms Split322.pair
#print axioms Split322.shear
#print axioms Split322.shearLinear
#print axioms Split322.involution
#print axioms Split322.shearMem
#print axioms Split322.filtered
#print axioms Split322.conjugacy
#print axioms Split322.pairBound
#print axioms Split322.cancelPair
#print axioms Split322.cyclePair
#print axioms Split322.total
#print axioms Split322.sameTotal
#print axioms Split322.reduce
#print axioms Split322.residual
#print axioms Split322.extension
#print axioms Split322.horizon
#print axioms Split322.bound
#print axioms Split322.forever

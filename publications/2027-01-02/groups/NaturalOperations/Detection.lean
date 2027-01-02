import Std

/-!
Partial verification of restricted natural transformations.

F and G stand for L_h and L_j. The arrows need no category laws here:
commutation with each arrow separately is enough. The operations in a
diagram can be instantiated by vector-space operations. The span and
probe hypotheses, and the construction of compatible representatives
for good values, must be verified in the concrete module category.
-/
namespace Detection

variable {O K : Type} {Arr : O → O → Type}

structure Diagram (Arr : O → O → Type) (K : Type) where
  obj : O → Type
  zero : ∀ X, obj X
  add : ∀ X, obj X → obj X → obj X
  smul : ∀ X, K → obj X → obj X
  map : ∀ {X Y}, Arr X Y → obj X → obj Y

structure Op (F G : Diagram Arr K) where
  app : ∀ X, F.obj X → G.obj X
  zero : ∀ X, app X (F.zero X) = G.zero X
  add : ∀ X x y, app X (F.add X x y) = G.add X (app X x) (app X y)
  smul : ∀ X c x, app X (F.smul X c x) = G.smul X c (app X x)
  nat : ∀ {X Y} (f : Arr X Y) x, G.map f (app X x) = app Y (F.map f x)

variable {F G H : Diagram Arr K} {W : O} {u : F.obj W}

def eval (u : F.obj W) (a : Op F G) : G.obj W := a.app W u

def Spans (F G : Diagram Arr K) (W : O) (u : F.obj W) : Prop :=
  ∀ X (x : F.obj X), ∃ (P : O) (p : F.obj P) (π : Arr P W) (f : Arr P X),
    F.map π p = u ∧ F.map f p = x ∧ Function.Injective (G.map π)

theorem detect (cover : Spans F G W u) :
    Function.Injective (eval (G := G) u) := by
  intro a b eq
  have e : a.app = b.app := by
    funext X x
    obtain ⟨P, p, π, f, hp, hx, inj⟩ := cover X x
    have ep : a.app P p = b.app P p := by
      apply inj
      rw [a.nat, b.nat, hp]
      exact eq
    rw [← hx, ← a.nat, ← b.nat, ep]
  cases a
  cases b
  cases e
  rfl

/- R indexes cycle representatives w on W; cls forgets boundaries.
B indexes monomials of degree t+1 and coeff b w models the corresponding
coefficient of (j+h)w. The readout rule is a hypothesis on actual arrows
out of I; it does not assume that any coefficient vanishes on evaluations. -/
structure Probes (F G : Diagram Arr K) (W : O) (u : F.obj W)
    (R B : Type) where
  I : O
  k : O
  π : Arr I W
  φ : B → Arr I k
  p : F.obj I
  lift : F.map π p = u
  kill : ∀ b, F.map (φ b) p = F.zero k
  cls : R → G.obj W
  coeff : B → R → G.obj k
  read : ∀ b y w, G.map π y = cls w → G.map (φ b) y = coeff b w

variable {R B : Type} (q : Probes F G W u R B)

def Good (w : R) : Prop := ∀ b, q.coeff b w = G.zero q.k

theorem necessary (a : Op F G) (w : R) (e : eval u a = q.cls w) :
    Good q w := by
  have lift : G.map q.π (a.app q.I q.p) = q.cls w := by
    rw [a.nat, q.lift]
    exact e
  intro b
  rw [← q.read b _ _ lift, a.nat, q.kill, a.zero]

/- Descent data for a candidate operation: the two class maps on common
representatives preserve zero, addition, scalar action and arrows in
the paired sense below. Only equality of source classes, not equality
of representatives, has to imply equality of target classes. -/
structure Reps (F G : Diagram Arr K) where
  rep : O → Type
  src : ∀ X, rep X → F.obj X
  dst : ∀ X, rep X → G.obj X
  onto : ∀ X, Function.Surjective (src X)
  same : ∀ X r s, src X r = src X s → dst X r = dst X s
  zero : ∀ X, ∃ r, src X r = F.zero X ∧ dst X r = G.zero X
  add : ∀ X r s, ∃ v, src X v = F.add X (src X r) (src X s) ∧
    dst X v = G.add X (dst X r) (dst X s)
  smul : ∀ X c r, ∃ v, src X v = F.smul X c (src X r) ∧
    dst X v = G.smul X c (dst X r)
  map : ∀ {X Y} (f : Arr X Y) r, ∃ v, src Y v = F.map f (src X r) ∧
    dst Y v = G.map f (dst X r)

variable (d : Reps F G)

noncomputable def act (X : O) (x : F.obj X) : G.obj X :=
  d.dst X (Classical.choose (d.onto X x))

theorem onRep (X : O) (r : d.rep X) :
    act d X (d.src X r) = d.dst X r :=
  d.same X _ r (Classical.choose_spec (d.onto X _))

noncomputable def descend : Op F G where
  app := act d
  zero := by
    intro X
    obtain ⟨r, hr, hs⟩ := d.zero X
    rw [← hr, onRep, hs]
  add := by
    intro X x y
    obtain ⟨r,rfl⟩ := d.onto X x
    obtain ⟨s,rfl⟩ := d.onto X y
    obtain ⟨v,hv,hw⟩ := d.add X r s
    rw [← hv, onRep, hw, onRep, onRep]
  smul := by
    intro X c x
    obtain ⟨r,rfl⟩ := d.onto X x
    obtain ⟨v,hv,hw⟩ := d.smul X c r
    rw [← hv, onRep, hw, onRep]
  nat := by
    intro X Y f x
    obtain ⟨r,rfl⟩ := d.onto X x
    obtain ⟨v,hv,hw⟩ := d.map f r
    rw [← hv, onRep, onRep, hw]

def Represents (x : F.obj W) (y : G.obj W) : Prop :=
  ∃ r, d.src W r = x ∧ d.dst W r = y

theorem value (x : F.obj W) (y : G.obj W) (h : Represents d x y) :
    eval x (descend d) = y := by
  obtain ⟨r,rfl,rfl⟩ := h
  exact onRep d W r

theorem classify (cover : Spans F G W u)
    (make : ∀ w, Good q w → ∃ d : Reps F G, Represents d u (q.cls w))
    (w : R) : Good q w ↔
      ∃ a : Op F G, eval u a = q.cls w ∧
        ∀ b : Op F G, eval u b = q.cls w → b = a := by
  constructor
  · intro hw
    obtain ⟨r,hr⟩ := make w hw
    have e := value r u (q.cls w) hr
    exact ⟨descend r, e, fun _ h => detect cover (h.trans e.symm)⟩
  · rintro ⟨a,h,_⟩
    exact necessary q a w h

def comp (b : Op G H) (a : Op F G) : Op F H where
  app := fun X x => b.app X (a.app X x)
  zero := by intro X; rw [a.zero, b.zero]
  add := by intro X x y; rw [a.add, b.add]
  smul := by intro X c x; rw [a.smul, b.smul]
  nat := by intro X Y f x; rw [b.nat, a.nat]

/- Composition reduces to three representative calculations at W. -/
theorem compose (cover : Spans F H W u)
    (e : Reps G H) (g : Reps F H) (y : G.obj W) (z : H.obj W)
    (hd : Represents d u y) (he : Represents e y z) (hg : Represents g u z) :
    comp (descend e) (descend d) = descend g := by
  apply detect cover
  change eval (eval u (descend d)) (descend e) = eval u (descend g)
  rw [value d u y hd, value e y z he, value g u z hg]

end Detection

#print axioms Detection.eval
#print axioms Detection.Spans
#print axioms Detection.detect
#print axioms Detection.Good
#print axioms Detection.necessary
#print axioms Detection.act
#print axioms Detection.onRep
#print axioms Detection.descend
#print axioms Detection.Represents
#print axioms Detection.value
#print axioms Detection.classify
#print axioms Detection.comp
#print axioms Detection.compose

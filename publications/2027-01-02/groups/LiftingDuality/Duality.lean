import Std

/-!
C322. Abstract obstruction duality, in characteristic two.
The quotient here is the obstruction space (denominator ker d + F^(t+1)),
not the natural-operation space (denominator im d + F^(t+1)).
Indices are integral, as for a filtration extended constantly at both ends.

Inputs: the elementary vector-space laws used below, a symmetric perfect
ambient pairing, self-duality of the filtration, a self-adjoint square-zero
linear map raising filtration by two, and the general linear-algebra fact
that each linear subspace admits a linear retraction. No orthogonal-image
or preimage formula, nor any property of the obstruction pairing, is input.
We do not construct the concrete truncated algebra or its top pairing.
-/

namespace C322

class PlusTwo (V : Type) extends Add V, Zero V where
  assoc : ∀ x y z : V, (x + y) + z = x + (y + z)
  comm : ∀ x y : V, x + y = y + x
  zeroAdd : ∀ x : V, 0 + x = x
  twice : ∀ x : V, x + x = 0

variable {V K : Type} [PlusTwo V] [PlusTwo K] [Mul K]

theorem cancel (x y : V) : x + y = 0 ↔ x = y := by
  constructor
  · intro h
    calc
      x = x + (y + y) := by rw [PlusTwo.twice, PlusTwo.comm, PlusTwo.zeroAdd]
      _ = y := by rw [← PlusTwo.assoc, h, PlusTwo.zeroAdd]
  · intro h
    rw [h, PlusTwo.twice]

theorem shuffle (x y z w : V) : (x + y) + (z + w) = (x + z) + (y + w) := by
  rw [PlusTwo.assoc, ← PlusTwo.assoc y z, PlusTwo.comm y z,
    PlusTwo.assoc z, ← PlusTwo.assoc]

structure Closed (scale : K → V → V) (S : V → Prop) : Prop where
  zero : S 0
  add : ∀ x y, S x → S y → S (x + y)
  smul : ∀ a x, S x → S (scale a x)

structure Data (V K : Type) [PlusTwo V] [PlusTwo K] [Mul K] where
  n : Int
  scale : K → V → V
  smAdd : ∀ a x y, scale a (x + y) = scale a x + scale a y
  split : ∀ S, Closed scale S → ∃ P : V → V,
    (∀ x y, P (x + y) = P x + P y) ∧
    (∀ a x, P (scale a x) = scale a (P x)) ∧
    (∀ x, S (P x)) ∧ ∀ x, S x → P x = x
  p : V → V → K
  symm : ∀ x y, p x y = p y x
  pAdd : ∀ x y z, p (x + y) z = p x z + p y z
  pSm : ∀ a x y, p (scale a x) y = a * p x y
  nd : ∀ x, (∀ y, p x y = 0) → x = 0
  represent : ∀ f : V → K, (∀ x y, f (x + y) = f x + f y) →
    (∀ a x, f (scale a x) = a * f x) → ∃ y, ∀ x, f x = p x y
  F : Int → V → Prop
  closedF : ∀ i, Closed scale (F i)
  mono : ∀ {i j x}, i ≤ j → F j x → F i x
  orth : ∀ i y, (∀ x, F i x → p x y = 0) ↔ F (n + 1 - i) y
  d : V → V
  dAdd : ∀ x y, d (x + y) = d x + d y
  dSm : ∀ a x, d (scale a x) = scale a (d x)
  sq : ∀ x, d (d x) = 0
  raise : ∀ {i x}, F i x → F (i + 2) (d x)
  adj : ∀ x y, p (d x) y = p x (d y)

namespace Data
variable (D : Data V K) {t s i j : Int}

theorem pZero (y : V) : D.p 0 y = 0 := by
  have h := D.pAdd 0 0 y
  rwa [PlusTwo.zeroAdd, PlusTwo.twice] at h

theorem dZero : D.d 0 = 0 := by
  have h := D.dAdd 0 0
  rwa [PlusTwo.zeroAdd, PlusTwo.twice] at h

/-- Double annihilator, derived using ordinary subspace retractions. -/
theorem doubleOrth (S : V → Prop) (hs : Closed D.scale S) (x : V)
    (h : ∀ y, (∀ z, S z → D.p z y = 0) → D.p x y = 0) : S x := by
  obtain ⟨P, pa, pm, ps, pf⟩ := D.split S hs
  have hx : x + P x = 0 := by
    apply D.nd
    intro z
    obtain ⟨y, hy⟩ := D.represent (fun w => D.p (w + P w) z)
      (by intro a b; rw [pa, shuffle, D.pAdd])
      (by intro a b; rw [pm, ← D.smAdd, D.pSm])
    rw [hy]
    apply h
    intro w hw
    rw [← hy, pf w hw, PlusTwo.twice, D.pZero]
  rw [(cancel _ _).mp hx]
  exact ps x

theorem imageClosed (S : V → Prop) (hs : Closed D.scale S) :
    Closed D.scale (fun y => ∃ x, S x ∧ y = D.d x) := by
  constructor
  · exact ⟨0, hs.zero, D.dZero.symm⟩
  · rintro _ _ ⟨x,hx,rfl⟩ ⟨y,hy,rfl⟩
    exact ⟨x + y, hs.add x y hx hy, (D.dAdd x y).symm⟩
  · rintro a _ ⟨x,hx,rfl⟩
    exact ⟨D.scale a x, hs.smul a x hx, (D.dSm a x).symm⟩

def Low (t : Int) (x : V) : Prop := D.F (t + 2) (D.d x)
def Van (t : Int) (x : V) : Prop := ∃ z, D.F (t + 1) z ∧ D.d x = D.d z

theorem denominator (t : Int) (x : V) :
    D.Van t x ↔ ∃ a b, D.d a = 0 ∧ D.F (t + 1) b ∧ x = a + b := by
  constructor
  · rintro ⟨b,hb,he⟩
    refine ⟨x + b, b, ?_, hb, ?_⟩
    · rw [D.dAdd, he, PlusTwo.twice]
    · rw [PlusTwo.assoc, PlusTwo.twice, PlusTwo.comm, PlusTwo.zeroAdd]
  · rintro ⟨a,b,ha,hb,rfl⟩
    exact ⟨b,hb,by rw [D.dAdd, ha, PlusTwo.zeroAdd]⟩

theorem vanLow (t : Int) (x : V) (hx : D.Van t x) : D.Low t x := by
  obtain ⟨z,hz,h⟩ := hx
  unfold Low
  rw [h]
  exact D.mono (by omega : t + 2 ≤ t + 1 + 2) (D.raise hz)

theorem radical (h : t + s + 2 = D.n) (x : V) :
    D.Van t x ↔ ∀ y, D.Low s y → D.p x (D.d y) = 0 := by
  have eq : D.n + 1 - (t + 1) = s + 2 := by omega
  constructor
  · rintro ⟨z,hz,hx⟩ y hy
    rw [← D.adj, hx, D.adj]
    exact (D.orth (t + 1) (D.d y)).mpr (by rw [eq]; exact hy) z hz
  · intro hx
    apply D.doubleOrth _ (D.imageClosed _ (D.closedF (t + 1))) (D.d x)
    intro y hy
    rw [D.adj]
    apply hx
    unfold Low
    rw [← eq, ← D.orth]
    intro z hz
    rw [← D.adj]
    exact hy _ ⟨z,hz,rfl⟩

def Rel (t : Int) (x y : {w // D.Low t w}) : Prop := D.Van t (x.val + y.val)
def B (t : Int) := Quot (D.Rel t)
def cls (t : Int) (x : {w // D.Low t w}) : D.B t := Quot.mk (D.Rel t) x

theorem relTest (h : t + s + 2 = D.n) (x y : {w // D.Low t w}) :
    D.Rel t x y ↔ ∀ z : {w // D.Low s w}, D.p x.val (D.d z.val) = D.p y.val (D.d z.val) := by
  unfold Rel
  rw [D.radical h]
  constructor
  · intro r z
    have e := r z.val z.property
    rwa [D.pAdd, cancel] at e
  · intro r z hz
    rw [D.pAdd, cancel]
    exact r ⟨z,hz⟩

def eval (h : t + s + 2 = D.n) (y : {w // D.Low s w}) : D.B t → K :=
  Quot.lift (fun x => D.p x.val (D.d y.val)) (fun x x' r => (D.relTest h x x').mp r y)

theorem swap (x y : V) : D.p x (D.d y) = D.p y (D.d x) := by
  rw [← D.adj, D.symm]

def form (h : t + s + 2 = D.n) (a : D.B t) : D.B s → K :=
  Quot.lift (fun y => D.eval h y a) (by
    intro y y' r
    refine Quot.inductionOn a ?_
    intro x
    change D.p x.val (D.d y.val) = D.p x.val (D.d y'.val)
    rw [D.swap x.val y.val, D.swap x.val y'.val]
    exact (D.relTest (by omega : s + t + 2 = D.n) y y').mp r x)

theorem formCls (h : t + s + 2 = D.n) (x : {w // D.Low t w}) (y : {w // D.Low s w}) :
    D.form h (D.cls t x) (D.cls s y) = D.p x.val (D.d y.val) := rfl

theorem flip (h : t + s + 2 = D.n) (a : D.B t) (b : D.B s) :
    D.form h a b = D.form (by omega : s + t + 2 = D.n) b a := by
  refine Quot.inductionOn a ?_
  intro x
  refine Quot.inductionOn b ?_
  intro y
  exact D.swap x.val y.val

theorem clsEq (h : t + s + 2 = D.n) (x y : {w // D.Low t w}) :
    D.cls t x = D.cls t y ↔ D.Rel t x y := by
  constructor
  · intro e
    apply (D.relTest h x y).mpr
    intro z
    exact congrArg (fun a => D.form h a (D.cls s z)) e
  · exact Quot.sound

theorem leftSep (h : t + s + 2 = D.n) (a a' : D.B t)
    (e : ∀ b, D.form h a b = D.form h a' b) : a = a' := by
  revert e
  refine Quot.inductionOn a ?_
  intro x
  refine Quot.inductionOn a' ?_
  intro y r
  exact Quot.sound ((D.relTest h x y).mpr (fun z => r (D.cls s z)))

theorem rightSep (h : t + s + 2 = D.n) (b b' : D.B s)
    (e : ∀ a, D.form h a b = D.form h a b') : b = b' := by
  apply D.leftSep (by omega : s + t + 2 = D.n)
  intro a
  rw [D.flip, D.flip _ b']
  exact e a

def restrict (le : i ≤ j) : D.B j → D.B i :=
  Quot.lift (fun x => D.cls i ⟨x.val, D.mono (by omega : i + 2 ≤ j + 2) x.property⟩) (by
    intro x y r
    obtain ⟨z,hz,h⟩ := r
    apply Quot.sound
    exact ⟨z,D.mono (by omega : i + 1 ≤ j + 1) hz,h⟩)

theorem adjointRestrict (le : i ≤ j) (hi : i + s + 2 = D.n) (hj : j + t + 2 = D.n)
    (a : D.B j) (b : D.B s) :
    D.form hi (D.restrict le a) b = D.form hj a (D.restrict (by omega : t ≤ s) b) := by
  refine Quot.inductionOn a ?_
  intro x
  refine Quot.inductionOn b ?_
  intro y
  rfl

/-- Removing all operations already realized by a global cycle gives precisely
the denominator above. The boundary d a is allowed, as in the operation quotient. -/
theorem vanGlobal (t : Int) (x : V) :
    D.Van t x ↔ ∃ v a b, D.d v = 0 ∧ D.F (t + 1) b ∧ x = v + (D.d a + b) := by
  rw [D.denominator]
  constructor
  · rintro ⟨v,b,hv,hb,rfl⟩
    exact ⟨v,0,b,hv,hb,by rw [D.dZero, PlusTwo.zeroAdd]⟩
  · rintro ⟨v,a,b,hv,hb,rfl⟩
    exact ⟨v + D.d a,b,by rw [D.dAdd, hv, D.sq, PlusTwo.zeroAdd],hb,
      (PlusTwo.assoc _ _ _).symm⟩

theorem lowClosed (t : Int) : Closed D.scale (D.Low t) := by
  constructor
  · unfold Low
    rw [D.dZero]
    exact (D.closedF _).zero
  · intro x y hx hy
    unfold Low
    rw [D.dAdd]
    exact (D.closedF _).add _ _ hx hy
  · intro a x hx
    unfold Low
    rw [D.dSm]
    exact (D.closedF _).smul _ _ hx

/-- A scalar-valued function on the quotient is linear exactly when its
pullback to the numerator preserves addition and scalar multiplication. -/
structure LinearOn (t : Int) (f : D.B t → K) : Prop where
  add : ∀ x y (hx : D.Low t x) (hy : D.Low t y),
    f (D.cls t ⟨x + y,(D.lowClosed t).add _ _ hx hy⟩) =
      f (D.cls t ⟨x,hx⟩) + f (D.cls t ⟨y,hy⟩)
  smul : ∀ a x (hx : D.Low t x),
    f (D.cls t ⟨D.scale a x,(D.lowClosed t).smul _ _ hx⟩) = a * f (D.cls t ⟨x,hx⟩)

theorem formLinear (h : t + s + 2 = D.n) (b : D.B s) :
    D.LinearOn t (fun a => D.form h a b) := by
  refine Quot.inductionOn b ?_
  intro z
  exact ⟨fun x y _ _ => D.pAdd x y (D.d z.val), fun a x _ => D.pSm a x (D.d z.val)⟩

theorem extend (f : D.B t → K) (hf : D.LinearOn t f) :
    ∃ v, ∀ x (hx : D.Low t x), f (D.cls t ⟨x,hx⟩) = D.p x v := by
  obtain ⟨P,pa,pm,ps,pf⟩ := D.split _ (D.lowClosed t)
  obtain ⟨v,hv⟩ := D.represent (fun x => f (D.cls t ⟨P x,ps x⟩))
    (by
      intro x y
      refine Eq.trans ?_ (hf.add (P x) (P y) (ps x) (ps y))
      exact congrArg (fun u => f (D.cls t u)) (Subtype.ext (pa x y)))
    (by
      intro a x
      refine Eq.trans ?_ (hf.smul a (P x) (ps x))
      exact congrArg (fun u => f (D.cls t u)) (Subtype.ext (pm a x)))
  refine ⟨v,fun x hx => Eq.trans ?_ (hv x)⟩
  exact congrArg (fun u => f (D.cls t u)) (Subtype.ext (pf x hx).symm)

theorem kernelOrth (v : V) (h : ∀ x, D.d x = 0 → D.p x v = 0) :
    ∃ y, v = D.d y := by
  have top : Closed D.scale (fun _ => True) := ⟨trivial,fun _ _ _ _ => trivial,
    fun _ _ _ => trivial⟩
  obtain ⟨y,_,e⟩ := D.doubleOrth _ (D.imageClosed _ top) v (by
    intro w hw
    rw [D.symm]
    apply h
    apply D.nd
    intro z
    rw [D.symm, ← D.adj]
    exact hw _ ⟨z,trivial,rfl⟩)
  exact ⟨y,e⟩

theorem linearZero (f : D.B t → K) (hf : D.LinearOn t f)
    (x : V) (hx : D.Low t x) (hv : D.Van t x) : f (D.cls t ⟨x,hx⟩) = 0 := by
  have hz := (D.lowClosed t).zero
  have e : D.cls t ⟨x,hx⟩ = D.cls t ⟨0 + 0,(D.lowClosed t).add _ _ hz hz⟩ := by
    apply Quot.sound
    change D.Van t (x + (0 + 0))
    rw [PlusTwo.zeroAdd, PlusTwo.comm, PlusTwo.zeroAdd]
    exact hv
  rw [e, hf.add 0 0 hz hz, PlusTwo.twice]

theorem onto (h : t + s + 2 = D.n) (f : D.B t → K) (hf : D.LinearOn t f) :
    ∃ b : D.B s, ∀ a, f a = D.form h a b := by
  obtain ⟨v,hv⟩ := D.extend f hf
  have kill : ∀ x, D.Van t x → D.p x v = 0 := by
    intro x hx
    rw [← hv x (D.vanLow t x hx)]
    exact D.linearZero f hf x _ hx
  obtain ⟨y,rfl⟩ := D.kernelOrth v (by
    intro x hx
    exact kill x ⟨0,(D.closedF _).zero,hx.trans D.dZero.symm⟩)
  have hy : D.Low s y := by
    unfold Low
    rw [show s + 2 = D.n + 1 - (t + 1) by omega, ← D.orth]
    intro x hx
    exact kill x ⟨x,hx,rfl⟩
  refine ⟨D.cls s ⟨y,hy⟩, ?_⟩
  intro a
  refine Quot.inductionOn a ?_
  intro u
  exact hv u.val u.property

/-- Every linear functional on either quotient is represented by a unique
class of the complementary quotient (swap t and s for the other side). -/
theorem perfect (h : t + s + 2 = D.n) (f : D.B t → K) :
    D.LinearOn t f ↔ ∃ b : D.B s, (∀ a, f a = D.form h a b) ∧
      ∀ c, (∀ a, f a = D.form h a c) → c = b := by
  constructor
  · intro hf
    obtain ⟨b,hb⟩ := D.onto h f hf
    exact ⟨b,hb,fun c hc => D.rightSep h c b (fun a => (hc a).symm.trans (hb a))⟩
  · rintro ⟨b,hb,_⟩
    rw [show f = (fun a => D.form h a b) from funext hb]
    exact D.formLinear h b

end Data
end C322
#print axioms C322.cancel
#print axioms C322.shuffle
#print axioms C322.Data.pZero
#print axioms C322.Data.dZero
#print axioms C322.Data.doubleOrth
#print axioms C322.Data.imageClosed
#print axioms C322.Data.Low
#print axioms C322.Data.Van
#print axioms C322.Data.denominator
#print axioms C322.Data.vanLow
#print axioms C322.Data.radical
#print axioms C322.Data.Rel
#print axioms C322.Data.B
#print axioms C322.Data.cls
#print axioms C322.Data.relTest
#print axioms C322.Data.eval
#print axioms C322.Data.swap
#print axioms C322.Data.form
#print axioms C322.Data.formCls
#print axioms C322.Data.flip
#print axioms C322.Data.clsEq
#print axioms C322.Data.leftSep
#print axioms C322.Data.rightSep
#print axioms C322.Data.restrict
#print axioms C322.Data.adjointRestrict
#print axioms C322.Data.vanGlobal
#print axioms C322.Data.lowClosed
#print axioms C322.Data.formLinear
#print axioms C322.Data.extend
#print axioms C322.Data.kernelOrth
#print axioms C322.Data.linearZero
#print axioms C322.Data.onto
#print axioms C322.Data.perfect

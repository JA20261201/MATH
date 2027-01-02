import Std

/- Coordinate certificate for thm:grid.  Work with the additive groups
   underlying the vector spaces; cells below may already include a scalar.
   K is the common terminal space.  Rather than testing every coordinate
   separately we test two weighted markers on M:

   * o on each positive pure cell N^(j+1)h or N^(j+1)v has weight n^j b
     for the endpoint b of that row (zero elsewhere).
   * e=(ea,eb) on final cells of length-r rows has weights (a,b) on v
     and (0,b) on h (zero elsewhere).

   Different endpoints need not be independent. The Rows hypothesis below
   is a projected, local arrow table, not injectivity of the markers.
   The certificate does not construct the direct sum, verify the table
   from a basis implementation, or prove the relations with cohomology. -/
namespace MixedMarkers

variable {K M : Type} [Zero K] [Add K] [Zero M] [Add M]

structure Data (K : Type) [Zero K] [Add K] where
  n : K → K
  L : K → K
  R : K → K → Prop
  S : K → K → Prop
  W : K → Prop
  D : K → Prop -- W prime
  C : K → Prop
  left : ∀ a : K, 0 + a = a
  right : ∀ a : K, a + 0 = a
  shuffle : ∀ a b c d : K, (a+b)+(c+d) = (a+c)+(b+d)
  R0 : R 0 0
  S0 : S 0 0
  W0 : W 0
  D0 : D 0
  C0 : C 0
  Radd : ∀ {a b c d}, R a b → R c d → R (a+c) (b+d)
  Sadd : ∀ {a b c d}, S a b → S c d → S (a+c) (b+d)
  Wadd : ∀ {a b}, W a → W b → W (a+b)
  Dadd : ∀ {a b}, D a → D b → D (a+b)
  Cadd : ∀ {a b}, C a → C b → C (a+b)
  inR : ∀ {a}, W a → R 0 a
  inS : ∀ {a}, D a → S 0 a
  kerS : ∀ {a}, C a → S a 0
  nested : ∀ {a b}, R a b → S a b
  sub : ∀ {a}, W a → D a
  lower : ∀ {a b}, S a b → R (L a) (L b)
  lowerD : ∀ {a}, D a → W (L a)
  L0 : L 0 = 0
  nD : ∀ a, D (n a)
  nC : ∀ a, C (n a)

-- Projection order: P(Xx), P(Nx), o(Tx), ea(Tx), eb(Tx), o(Nx), eb(Xx), Yx.
-- P is the K-coordinate projection.  Zero rows include the inner grid
-- cells and intermediate odd u-cells (n annihilates odd endpoints).
inductive Rows (d : Data K) : K → K → K → K → K → K → K → K → Prop where
  | empty : Rows d 0 0 0 0 0 0 0 0
  | base (k : K) : Rows d 0 (d.n k) 0 0 0 0 0 0
  | short {b} : d.W b → Rows d 0 0 0 0 0 0 0 b
  | mediumHead {b} : d.D b → Rows d 0 0 0 0 0 b 0 b
  | mediumEnd {b} : d.D b → Rows d 0 0 0 0 0 0 0 (d.L b)
  | fullHead (b : K) : Rows d 0 0 0 0 0 b b b
  | interior (k : K) : Rows d 0 0 0 0 0 (d.n k) 0 (d.n k)
  | uFirst {a b} : d.R a b → Rows d a 0 b 0 0 0 0 0
  | uLast {a b} : d.R a b → Rows d 0 a 0 a b 0 0 0
  | uExtra {a b} : d.S a b → Rows d (d.L a) a (d.L b) a b 0 0 0
  | z {c} : d.C c → Rows d (d.L c) c 0 0 0 0 0 0
  | plus {a b c e f g h i A B C E F G H I} :
      Rows d a b c e f g h i → Rows d A B C E F G H I →
      Rows d (a+A) (b+B) (c+C) (e+E) (f+F) (g+G) (h+H) (i+I)

variable (d : Data K)

def Shift (P : K → Prop) (a b : K) : Prop :=
  ∃ t, P t ∧ a = b + t

include d in
theorem shiftSum {P : K → Prop} (cl : ∀ {i j}, P i → P j → P (i+j))
    {a b c e : K} (h : Shift P a b) (k : Shift P c e) :
    Shift P (a+c) (b+e) := by
  rcases h with ⟨x,hx,rfl⟩
  rcases k with ⟨y,hy,rfl⟩
  exact ⟨x+y,cl hx hy,d.shuffle b x e y⟩

theorem coordinates {a b c e f g h i : K} (r : Rows d a b c e f g h i) :
    d.R a c ∧ d.S e f ∧ Shift d.C b e ∧ Shift d.W i g ∧ Shift d.D i h := by
  have sw (x : K) : Shift d.W x x := ⟨0,d.W0,(d.right x).symm⟩
  have sd (x : K) : Shift d.D x x := ⟨0,d.D0,(d.right x).symm⟩
  have sc (x : K) : Shift d.C x x := ⟨0,d.C0,(d.right x).symm⟩
  have w {x : K} (hx : d.W x) : Shift d.W x 0 := ⟨x,hx,(d.left x).symm⟩
  have t {x : K} (hx : d.D x) : Shift d.D x 0 := ⟨x,hx,(d.left x).symm⟩
  have z {x : K} (hx : d.C x) : Shift d.C x 0 := ⟨x,hx,(d.left x).symm⟩
  induction r with
  | empty => exact ⟨d.R0,d.S0,sc _,sw _,sd _⟩
  | base k => exact ⟨d.R0,d.S0,z (d.nC k),sw _,sd _⟩
  | short hx => exact ⟨d.R0,d.S0,sc _,w hx,t (d.sub hx)⟩
  | mediumHead hx => exact ⟨d.R0,d.S0,sc _,sw _,t hx⟩
  | mediumEnd hx => exact ⟨d.R0,d.S0,sc _,w (d.lowerD hx),t (d.sub (d.lowerD hx))⟩
  | fullHead => exact ⟨d.R0,d.S0,sc _,sw _,sd _⟩
  | interior k => exact ⟨d.R0,d.S0,sc _,sw _,t (d.nD k)⟩
  | uFirst hx => exact ⟨hx,d.S0,sc _,sw _,sd _⟩
  | uLast hx => exact ⟨d.R0,d.nested hx,sc _,sw _,sd _⟩
  | uExtra hx => exact ⟨d.lower hx,hx,sc _,sw _,sd _⟩
  | z hx =>
    have h := d.lower (d.kerS hx)
    rw [d.L0] at h
    exact ⟨h,d.S0,z hx,sw _,sd _⟩
  | plus _ _ p q =>
    rcases p with ⟨p1,p2,p3,p4,p5⟩
    rcases q with ⟨q1,q2,q3,q4,q5⟩
    exact ⟨d.Radd p1 q1,d.Sadd p2 q2,shiftSum d d.Cadd p3 q3,
      shiftSum d d.Wadd p4 q4,shiftSum d d.Dadd p5 q5⟩

structure Grid (M K : Type) [Zero M] [Add M] [Zero K] [Add K] (d : Data K) where
  N : M → M
  T : M → M
  X : M → M
  Y : M → K
  inc : K → M
  P : M → K
  o : M → K
  ea : M → K
  eb : M → K
  pInc : ∀ a, P (inc a) = a
  o0 : o 0 = 0
  ea0 : ea 0 = 0
  eb0 : eb 0 = 0
  table : ∀ x, Rows d (P (X x)) (P (N x)) (o (T x)) (ea (T x))
    (eb (T x)) (o (N x)) (eb (X x)) (Y x)
  addN : ∀ x y, N (x+y) = N x + N y
  addX : ∀ x y, X (x+y) = X x + X y
  addT : ∀ x y, T (x+y) = T x + T y
  addY : ∀ x y, Y (x+y) = Y x + Y y
  addInc : ∀ x y, inc (x+y) = inc x + inc y
  zz : (0 : M) + 0 = 0

variable (m : Grid M K d)

def Odd (a b : K) : Prop :=
  ∃ x v, m.X x = m.inc a ∧ m.T x = m.N v ∧ m.Y v = b

def Even (a b : K) : Prop :=
  ∃ x v, m.N x = m.inc a ∧ m.T x = m.X v ∧ m.Y v = b

theorem oddSound {a b : K} (h : Odd d m a b) : d.R a b := by
  rcases h with ⟨x,v,hx,ht,rfl⟩
  have hr := (coordinates d (m.table x)).1
  rw [hx,m.pInc,ht] at hr
  obtain ⟨w,hw,hy⟩ := (coordinates d (m.table v)).2.2.2.1
  rw [hy]
  simpa only [d.right] using d.Radd hr (d.inR hw)

theorem evenSound {a b : K} (h : Even d m a b) : d.S a b := by
  rcases h with ⟨x,v,hn,ht,rfl⟩
  obtain ⟨_,hs,⟨c,hc,hp⟩,_,_⟩ := coordinates d (m.table x)
  rw [hn,m.pInc] at hp
  rw [ht] at hs hp
  obtain ⟨w,hw,hy⟩ := (coordinates d (m.table v)).2.2.2.2
  rw [hp,hy]
  have hcw : d.S c w := by simpa only [d.right,d.left] using d.Sadd (d.kerS hc) (d.inS hw)
  exact d.Sadd hs hcw

theorem wSound {x : M} (hx : m.N x = 0) : d.W (m.Y x) := by
  obtain ⟨w,hw,hy⟩ := (coordinates d (m.table x)).2.2.2.1
  rw [hy,hx,m.o0,d.left]
  exact hw

theorem primeSound {x : M} (hx : m.X x = 0) : d.D (m.Y x) := by
  obtain ⟨w,hw,hy⟩ := (coordinates d (m.table x)).2.2.2.2
  rw [hy,hx,m.eb0,d.left]
  exact hw

theorem cSound {x : M} {a : K} (ht : m.T x = 0) (hn : m.N x = m.inc a) :
    d.C a := by
  obtain ⟨c,hc,hp⟩ := (coordinates d (m.table x)).2.2.1
  rw [ht,m.ea0,hn,m.pInc,d.left] at hp
  exact hp.symm ▸ hc

/- Prescribed relations and marks are generated by the chosen scaled
   basis cells. The zero combination can be a single scaled cell with
   coefficient zero; in the zero space include a zero generator. -/
inductive Sums (G : K → Prop) : K → Prop where
  | one {a} : G a → Sums G a
  | plus {a b} : Sums G a → Sums G b → Sums G (a+b)

inductive Pairs (G : K → K → Prop) : K → K → Prop where
  | one {a b} : G a b → Pairs G a b
  | plus {a b c e} : Pairs G a b → Pairs G c e → Pairs G (a+c) (b+e)

structure Lifts (d : Data K) (m : Grid M K d) where
  I : K → K → Prop
  J : K → K → Prop
  short : K → Prop
  marked : K → Prop
  term : K → Prop
  genR : ∀ {a b}, d.R a b → Pairs I a b
  genS : ∀ {a b}, d.S a b → Pairs J a b
  genW : ∀ {a}, d.W a → Sums short a
  genD : ∀ {a}, d.D a → Sums marked a
  genC : ∀ {a}, d.C a → Sums term a
  uFirst : ∀ {a b}, I a b → ∃ x v, m.X x = m.inc a ∧ m.T x = m.N v ∧ m.Y v = b
  uLast : ∀ {a b}, J a b → ∃ x v, m.N x = m.inc a ∧ m.T x = m.X v ∧ m.Y v = b
  hShort : ∀ {a}, short a → ∃ x, m.N x = 0 ∧ m.Y x = a
  hMarked : ∀ {a}, marked a → ∃ x, m.X x = 0 ∧ m.Y x = a
  z : ∀ {a}, term a → ∃ x, m.T x = 0 ∧ m.N x = m.inc a

variable (l : Lifts d m)
include l

theorem oddExact {a b : K} : Odd d m a b ↔ d.R a b := by
  refine ⟨oddSound d m, fun hab => ?_⟩
  have gen := l.genR hab
  clear hab
  induction gen with
  | one h => exact l.uFirst h
  | plus _ _ i j =>
    rcases i with ⟨x,v,hx,ht,hy⟩
    rcases j with ⟨x',v',hx',ht',hy'⟩
    exact ⟨x+x',v+v',by rw [m.addX,hx,hx',m.addInc],
      by rw [m.addT,ht,ht',m.addN],by rw [m.addY,hy,hy']⟩

theorem evenExact {a b : K} : Even d m a b ↔ d.S a b := by
  refine ⟨evenSound d m, fun hab => ?_⟩
  have gen := l.genS hab
  clear hab
  induction gen with
  | one h => exact l.uLast h
  | plus _ _ i j =>
    rcases i with ⟨x,v,hx,ht,hy⟩
    rcases j with ⟨x',v',hx',ht',hy'⟩
    exact ⟨x+x',v+v',by rw [m.addN,hx,hx',m.addInc],
      by rw [m.addT,ht,ht',m.addX],by rw [m.addY,hy,hy']⟩

theorem wExact {a : K} : (∃ x, m.N x = 0 ∧ m.Y x = a) ↔ d.W a := by
  constructor
  · rintro ⟨x,hx,rfl⟩
    exact wSound d m hx
  · intro ha
    have gen := l.genW ha
    clear ha
    induction gen with
    | one h => exact l.hShort h
    | plus _ _ i j =>
      rcases i with ⟨x,hx,hy⟩
      rcases j with ⟨y,hx',hy'⟩
      exact ⟨x+y,by rw [m.addN,hx,hx',m.zz],by rw [m.addY,hy,hy']⟩

theorem primeExact {a : K} : (∃ x, m.X x = 0 ∧ m.Y x = a) ↔ d.D a := by
  constructor
  · rintro ⟨x,hx,rfl⟩
    exact primeSound d m hx
  · intro ha
    have gen := l.genD ha
    clear ha
    induction gen with
    | one h => exact l.hMarked h
    | plus _ _ i j =>
      rcases i with ⟨x,hx,hy⟩
      rcases j with ⟨y,hx',hy'⟩
      exact ⟨x+y,by rw [m.addX,hx,hx',m.zz],by rw [m.addY,hy,hy']⟩

theorem cExact {a : K} : (∃ x, m.T x = 0 ∧ m.N x = m.inc a) ↔ d.C a := by
  constructor
  · rintro ⟨x,ht,hn⟩
    exact cSound d m ht hn
  · intro ha
    have gen := l.genC ha
    clear ha
    induction gen with
    | one h => exact l.z h
    | plus _ _ i j =>
      rcases i with ⟨x,hx,hy⟩
      rcases j with ⟨y,hx',hy'⟩
      exact ⟨x+y,by rw [m.addT,hx,hx',m.zz],by rw [m.addN,hy,hy',m.addInc]⟩

end MixedMarkers

#print axioms MixedMarkers.Shift
#print axioms MixedMarkers.shiftSum
#print axioms MixedMarkers.coordinates
#print axioms MixedMarkers.Odd
#print axioms MixedMarkers.Even
#print axioms MixedMarkers.oddSound
#print axioms MixedMarkers.evenSound
#print axioms MixedMarkers.wSound
#print axioms MixedMarkers.primeSound
#print axioms MixedMarkers.cSound
#print axioms MixedMarkers.oddExact
#print axioms MixedMarkers.evenExact
#print axioms MixedMarkers.wExact
#print axioms MixedMarkers.primeExact
#print axioms MixedMarkers.cExact

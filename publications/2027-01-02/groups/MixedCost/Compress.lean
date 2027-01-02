import Std

/- thm:cost. Split coordinates are inputs; no basis or dimension API.
   Quot by head differences is the usual quotient for vector spaces.
   All arguments about the stages and quotient sets below use just
   the displayed laws, not finiteness or a choice of field. -/
namespace Compress

structure Space (A : Type) where
  z : A
  sub : A → A → A
  self : ∀ a, sub a a = z

variable {A B D P Q X Y : Type}

def prod (a : Space A) (b : Space B) : Space (A × B) where
  z := (a.z,b.z)
  sub x y := (a.sub x.1 y.1,b.sub x.2 y.2)
  self _ := Prod.ext (a.self _) (b.self _)

structure Side (A : Type) where
  v : Space A
  edge : A → A → Prop
  mark : A → Prop
  stop : A → Prop
  origin : stop v.z
  terminal : ∀ x, stop x → edge x v.z
  marked : ∀ x, mark x → edge v.z x

def stage (s : Side A) : Nat → A → Prop
  | 0, x => s.stop x
  | t+1, x => ∃ y, s.edge x y ∧ stage s t y

def head (s : Side A) := {x : A // s.edge s.v.z x}

def loss (s : Side A) (t : Nat) (x : A) : Prop :=
  ∃ w, s.mark w ∧ s.edge s.v.z (s.v.sub x w) ∧ stage s t (s.v.sub x w)

def same (s : Side A) (t : Nat) (x y : head s) :=
  loss s t (s.v.sub x.val y.val)

def out (s : Side A) (t : Nat) := Quot (same s t)

structure Arrow (s : Side A) (d : Side B) (j : Nat) where
  f : A → B
  zero : f s.v.z = d.v.z
  sub : ∀ x y, f (s.v.sub x y) = d.v.sub (f x) (f y)
  edge : ∀ x y, s.edge x y → d.edge (f x) (f y)
  mark : ∀ x, s.mark x → d.mark (f x)
  stop : ∀ x, s.stop x → stage d j (f x)

variable {s : Side A} {d : Side B} {j : Nat}

theorem shift (m : Arrow s d j) (t : Nat) (x : A) :
    stage s t x → stage d (j+t) (m.f x) := by
  induction t generalizing x with
  | zero => exact m.stop x
  | succ t ih =>
    rintro ⟨y,h,k⟩
    exact ⟨m.f y,m.edge _ _ h,ih y k⟩

theorem pushLoss (m : Arrow s d j) (t : Nat) (x : A) :
    loss s t x → loss d (j+t) (m.f x) := by
  rintro ⟨w,hw,he,h⟩
  refine ⟨m.f w,m.mark _ hw,?_⟩
  rw [← m.sub,← m.zero]
  exact ⟨m.edge _ _ he,shift m t _ h⟩

def send (m : Arrow s d j) (x : head s) : head d :=
  ⟨m.f x.val,by rw [← m.zero]; exact m.edge _ _ x.property⟩

def induced (m : Arrow s d j) (t : Nat) : out s t → out d (j+t) :=
  Quot.lift (fun x => Quot.mk (same d (j+t)) (send m x)) (by
    intro x y h
    apply Quot.sound
    change loss d (j+t) (d.v.sub (m.f x.val) (m.f y.val))
    rw [← m.sub]
    exact pushLoss m t _ h)

def period (a : Side A) : Arrow a a 1 where
  f := id
  zero := rfl
  sub _ _ := rfl
  edge _ _ := id
  mark _ := id
  stop _ h := ⟨a.v.z,a.terminal _ h,a.origin⟩

/- closed = True is extension by zero on the odd side;
   closed = False is full pullback on the even side. -/
def pad (a : Side A) (b : Space D) (closed : Prop) : Side (A × D) where
  v := prod a.v b
  edge x y := a.edge x.1 y.1 ∧ (closed → x.2 = b.z) ∧ (closed → y.2 = b.z)
  mark x := a.mark x.1 ∧ (closed → x.2 = b.z)
  stop x := a.stop x.1 ∧ (closed → x.2 = b.z)
  origin := ⟨a.origin,fun _ => rfl⟩
  terminal _ h := ⟨a.terminal _ h.1,h.2,fun _ => rfl⟩
  marked _ h := ⟨a.marked _ h.1,fun _ => rfl,h.2⟩

variable (a : Side A) (b : Space D) (c : Prop)

theorem stages (t : Nat) (x : A × D) :
    stage (pad a b c) t x ↔ stage a t x.1 ∧ (c → x.2 = b.z) := by
  induction t generalizing x with
  | zero => exact Iff.rfl
  | succ t ih =>
    constructor
    · rintro ⟨y,h,k⟩
      exact ⟨⟨y.1,h.1,((ih y).mp k).1⟩,h.2.1⟩
    · rintro ⟨⟨y,h,k⟩,hx⟩
      exact ⟨(y,b.z),⟨h,hx,fun _ => rfl⟩,(ih _).mpr ⟨k,fun _ => rfl⟩⟩

theorem losses (t : Nat) (x : A × D) (hx : c → x.2 = b.z) :
    loss (pad a b c) t x ↔ loss a t x.1 := by
  constructor
  · rintro ⟨w,h,g,k⟩
    exact ⟨w.1,h.1,g.1,((stages a b c t _).mp k).1⟩
  · rintro ⟨w,h,g,k⟩
    have h0 : c → b.sub x.2 b.z = b.z := fun hc => by rw [hx hc,b.self]
    exact ⟨(w,b.z),⟨h,fun _ => rfl⟩,⟨g,fun _ => rfl,h0⟩,
      (stages a b c t _).mpr ⟨k,h0⟩⟩

def drop (x : head (pad a b c)) : head a := ⟨x.val.1,x.property.1⟩

def liftHead (x : head a) : head (pad a b c) :=
  ⟨(x.val,b.z), x.property,fun _ => rfl,fun _ => rfl⟩

theorem sameIff (t : Nat) (x y : head (pad a b c)) :
    same (pad a b c) t x y ↔ same a t (drop a b c x) (drop a b c y) := by
  apply losses a b c t ((pad a b c).v.sub x.val y.val)
  intro hc
  change b.sub x.val.2 y.val.2 = b.z
  rw [x.property.2.2 hc,y.property.2.2 hc,b.self]

def down (t : Nat) : out (pad a b c) t → out a t :=
  Quot.lift (fun x => Quot.mk (same a t) (drop a b c x))
    (fun x y h => Quot.sound ((sameIff a b c t x y).mp h))

def up (t : Nat) : out a t → out (pad a b c) t :=
  Quot.lift (fun x => Quot.mk (same (pad a b c) t) (liftHead a b c x))
    (fun _ _ h => Quot.sound ((sameIff a b c t _ _).mpr h))

theorem downUp (t : Nat) (x : out a t) : down a b c t (up a b c t x) = x := by
  induction x using Quot.ind with
  | _ y => rfl

theorem originStage (t : Nat) : stage a t a.v.z := by
  induction t with
  | zero => exact a.origin
  | succ t ih => exact ⟨a.v.z,a.terminal _ a.origin,ih⟩

theorem upDown (hm : a.mark a.v.z) (t : Nat) (x : out (pad a b c) t) :
    up a b c t (down a b c t x) = x := by
  induction x using Quot.ind with
  | _ y =>
    apply Quot.sound
    apply (sameIff a b c t _ _).mpr
    change loss a t (a.v.sub y.val.1 y.val.1)
    rw [a.v.self]
    refine ⟨a.v.z,hm,?_⟩
    rw [a.v.self]
    exact ⟨a.marked _ hm,originStage a t⟩

theorem periodSquare (t : Nat) (x : out (pad a b c) t) :
    down a b c (1+t) (induced (period (pad a b c)) t x) =
    induced (period a) t (down a b c t x) := by
  induction x using Quot.ind with
  | _ y => rfl

/- Transfer of the two maps.  The new forward map may have an
   arbitrary extra component on the old summand. -/
variable (u : Space Y) (v : Space X)

structure Extension (s : Side A) (d : Side B) (u : Space Y) (v : Space X)
    (m : Arrow s d 0) where
  g : A × Y → B × X
  zero : g (s.v.z,u.z) = (d.v.z,v.z)
  sub : ∀ x y, g ((prod s.v u).sub x y) = (prod d.v v).sub (g x) (g y)
  agree : ∀ x, (g (x,u.z)).1 = m.f x

variable {u : Space Y} {v : Space X} {m : Arrow s d 0}

def forward (e : Extension s d u v m) :
    Arrow (pad s u True) (pad d v False) 0 where
  f := e.g
  zero := e.zero
  sub := e.sub
  edge := by
    rintro ⟨x,y⟩ ⟨z,w⟩ ⟨h,k,l⟩
    refine ⟨?_,False.elim,False.elim⟩
    have hy : y = u.z := k trivial
    have hw : w = u.z := l trivial
    rw [hy,hw,e.agree,e.agree]
    exact m.edge _ _ h
  mark := by
    rintro ⟨x,y⟩ ⟨h,k⟩
    refine ⟨?_,False.elim⟩
    have hy : y = u.z := k trivial
    rw [hy,e.agree]
    exact m.mark _ h
  stop := by
    rintro ⟨x,y⟩ ⟨h,k⟩
    apply (stages d v False 0 _).mpr
    refine ⟨?_,False.elim⟩
    have hy : y = u.z := k trivial
    rw [hy,e.agree]
    exact m.stop _ h

def backward (y : Space Y) (x : Space X) (n : Arrow d s 1) :
    Arrow (pad d x False) (pad s y True) 1 where
  f b := (n.f b.1,y.z)
  zero := Prod.ext n.zero rfl
  sub _ _ := Prod.ext (n.sub _ _) (y.self y.z).symm
  edge _ _ h := ⟨n.edge _ _ h.1,fun _ => rfl,fun _ => rfl⟩
  mark _ h := ⟨n.mark _ h.1,fun _ => rfl⟩
  stop _ h := (stages s y True 1 _).mpr ⟨n.stop _ h.1,fun _ => rfl⟩

theorem forwardSquare (e : Extension s d u v m) (t : Nat)
    (x : out (pad s u True) t) :
    down d v False (0+t) (induced (forward e) t x) =
    induced m t (down s u True t x) := by
  induction x using Quot.ind with
  | _ z =>
    apply congrArg (Quot.mk (same d (0+t)))
    apply Subtype.ext
    change (e.g (z.val.1,z.val.2)).1 = m.f z.val.1
    rw [z.property.2.2 trivial,e.agree]

theorem backwardSquare (y : Space Y) (x : Space X) (n : Arrow d s 1)
    (t : Nat) (z : out (pad d x False) t) :
    down s y True (1+t) (induced (backward y x n) t z) =
    induced n t (down d x False t z) := by
  induction z using Quot.ind with
  | _ w => rfl

/- Old states A = P × Q × X, B = P × Q × Y.
   P,Q are the paired forward/backward coordinates respectively;
   X,Y are the unpaired directions. -/
variable (p : Space P) (q : Space Q) (x : Space X) (y : Space Y)

def piHat (q0 : Space Q) (a : (P × Q × X) × Y) : (P × Q × Y) × X :=
  ((a.1.1,q0.z,a.2),a.1.2.2)

def qHat (p0 : Space P) (x0 : Space X) (y0 : Space Y) (b : (P × Q × Y) × X) :
    (P × Q × X) × Y := ((p0.z,b.1.2.1,x0.z),y0.z)

theorem exactA (z : (P × Q × X) × Y) :
    piHat q z = ((p.z,q.z,y.z),x.z) ↔
    ∃ w, qHat p x y w = z := by
  constructor
  · rcases z with ⟨⟨l,h,k⟩,t⟩
    simp only [piHat,Prod.mk.injEq,true_and]
    rintro ⟨⟨rfl,rfl⟩,rfl⟩
    exact ⟨((p.z,h,y.z),x.z),rfl⟩
  · rintro ⟨w,rfl⟩
    rfl

theorem exactB (w : (P × Q × Y) × X) :
    qHat p x y w = ((p.z,q.z,x.z),y.z) ↔
    ∃ z, piHat q z = w := by
  constructor
  · rcases w with ⟨⟨l,h,k⟩,t⟩
    simp only [qHat,Prod.mk.injEq,true_and,and_true]
    rintro rfl
    exact ⟨((l,q.z,t),k),rfl⟩
  · rintro ⟨z,rfl⟩
    rfl

variable (o : Side (P × Q × X)) (e : Side (P × Q × Y))

def extendPi (ho : o.v = prod p (prod q x)) (he : e.v = prod p (prod q y))
    (a0 : Arrow o e 0) (ha : ∀ a, a0.f a = (a.1,q.z,y.z)) :
    Extension o e y x a0 where
  g := piHat q
  zero := by rw [ho,he]; rfl
  sub := by
    intro a b
    rw [ho,he]
    simp only [prod,piHat,q.self]
  agree a := (ha a).symm

theorem extendQ (b0 : Arrow e o 1) (hb : ∀ b, b0.f b = (p.z,b.2.1,x.z)) (w) :
    (backward y x b0).f w = qHat p x y w :=
  Prod.ext (hb _) rfl

/- Cost identities with r = 3 + t.  The Jordan counts are inputs:
   a length-one block contributes one to i, a length-(r-1) block
   contributes one to j, and each intermediate length 2+d gives
   an entry d in the list. -/
def value (a b i j t : Nat) := a + b - i + t*j

theorem completionCost (i j m n t : Nat) :
    value (i+j+m) (i+j+n) i j t =
    value (i+j+m+n) (i+j+n+m) (i+m+n) j t := by
  unfold value
  omega

theorem blockCost (i j m n t : Nat) :
    value (i+j+m) (i+j+n) i j t = (i+m+n)+(2+t)*j := by
  unfold value
  rw [Nat.add_mul]
  omega

def middle : List Nat → Nat
  | [] => 0
  | d :: ds => (2+d) + middle ds

theorem middleCost (ds : List Nat) : middle ds = 2*ds.length + ds.sum := by
  induction ds with
  | nil => rfl
  | cons d ds ih =>
    rw [middle,List.length_cons,List.sum_cons,ih]
    omega

theorem slack (i j t extra : Nat) (ds : List Nat) :
    extra + i + (2+t)*j + middle ds =
    value (i+j+ds.length) (i+j+ds.length) i j t + extra + ds.sum := by
  rw [middleCost,blockCost]
  omega

theorem rigid (i j t extra : Nat) (ds : List Nat)
    (optimal : extra + i + (2+t)*j + middle ds ≤
      value (i+j+ds.length) (i+j+ds.length) i j t) :
    extra = 0 ∧ ∀ d ∈ ds, d = 0 := by
  rw [slack] at optimal
  have hs : ds.sum = 0 := by omega
  refine ⟨by omega,?_⟩
  clear optimal
  induction ds with
  | nil => simp
  | cons d ds ih =>
    rw [List.sum_cons] at hs
    intro a ha
    rcases List.mem_cons.mp ha with rfl | h
    · omega
    · exact ih (by omega) _ h

theorem bounded (a b i j t c k : Nat) (ha : i ≤ a) (hb : i ≤ b)
    (lower : k ≤ j) (win : value a b i j t ≤ c + t*k) :
    a ≤ c ∧ b ≤ c ∧ a+b-i ≤ c ∧ (c < t → j = k) := by
  unfold value at win
  have h := Nat.mul_le_mul_left t lower
  refine ⟨by omega,by omega,by omega,?_⟩
  intro hct
  by_cases hh : j = k
  · exact hh
  · have hm := Nat.mul_le_mul_left t (show k+1 ≤ j by omega)
    rw [Nat.mul_succ] at hm
    omega

end Compress
#print axioms Compress.prod
#print axioms Compress.stage
#print axioms Compress.head
#print axioms Compress.loss
#print axioms Compress.same
#print axioms Compress.out
#print axioms Compress.shift
#print axioms Compress.pushLoss
#print axioms Compress.send
#print axioms Compress.induced
#print axioms Compress.period
#print axioms Compress.pad
#print axioms Compress.stages
#print axioms Compress.losses
#print axioms Compress.drop
#print axioms Compress.liftHead
#print axioms Compress.sameIff
#print axioms Compress.down
#print axioms Compress.up
#print axioms Compress.downUp
#print axioms Compress.originStage
#print axioms Compress.upDown
#print axioms Compress.periodSquare
#print axioms Compress.forward
#print axioms Compress.backward
#print axioms Compress.forwardSquare
#print axioms Compress.backwardSquare
#print axioms Compress.piHat
#print axioms Compress.qHat
#print axioms Compress.exactA
#print axioms Compress.exactB
#print axioms Compress.extendPi
#print axioms Compress.extendQ
#print axioms Compress.value
#print axioms Compress.completionCost
#print axioms Compress.blockCost
#print axioms Compress.middle
#print axioms Compress.middleCost
#print axioms Compress.slack
#print axioms Compress.rigid
#print axioms Compress.bounded

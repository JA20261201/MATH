import Std

/- thm:model. In the B orientation the first arrow is D, the second
   is G; in the A orientation the two are interchanged.  Stage n below
   tests n+1 steps, so the two sampled indices are 2t and 2t+1.
   The proofs only need the indicated zero and subtraction laws.
   Quot means quotient of starts by differences reaching zero, not a
   formalization of the full vector-space structure of that quotient. -/
namespace Alternating

structure Pole (X : Type) where
  z : X
  sub : X → X → X
  self : ∀ x, sub x x = z

variable {X Y U V : Type}

structure Diagram (X Y : Type) where
  x : Pole X
  y : Pole Y
  D : X → Y → Prop
  G : Y → X → Prop
  d : D x.z y.z
  g : G y.z x.z

def flip (s : Diagram X Y) : Diagram Y X := ⟨s.y,s.x,s.G,s.D,s.g,s.d⟩

def dead : Nat → {X Y : Type} → Diagram X Y → X → Prop
  | 0, _, _, s, a => s.D a s.y.z
  | t+1, _, _, s, a => ∃ b, s.D a b ∧ dead t (flip s) b

theorem deadZero (n : Nat) (s : Diagram X Y) : dead n s s.x.z := by
  induction n generalizing X Y with
  | zero => exact s.d
  | succ n ih => exact ⟨s.y.z, s.d, ih (flip s)⟩

theorem pad (n : Nat) (s : Diagram X Y) (a : X) :
    dead n s a → dead (n+1) s a := by
  induction n generalizing X Y with
  | zero => exact fun h => ⟨s.y.z,h,s.g⟩
  | succ n ih =>
    rintro ⟨b,h,k⟩
    exact ⟨b,h,ih (flip s) b k⟩

def Head (s : Diagram X Y) := {a : X // s.G s.y.z a ∧ ∃ b, s.D a b}
def same (s : Diagram X Y) (n : Nat) (a b : Head s) :=
  dead n s (s.x.sub a.val b.val)
def Output (s : Diagram X Y) (n : Nat) := Quot (same s n)

structure MapD (s : Diagram X Y) (t : Diagram U V) where
  l : X → U
  r : Y → V
  lz : l s.x.z = t.x.z
  rz : r s.y.z = t.y.z
  ls : ∀ a b, l (s.x.sub a b) = t.x.sub (l a) (l b)
  rs : ∀ a b, r (s.y.sub a b) = t.y.sub (r a) (r b)
  d : ∀ a b, s.D a b → t.D (l a) (r b)
  g : ∀ a b, s.G a b → t.G (r a) (l b)

variable {s : Diagram X Y} {t : Diagram U V}

def swap (m : MapD s t) : MapD (flip s) (flip t) :=
  ⟨m.r,m.l,m.rz,m.lz,m.rs,m.ls,m.g,m.d⟩

theorem project (n : Nat) (m : MapD s t) (a : X) :
    dead n s a → dead n t (m.l a) := by
  induction n generalizing X Y U V with
  | zero =>
    intro h
    change t.D _ _
    rw [← m.rz]
    exact m.d _ _ h
  | succ n ih =>
    rintro ⟨b,h,k⟩
    exact ⟨m.r b,m.d _ _ h,ih (swap m) b k⟩

def push (m : MapD s t) (a : Head s) : Head t :=
  ⟨m.l a.val,by
    obtain ⟨h,b,k⟩ := a.property
    refine ⟨?_,m.r b,m.d _ _ k⟩
    rw [← m.rz]
    exact m.g _ _ h⟩

theorem projectSame (n : Nat) (m : MapD s t) (a b : Head s) :
    same s n a b → same t n (push m a) (push m b) := by
  change _ → dead n t (t.x.sub (m.l a.val) (m.l b.val))
  rw [← m.ls]
  exact project n m _

def induced (m : MapD s t) (n : Nat) : Output s n → Output t n :=
  Quot.lift (fun a => Quot.mk (same t n) (push m a))
    (fun a b h => Quot.sound (projectSame n m a b h))

def step (s : Diagram X Y) (n : Nat) : Output s n → Output s (n+1) :=
  Quot.lift (fun a => Quot.mk (same s (n+1)) a)
    (fun _ _ h => Quot.sound (pad n s _ h))

def period (s : Diagram X Y) (n : Nat) (a : Output s n) : Output s (n+2) :=
  step s (n+1) (step s n a)

def cup (m : MapD s (flip s)) (n : Nat) (a : Output s n) : Output (flip s) (n+1) :=
  step (flip s) n (induced m n a)

theorem cupPeriod (m : MapD s (flip s)) (n : Nat) (a : Output s n) :
    cup m (n+2) (period s n a) = period (flip s) (n+1) (cup m n a) := by
  induction a using Quot.ind with
  | _ a => rfl

def zeroClass (s : Diagram X Y) (n : Nat) : Output s n :=
  Quot.mk (same s n) ⟨s.x.z,s.g,s.y.z,s.d⟩

theorem cupTwice (m : MapD s (flip s)) (nil : ∀ a, m.r (m.l a) = s.x.z)
    (n : Nat) (a : Output s n) :
    cup (swap m) (n+1) (cup m n a) = zeroClass s (n+2) := by
  induction a using Quot.ind with
  | _ a =>
    exact congrArg (Quot.mk (same s (n+2))) (Subtype.ext (nil a.val))

theorem periodSquare (m : MapD s t) (n : Nat) (a : Output s n) :
    induced m (n+2) (period s n a) = period t n (induced m n a) := by
  induction a using Quot.ind with
  | _ a => rfl

theorem cupSquare (m : MapD s t) (a : MapD s (flip s)) (b : MapD t (flip t))
    (comm : ∀ x : Head s, m.r (a.l x.val) = b.l (m.l x.val))
    (n : Nat) (u : Output s n) :
    induced (swap m) (n+1) (cup a n u) = cup b n (induced m n u) := by
  induction u using Quot.ind with
  | _ x => exact congrArg (Quot.mk (same (flip t) (n+1))) (Subtype.ext (comm x))

/- A cover allows isolated extra vertices. For the saturation projection
   all vertices are allowed. For completion the new A-coordinate must
   be zero on incident vertices, the new B-coordinate is unrestricted. -/
structure Cover (s : Diagram X Y) (t : Diagram U V) extends MapD s t where
  vx : X → Prop
  vy : Y → Prop
  zx : vx s.x.z
  zy : vy s.y.z
  sx : ∀ a b, vx a → vx b → vx (s.x.sub a b)
  sy : ∀ a b, vy a → vy b → vy (s.y.sub a b)
  liftX : U → X
  liftY : V → Y
  rightX : ∀ x, l (liftX x) = x
  rightY : ∀ y, r (liftY y) = y
  okX : ∀ x, vx (liftX x)
  okY : ∀ y, vy (liftY y)
  inD : ∀ a b, s.D a b → vx a ∧ vy b
  inG : ∀ b a, s.G b a → vy b ∧ vx a
  outD : ∀ a b, vx a → vy b → t.D (l a) (r b) → s.D a b
  outG : ∀ b a, vy b → vx a → t.G (r b) (l a) → s.G b a

def reverseCover (p : Cover s t) : Cover (flip s) (flip t) :=
  ⟨swap p.toMapD, p.vy,p.vx,p.zy,p.zx,p.sy,p.sx,p.liftY,p.liftX,
    p.rightY,p.rightX,p.okY,p.okX,p.inG,p.inD,p.outG,p.outD⟩

theorem reflect (n : Nat) (p : Cover s t) (a : X) (ha : p.vx a) :
    dead n t (p.l a) → dead n s a := by
  induction n generalizing X Y U V with
  | zero =>
    intro h
    apply p.outD _ _ ha p.zy
    rw [p.rz]
    exact h
  | succ n ih =>
    rintro ⟨b,h,k⟩
    refine ⟨p.liftY b,p.outD _ _ ha (p.okY _) ?_,ih (reverseCover p) _ (p.okY _) ?_⟩
    · rw [p.rightY]; exact h
    · change dead n (flip t) (p.r (p.liftY b))
      rw [p.rightY]
      exact k

def liftStart (p : Cover s t) (a : Head t) : Head s :=
  ⟨p.liftX a.val, by
    obtain ⟨h,b,k⟩ := a.property
    refine ⟨p.outG _ _ p.zy (p.okX _) ?_,p.liftY b,p.outD _ _ (p.okX _) (p.okY _) ?_⟩
    · rw [p.rz,p.rightX]; exact h
    · rw [p.rightY,p.rightX]; exact k⟩

theorem reflectSame (n : Nat) (p : Cover s t) (a b : Head s) :
    same t n (push p.toMapD a) (push p.toMapD b) → same s n a b := by
  change dead n t (t.x.sub (p.l a.val) (p.l b.val)) → _
  rw [← p.ls]
  exact reflect n p _ (p.sx _ _ (p.inG _ _ a.property.1).2 (p.inG _ _ b.property.1).2)

theorem pushLift (p : Cover s t) (a : Head t) :
    push p.toMapD (liftStart p a) = a := Subtype.ext (p.rightX _)

def liftClass (p : Cover s t) (n : Nat) : Output t n → Output s n :=
  Quot.lift (fun a => Quot.mk (same s n) (liftStart p a)) (by
    intro a b h
    apply Quot.sound
    apply reflectSame n p
    rw [pushLift,pushLift]
    exact h)

theorem downUp (p : Cover s t) (n : Nat) (a : Output t n) :
    induced p.toMapD n (liftClass p n a) = a := by
  induction a using Quot.ind with
  | _ a => exact congrArg (Quot.mk (same t n)) (pushLift p a)

theorem upDown (p : Cover s t) (n : Nat) (a : Output s n) :
    liftClass p n (induced p.toMapD n a) = a := by
  induction a using Quot.ind with
  | _ a =>
    apply Quot.sound
    apply reflectSame n p
    change same t n (push p.toMapD (liftStart p (push p.toMapD a))) (push p.toMapD a)
    rw [pushLift]
    unfold same
    rw [t.x.self]
    exact deadZero _ _

/- Quotient by kernels. A section need only be a right inverse.
   The edge test below turns inclusion of both kernel axes into
   reflection of edges, using two subtractions. -/
structure Reduction (a : Pole X) (b : Pole U) where
  f : X → U
  lift : U → X
  right : ∀ x, f (lift x) = x
  zero : f a.z = b.z
  sub : ∀ x y, f (a.sub x y) = b.sub (f x) (f y)
  undo : ∀ x y, a.sub x (a.sub x y) = y

structure Saturated {a : Pole X} {b : Pole Y} {c : Pole U} {d : Pole V}
    (l : Reduction a c) (r : Reduction b d) (e : X → Y → Prop) : Prop where
  sub : ∀ x y u v, e x y → e u v → e (a.sub x u) (b.sub y v)
  ker : ∀ x y, l.f x = c.z → r.f y = d.z → e x y

variable {c : Pole U} {d : Pole V}

def image {a : Pole X} {b : Pole Y} {c : Pole U} {d : Pole V}
    (l : Reduction a c) (r : Reduction b d) (e : X → Y → Prop) (u : U) (v : V) :=
  ∃ x y, e x y ∧ l.f x = u ∧ r.f y = v

theorem full {a : Pole X} {b : Pole Y} {l : Reduction a c} {r : Reduction b d}
    {e : X → Y → Prop} (h : Saturated l r e) (x : X) (y : Y) :
    image l r e (l.f x) (r.f y) → e x y := by
  rintro ⟨u,v,he,hu,hv⟩
  have hk := h.ker (a.sub u x) (b.sub v y)
    (by rw [l.sub,hu,c.self]) (by rw [r.sub,hv,d.self])
  have h' := h.sub _ _ _ _ he hk
  rw [l.undo,r.undo] at h'
  exact h'

def reduced (s : Diagram X Y) (l : Reduction s.x c) (r : Reduction s.y d) :
    Diagram U V where
  x := c
  y := d
  D := image l r s.D
  G := image r l s.G
  d := ⟨_,_,s.d,l.zero,r.zero⟩
  g := ⟨_,_,s.g,r.zero,l.zero⟩

def compression (s : Diagram X Y) (l : Reduction s.x c) (r : Reduction s.y d)
    (hd : Saturated l r s.D) (hg : Saturated r l s.G) :
    Cover s (reduced s l r) where
  l := l.f
  r := r.f
  lz := l.zero
  rz := r.zero
  ls := l.sub
  rs := r.sub
  d a b h := ⟨a,b,h,rfl,rfl⟩
  g a b h := ⟨a,b,h,rfl,rfl⟩
  vx _ := True
  vy _ := True
  zx := trivial
  zy := trivial
  sx _ _ _ _ := trivial
  sy _ _ _ _ := trivial
  liftX := l.lift
  liftY := r.lift
  rightX := l.right
  rightY := r.right
  okX _ := trivial
  okY _ := trivial
  inD _ _ _ := ⟨trivial,trivial⟩
  inG _ _ _ := ⟨trivial,trivial⟩
  outD a b _ _ := full hd a b
  outG a b _ _ := full hg a b

/- Witness for both kernel axes in one step. For D use P=N, R=X;
   for G use P=X, R=N. The input edge is restricted to its two
   coordinate spaces in the diagram; here we supply its witness. -/
theorem axes {M : Type} [Add M] [Zero M] (P R T : M → M)
    (pa : ∀ x y, P (x+y) = P x + P y)
    (ta : ∀ x y, T (x+y) = T x + T y)
    (pr : ∀ x, P (R x) = 0) (tr : ∀ x, T (R x) = R (T x))
    (tt : ∀ x, T (T x) = 0)
    (az : ∀ x : M, x+0 = x) (za : ∀ x : M, 0+x = x) (x y : M) :
    ∃ v, P v = P (T x) ∧ T v = R (T y) := by
  refine ⟨T x + R y,?_,?_⟩
  · rw [pa,pr,az]
  · rw [ta,tt,za,tr]

/- Completion. With X=B, Y=A, the padded D has arbitrary
   B' input and zero A' output. The padded G has zero A' input
   and arbitrary B' output. -/
def pair (a : Pole X) (u : Pole U) : Pole (X × U) :=
  ⟨(a.z,u.z),fun x y => (a.sub x.1 y.1,u.sub x.2 y.2),
   fun x => Prod.ext (a.self x.1) (u.self x.2)⟩

def wide (s : Diagram X Y) (u : Pole U) (v : Pole V) : Diagram (X × U) (Y × V) where
  x := pair s.x u
  y := pair s.y v
  D a b := s.D a.1 b.1 ∧ b.2 = v.z
  G b a := s.G b.1 a.1 ∧ b.2 = v.z
  d := ⟨s.d,rfl⟩
  g := ⟨s.g,rfl⟩

def completion (s : Diagram X Y) (u : Pole U) (v : Pole V) :
    Cover (wide s u v) s where
  l := Prod.fst
  r := Prod.fst
  lz := rfl
  rz := rfl
  ls _ _ := rfl
  rs _ _ := rfl
  d _ _ h := h.1
  g _ _ h := h.1
  vx _ := True
  vy b := b.2 = v.z
  zx := trivial
  zy := rfl
  sx _ _ _ _ := trivial
  sy a b h k := by
    change v.sub a.2 b.2 = v.z
    rw [h,k,v.self]
  liftX x := (x,u.z)
  liftY y := (y,v.z)
  rightX _ := rfl
  rightY _ := rfl
  okX _ := trivial
  okY _ := rfl
  inD _ _ h := ⟨trivial,h.2⟩
  inG _ _ h := ⟨h.2,trivial⟩
  outD _ _ _ h k := ⟨k,h⟩
  outG _ _ h _ k := ⟨k,h⟩

/- The completed pi need only agree after projection on old A;
   its action on the new A' summand is not assumed to vanish. -/
structure Extension (m : MapD s (flip s)) (u : Pole U) (v : Pole V) where
  f : Y × V → X × U
  zero : f (s.y.z,v.z) = (s.x.z,u.z)
  sub : ∀ a b, f ((pair s.y v).sub a b) = (pair s.x u).sub (f a) (f b)
  old : ∀ b, b.2 = v.z → (f b).1 = m.r b.1

variable {m : MapD s (flip s)} {u : Pole U} {v : Pole V}

def extend (e : Extension m u v) : MapD (wide s u v) (flip (wide s u v)) where
  l a := (m.l a.1,v.z)
  r := e.f
  lz := Prod.ext m.lz rfl
  rz := e.zero
  ls a b := Prod.ext (m.ls a.1 b.1) (v.self _).symm
  rs := e.sub
  d a b h := by
    change s.G (m.l a.1) (e.f b).1 ∧ v.z = v.z
    rw [e.old _ h.2]
    exact ⟨m.d _ _ h.1,rfl⟩
  g b a h := by
    change s.D (e.f b).1 (m.l a.1) ∧ v.z = v.z
    rw [e.old _ h.2]
    exact ⟨m.g _ _ h.1,rfl⟩

theorem oddSquare (e : Extension m u v) (n : Nat) (a : Output (wide s u v) n) :
    induced (swap (completion s u v).toMapD) (n+1) (cup (extend e) n a) =
    cup m n (induced (completion s u v).toMapD n a) :=
  cupSquare _ _ _ (fun _ => rfl) _ _

theorem evenSquare (e : Extension m u v) (n : Nat) (a : Output (flip (wide s u v)) n) :
    induced (completion s u v).toMapD (n+1) (cup (swap (extend e)) n a) =
    cup (swap m) n (induced (swap (completion s u v).toMapD) n a) :=
  cupSquare (swap (completion s u v).toMapD) (swap (extend e)) (swap m)
    (fun x => e.old x.val x.property.1.2) n a

/- The actions upstairs need not be a complex before quotienting.
   Given their coordinate factorizations we derive transport and
   the cup comparison downstairs. Nilpotence here only needs the
   upstairs composite to land in the quotient kernel. -/
structure Descent (m : MapD s (flip s)) (l : Reduction s.x c) (r : Reduction s.y d) where
  q : U → V
  pi : V → U
  qSquare : ∀ a, r.f (m.l a) = q (l.f a)
  piSquare : ∀ b, l.f (m.r b) = pi (r.f b)

variable {l : Reduction s.x c} {r : Reduction s.y d}
variable (f : Descent m l r)

def descend : MapD (reduced s l r) (flip (reduced s l r)) where
  l := f.q
  r := f.pi
  lz := by
    change f.q c.z = d.z
    rw [← l.zero, ← f.qSquare, m.lz]
    exact r.zero
  rz := by
    change f.pi d.z = c.z
    rw [← r.zero, ← f.piSquare, m.rz]
    exact l.zero
  ls a b := by
    change f.q (c.sub a b) = d.sub (f.q a) (f.q b)
    have h := congrArg r.f (m.ls (l.lift a) (l.lift b))
    change r.f (m.l _) = r.f (s.y.sub _ _) at h
    rw [r.sub, f.qSquare, f.qSquare, f.qSquare, l.sub, l.right, l.right] at h
    exact h
  rs a b := by
    change f.pi (d.sub a b) = c.sub (f.pi a) (f.pi b)
    have h := congrArg l.f (m.rs (r.lift a) (r.lift b))
    change l.f (m.r _) = l.f (s.x.sub _ _) at h
    rw [l.sub, f.piSquare, f.piSquare, f.piSquare, r.sub, r.right, r.right] at h
    exact h
  d a b := by
    rintro ⟨x,y,h,rfl,rfl⟩
    exact ⟨_,_,m.d _ _ h,f.qSquare _,f.piSquare _⟩
  g b a := by
    rintro ⟨y,x,h,rfl,rfl⟩
    exact ⟨_,_,m.g _ _ h,f.piSquare _,f.qSquare _⟩

theorem reducedNil (h : ∀ a, l.f (m.r (m.l a)) = c.z) (a : U) :
    f.pi (f.q a) = c.z := by
  have k := h (l.lift a)
  rw [f.piSquare,f.qSquare,l.right] at k
  exact k

theorem reducedNilOther (h : ∀ b, r.f (m.l (m.r b)) = d.z) (b : V) :
    f.q (f.pi b) = d.z := by
  have k := h (r.lift b)
  rw [f.qSquare,f.piSquare,r.right] at k
  exact k

variable (hd : Saturated l r s.D) (hg : Saturated r l s.G)

theorem oddReduction (n : Nat) (a : Output s n) :
    induced (swap (compression s l r hd hg).toMapD) (n+1) (cup m n a) =
    cup (descend f) n (induced (compression s l r hd hg).toMapD n a) :=
  cupSquare _ _ _ (fun x => f.qSquare x.val) n a

theorem evenReduction (n : Nat) (a : Output (flip s) n) :
    induced (compression s l r hd hg).toMapD (n+1) (cup (swap m) n a) =
    cup (swap (descend f)) n (induced (swap (compression s l r hd hg).toMapD) n a) :=
  cupSquare (swap (compression s l r hd hg).toMapD) (swap m) (swap (descend f))
    (fun x => f.piSquare x.val) n a

end Alternating
#print axioms Alternating.flip
#print axioms Alternating.dead
#print axioms Alternating.deadZero
#print axioms Alternating.pad
#print axioms Alternating.Head
#print axioms Alternating.same
#print axioms Alternating.Output
#print axioms Alternating.swap
#print axioms Alternating.project
#print axioms Alternating.push
#print axioms Alternating.projectSame
#print axioms Alternating.induced
#print axioms Alternating.step
#print axioms Alternating.period
#print axioms Alternating.cup
#print axioms Alternating.cupPeriod
#print axioms Alternating.zeroClass
#print axioms Alternating.cupTwice
#print axioms Alternating.periodSquare
#print axioms Alternating.cupSquare
#print axioms Alternating.reverseCover
#print axioms Alternating.reflect
#print axioms Alternating.liftStart
#print axioms Alternating.reflectSame
#print axioms Alternating.pushLift
#print axioms Alternating.liftClass
#print axioms Alternating.downUp
#print axioms Alternating.upDown
#print axioms Alternating.image
#print axioms Alternating.full
#print axioms Alternating.reduced
#print axioms Alternating.compression
#print axioms Alternating.axes
#print axioms Alternating.pair
#print axioms Alternating.wide
#print axioms Alternating.completion
#print axioms Alternating.extend
#print axioms Alternating.oddSquare
#print axioms Alternating.evenSquare
#print axioms Alternating.descend
#print axioms Alternating.reducedNil
#print axioms Alternating.reducedNilOther
#print axioms Alternating.oddReduction
#print axioms Alternating.evenReduction

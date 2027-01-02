import Std

/- Short T-block obstruction: abstract additive relation presentation.
   Operations X=N^(r-1), Y=T^(s-1) are modeled by needed identities.
   No finite dimension, Jordan decomposition or quotient type is imported. -/
namespace ShortBlocks

structure Op (K M : Type) [Zero M] [Sub M] (scale : K → M → M) where
  app : M → M
  zero : app 0 = 0
  sub : ∀ x y, app (x-y) = app x - app y
  smul : ∀ c x, app (scale c x) = scale c (app x)

structure Model (K M : Type) [Zero M] [Sub M] where
  self : ∀ x : M, x-x = 0
  right : ∀ x : M, x-0 = x
  scale : K → M → M
  scale0 : ∀ c, scale c 0 = 0
  N : Op K M scale
  T : Op K M scale
  X : Op K M scale
  Y : Op K M scale
  XN : ∀ x, X.app (N.app x) = 0
  NX : ∀ x, N.app (X.app x) = 0
  NT : ∀ x, N.app (T.app x) = T.app (N.app x)
  XY : ∀ x, X.app (Y.app x) = Y.app (X.app x)

variable {K M : Type} [Zero M] [Sub M] (d : Model K M)

def image (f : M → M) (x : M) : Prop := ∃ z, f z = x

def V (a : M) : Prop := image d.Y.app a ∧ d.N.app a = 0

def R (a b : M) : Prop :=
  V d a ∧ ∃ u v, d.X.app u = a ∧ d.T.app u = d.N.app v ∧ d.Y.app v = b

def W (a : M) : Prop := ∃ w, d.N.app w = 0 ∧ d.Y.app w = a

def reach : Nat → M → Prop
  | 0, a => a = 0
  | n+1, a => ∃ b, R d a b ∧ reach n b

def Term (u v : M) : Prop :=
  V d (d.X.app u) ∧ d.T.app u = d.N.app v ∧ d.Y.app v = 0

theorem zeroV : V d 0 := ⟨⟨0,d.Y.zero⟩,d.N.zero⟩

theorem zeroW : W d 0 := ⟨0,d.N.zero,d.Y.zero⟩

theorem subImage (f : Op K M d.scale) {x y : M}
    (a : image f.app x) (b : image f.app y) : image f.app (x-y) := by
  obtain ⟨z,rfl⟩ := a
  obtain ⟨w,rfl⟩ := b
  exact ⟨z-w,f.sub _ _⟩

theorem subV {a b : M} (ha : V d a) (hb : V d b) : V d (a-b) := by
  refine ⟨subImage d d.Y ha.1 hb.1,?_⟩
  rw [d.N.sub,ha.2,hb.2,d.self]

theorem subR {a b c e : M} (h1 : R d a b) (h2 : R d c e) :
    R d (a-c) (b-e) := by
  obtain ⟨v1,u,v,ha,hb,hc⟩ := h1
  obtain ⟨v2,w,z,he,hf,hg⟩ := h2
  refine ⟨subV d v1 v2,u-w,v-z,?_,?_,?_⟩
  · rw [d.X.sub,ha,he]
  · rw [d.T.sub,d.N.sub,hb,hf]
  · rw [d.Y.sub,hc,hg]

theorem wStart {b : M} (h : W d b) : R d 0 b := by
  obtain ⟨w,hn,hy⟩ := h
  exact ⟨zeroV d,0,w,d.X.zero,d.T.zero.trans hn.symm,hy⟩

theorem terminal {a : M} :
    R d a 0 ↔ ∃ u v, Term d u v ∧ d.X.app u = a := by
  constructor
  · rintro ⟨hv,u,v,hx,ht,hy⟩
    exact ⟨u,v,⟨hx.symm ▸ hv,ht,hy⟩,hx⟩
  · rintro ⟨u,v,⟨hv,ht,hy⟩,rfl⟩
    exact ⟨hv,u,v,rfl,ht,hy⟩

theorem termSub {u v u' v' : M} (a : Term d u v) (b : Term d u' v') :
    Term d (u-u') (v-v') := by
  obtain ⟨ha,hb,hc⟩ := a
  obtain ⟨he,hf,hg⟩ := b
  refine ⟨?_,?_,?_⟩
  · rw [d.X.sub]
    exact subV d ha he
  · rw [d.T.sub,d.N.sub,hb,hf]
  · rw [d.Y.sub,hc,hg,d.self]

theorem termScale (c : K) {u v : M} (a : Term d u v) :
    Term d (d.scale c u) (d.scale c v) := by
  obtain ⟨⟨⟨z,hz⟩,hn⟩,ht,hy⟩ := a
  refine ⟨⟨⟨d.scale c z,?_⟩,?_⟩,?_,?_⟩
  · rw [d.Y.smul,d.X.smul,hz]
  · rw [d.X.smul,d.N.smul,hn,d.scale0]
  · rw [d.T.smul,d.N.smul,ht]
  · rw [d.Y.smul,hy,d.scale0]

/-- Exact correction: on the kernel of the map (u,v) ↦ v mod TM,
    the image Xu is already X of a ker T vector. -/
theorem correct {u v z : M} (h : d.T.app u = d.N.app v) (hz : d.T.app z = v) :
    d.T.app (u-d.N.app z) = 0 ∧ d.X.app (u-d.N.app z) = d.X.app u := by
  constructor
  · rw [d.T.sub,h,← d.NT,hz,d.self]
  · rw [d.X.sub,d.XN,d.right]

/-- Passing to ker T / YM loses only W in the X image. -/
theorem xyW (x : M) : W d (d.X.app (d.Y.app x)) := by
  rw [d.XY]
  exact ⟨d.X.app x,d.NX x,rfl⟩

theorem quotientLoss {x y : M} (h : image d.Y.app (x-y)) :
    W d (d.X.app x - d.X.app y) := by
  obtain ⟨w,hw⟩ := h
  rw [← d.X.sub,← hw]
  exact xyW d w

/-- Two terminal pairs in the same v mod TM fiber differ in their
    X images by X of a ker T element. This is the kernel presentation
    for the dimension estimate; no claim of a unique correction. -/
theorem fiber {u v u' v' : M} (a : Term d u v) (b : Term d u' v')
    (hv : image d.T.app (v-v')) :
    ∃ x, d.T.app x = 0 ∧ d.X.app x = d.X.app u - d.X.app u' := by
  obtain ⟨z,hz⟩ := hv
  have p := correct d (termSub d a b).2.1 hz
  refine ⟨_,p.1,?_⟩
  rw [p.2,d.X.sub]

/-- Full-size T-block case: ker Y ⊂ TM, ker T ⊂ YM. -/
theorem fullTerminal
    (hY : ∀ v, d.Y.app v = 0 → image d.T.app v)
    (hT : ∀ u, d.T.app u = 0 → image d.Y.app u)
    {a : M} (h : R d a 0) : W d a := by
  obtain ⟨u,v,⟨_,ht,hy⟩,hx⟩ := (terminal d).mp h
  obtain ⟨z,hz⟩ := hY v hy
  have p := correct d ht hz
  obtain ⟨w,hw⟩ := hT _ p.1
  rw [← hx, ← p.2, ← hw]
  exact xyW d w

/-- Terminal containment forces containment at every stage. -/
theorem stageW (h1 : ∀ a, R d a 0 → W d a) (n : Nat) {a : M}
    (h : reach d n a) : W d a := by
  induction n generalizing a with
  | zero =>
    change a = 0 at h
    subst a
    exact zeroW d
  | succ n ih =>
    obtain ⟨b,r,hb⟩ := h
    have q := subR d r (wStart d (ih hb))
    rw [d.right,d.self] at q
    exact h1 a q

theorem allFullConstant
    (hY : ∀ v, d.Y.app v = 0 → image d.T.app v)
    (hT : ∀ u, d.T.app u = 0 → image d.Y.app u)
    (n : Nat) {a : M} (h : reach d n a) : W d a :=
  stageW d (fun _ h => fullTerminal d hY hT h) n h

end ShortBlocks
#print axioms ShortBlocks.image
#print axioms ShortBlocks.V
#print axioms ShortBlocks.R
#print axioms ShortBlocks.W
#print axioms ShortBlocks.reach
#print axioms ShortBlocks.Term
#print axioms ShortBlocks.zeroV
#print axioms ShortBlocks.zeroW
#print axioms ShortBlocks.subImage
#print axioms ShortBlocks.subV
#print axioms ShortBlocks.subR
#print axioms ShortBlocks.wStart
#print axioms ShortBlocks.terminal
#print axioms ShortBlocks.termSub
#print axioms ShortBlocks.termScale
#print axioms ShortBlocks.correct
#print axioms ShortBlocks.xyW
#print axioms ShortBlocks.quotientLoss
#print axioms ShortBlocks.fiber
#print axioms ShortBlocks.fullTerminal
#print axioms ShortBlocks.stageW
#print axioms ShortBlocks.allFullConstant

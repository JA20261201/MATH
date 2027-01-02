import Std

/- lem:profiles. Joint restriction in the alternating equations model. We take the
   resolution-to-equations identification as input, not as a theorem here.
   Only elementary identities of additive groups are needed for the quotient.
   The scalar parameter records stability under each scalar operator. -/
namespace Parity

structure LinearOp (K M : Type) [Zero M] [Sub M] (scale : K -> M -> M) where
  app : M -> M
  zero : app 0 = 0
  sub : forall x y, app (x - y) = app x - app y
  smul : forall c x, app (scale c x) = scale c (app x)

structure Base (K M : Type) [Zero M] [Sub M] where
  self : forall x : M, x - x = 0
  right : forall x : M, x - 0 = x
  rev : forall x y : M, 0 - (x - y) = y - x
  chain : forall x y z : M, (x - y) - (z - y) = x - z
  swap : forall x y z w : M, (x - y) - (z - w) = (x - z) - (y - w)
  undo : forall x y : M, x - (x - y) = y
  scale : K -> M -> M
  scale0 : forall c, scale c 0 = 0
  scaleSub : forall c x y, scale c (x - y) = scale c x - scale c y
  N : LinearOp K M scale
  T : LinearOp K M scale
  X : LinearOp K M scale
  Y : LinearOp K M scale
  XN : forall x, X.app (N.app x) = 0
  YT : forall x, Y.app (T.app x) = 0
  NT : forall x, N.app (T.app x) = T.app (N.app x)
  NY : forall x, N.app (Y.app x) = Y.app (N.app x)

/- In the generic equation model, N denotes the boundary operator and X
   the start operator. They exchange roles in even degrees. -/
structure Model (K M : Type) [Zero M] [Sub M] extends Base K M where
  finish : M -> Prop
  fzero : finish 0
  fsub : forall {x y}, finish x -> finish y -> finish (x-y)
  fscale : forall c {x}, finish x -> finish (scale c x)
  fV : forall {x}, finish x -> (exists v, Y.app v = x) ∧ N.app x = 0
  fker : forall {x}, finish x -> exists u, X.app u = x ∧ T.app u = 0

variable {K M : Type} [Zero M] [Sub M] (d : Model K M)

def V (a : M) : Prop := (exists v, d.Y.app v = a) /\ d.N.app a = 0

def R (a b : M) : Prop :=
  V d a /\ exists u v, d.X.app u = a /\ d.T.app u = d.N.app v /\ d.Y.app v = b

def B (b : M) : Prop := R d 0 b

def W (b : M) : Prop := exists k, d.N.app k = 0 /\ d.Y.app k = b

def stage : Nat -> M -> Prop
  | 0, a => d.finish a
  | i+1, a => exists b, R d a b /\ stage i b

def localRep (u : M) : Prop :=
  d.X.app u = 0 /\ exists v, d.T.app u = d.N.app v

def zig : Nat -> M -> Prop
  | 0, v => d.finish (d.Y.app v)
  | i+1, v => exists u w, d.X.app u = d.Y.app v /\
                d.T.app u = d.N.app w /\ zig i w

def lifts (t : Nat) (u : M) : Prop :=
  d.X.app u = 0 /\ exists v, d.T.app u = d.N.app v /\ zig d t v

theorem zeroV : V d 0 := ⟨⟨0, d.Y.zero⟩, d.N.zero⟩

theorem inV {u v : M} (h : d.T.app u = d.N.app v) : V d (d.Y.app v) := by
  refine ⟨⟨v, rfl⟩, ?_⟩
  rw [d.NY, ← h, d.YT]

theorem endpoints {a b : M} (h : R d a b) : V d a ∧ V d b := by
  obtain ⟨ha, u, v, _, ht, rfl⟩ := h
  exact ⟨ha, inV d ht⟩

theorem inB {u v : M} (hx : d.X.app u = 0) (ht : d.T.app u = d.N.app v) :
    B d (d.Y.app v) := ⟨zeroV d, u, v, hx, ht, rfl⟩

theorem W_in_B {b : M} (h : W d b) : B d b := by
  obtain ⟨k, hk, rfl⟩ := h
  exact inB d d.X.zero (d.T.zero.trans hk.symm)

theorem zeroB : B d 0 := W_in_B d ⟨0, d.N.zero, d.Y.zero⟩

theorem stage_in_V (i : Nat) {a : M} (h : stage d i a) : V d a := by
  cases i with
  | zero => exact d.fV h
  | succ i => obtain ⟨_, hab, _⟩ := h; exact hab.1

theorem zero_stage (i : Nat) : stage d i 0 := by
  induction i with
  | zero => exact d.fzero
  | succ i ih => exact ⟨0, zeroB d, ih⟩

theorem ascending (i : Nat) {a : M} (h : stage d i a) : stage d (i+1) a := by
  induction i generalizing a with
  | zero =>
    obtain ⟨u, hu, ht⟩ := d.fker h
    exact ⟨0, ⟨d.fV h, u, 0, hu, ht.trans d.N.zero.symm, d.Y.zero⟩, d.fzero⟩
  | succ i ih => obtain ⟨b, hab, hb⟩ := h; exact ⟨b, hab, ih hb⟩

theorem recurrence (t : Nat) {u v : M} (h : d.T.app u = d.N.app v) :
    zig d t v ↔ stage d t (d.Y.app v) := by
  induction t generalizing u v with
  | zero => exact Iff.rfl
  | succ i ih =>
    constructor
    · rintro ⟨a, b, hx, ht, hz⟩
      exact ⟨d.Y.app b, ⟨inV d h, a, b, hx, ht, rfl⟩, (ih ht).mp hz⟩
    · rintro ⟨_, ⟨_, a, b, hx, ht, rfl⟩, hb⟩
      exact ⟨a, b, hx, ht, (ih ht).mpr hb⟩

/- W + (B intersect stage t), represented as Yk + c = b by c = b - Yk. -/
def loss (t : Nat) (b : M) : Prop :=
  exists w, W d w ∧ B d (b - w) ∧ stage d t (b - w)

theorem criterion (t : Nat) {u v : M} (hx : d.X.app u = 0)
    (ht : d.T.app u = d.N.app v) :
    lifts d t u ↔ loss d t (d.Y.app v) := by
  constructor
  · rintro ⟨_, w, hw, hz⟩
    refine ⟨d.Y.app (v-w), ⟨v-w, ?_, rfl⟩, ?_⟩
    · rw [d.N.sub, ← ht, ← hw, d.self]
    · rw [d.Y.sub, d.undo]
      exact ⟨inB d hx hw, (recurrence d t hw).mp hz⟩
  · rintro ⟨_, ⟨k, hk, rfl⟩, _, hs⟩
    have hp : d.T.app u = d.N.app (v-k) := by rw [d.N.sub, hk, d.right, ht]
    refine ⟨hx, v-k, hp, (recurrence d t hp).mpr ?_⟩
    rw [d.Y.sub]
    exact hs

theorem subR {a b c e : M} (h : R d a b) (g : R d c e) : R d (a-c) (b-e) := by
  obtain ⟨⟨⟨p, rfl⟩, hp⟩, u, v, hx, ht, rfl⟩ := h
  obtain ⟨⟨⟨q, rfl⟩, hq⟩, z, w, hz, hw, rfl⟩ := g
  refine ⟨⟨⟨p-q, d.Y.sub p q⟩, ?_⟩, u-z, v-w, ?_, ?_, d.Y.sub v w⟩
  · rw [d.N.sub, hp, hq, d.self]
  · rw [d.X.sub, hx, hz]
  · rw [d.T.sub, d.N.sub, ht, hw]

theorem subB {a b : M} (h : B d a) (g : B d b) : B d (a-b) := by
  have e := subR d h g
  rw [d.self] at e
  exact e

theorem subStage (t : Nat) {a b : M} (h : stage d t a) (g : stage d t b) :
    stage d t (a-b) := by
  induction t generalizing a b with
  | zero => exact d.fsub h g
  | succ i ih =>
    obtain ⟨u, h1, h2⟩ := h
    obtain ⟨v, g1, g2⟩ := g
    exact ⟨u-v, subR d h1 g1, ih h2 g2⟩

theorem subLoss (t : Nat) {a b : M} (h : loss d t a) (g : loss d t b) :
    loss d t (a-b) := by
  obtain ⟨_, ⟨p, hp, rfl⟩, ha, hs⟩ := h
  obtain ⟨_, ⟨q, hq, rfl⟩, hb, ht⟩ := g
  refine ⟨d.Y.app p - d.Y.app q, ⟨p-q, ?_, d.Y.sub p q⟩, ?_⟩
  · rw [d.N.sub, hp, hq, d.self]
  · rw [d.swap]
    exact ⟨subB d ha hb, subStage d t hs ht⟩

theorem zeroLoss (t : Nat) : loss d t 0 := by
  refine ⟨0, ⟨0, d.N.zero, d.Y.zero⟩, ?_⟩
  rw [d.self]
  exact ⟨zeroB d, zero_stage d t⟩

theorem boundary (t : Nat) (w : M) : lifts d t (d.N.app w) := by
  apply (criterion d t (d.XN w) (d.NT w).symm).mpr
  rw [d.YT]
  exact zeroLoss d t

theorem difference (t : Nat) {u v x y : M}
    (hu : d.X.app u = 0) (hv : d.T.app u = d.N.app v)
    (hx : d.X.app x = 0) (hy : d.T.app x = d.N.app y) :
    lifts d t (u-x) ↔ loss d t (d.Y.app v - d.Y.app y) := by
  rw [← d.Y.sub]
  apply criterion
  · rw [d.X.sub, hu, hx, d.self]
  · rw [d.T.sub, d.N.sub, hv, hy]

theorem subLifts (t : Nat) {u x : M} (h : lifts d t u) (g : lifts d t x) :
    lifts d t (u-x) := by
  obtain ⟨hu, v, hv, hz⟩ := h
  obtain ⟨hx, y, hy, hyz⟩ := g
  exact (difference d t hu hv hx hy).mpr (subLoss d t
    ((criterion d t hu hv).mp ⟨hu, v, hv, hz⟩)
    ((criterion d t hx hy).mp ⟨hx, y, hy, hyz⟩))

/- Equality modulo the liftable local classes and NM is exactly equality
   modulo liftable representatives, since boundaries themselves lift. -/
theorem absorb (t : Nat) (x : M) :
    lifts d t x ↔ exists z w, lifts d t z ∧ x = z - d.N.app w := by
  constructor
  · intro h
    refine ⟨x, 0, h, ?_⟩
    rw [d.N.zero, d.right]
  · rintro ⟨z, w, hz, rfl⟩
    exact subLifts d t hz (boundary d t w)

def cosets (P H : M -> Prop) (hz : H 0)
    (hs : forall {x y}, H x -> H y -> H (x-y)) :
    Setoid {x // P x} where
  r x y := H (x.val - y.val)
  iseqv := by
    constructor
    · intro x; rw [d.self]; exact hz
    · intro x y h
      have e := hs hz h
      rw [d.rev] at e
      exact e
    · intro x y z h g
      have e := hs h (hs hz g)
      rw [d.rev, d.chain] at e
      exact e

def dom (t : Nat) : Setoid {u // localRep d u} :=
  cosets d (localRep d) (lifts d t)
    ((criterion d t d.X.zero (d.T.zero.trans d.N.zero.symm)).mpr
      (by rw [d.Y.zero]; exact zeroLoss d t)) (subLifts d t)

def cod (t : Nat) : Setoid {b // B d b} :=
  cosets d (B d) (loss d t) (zeroLoss d t) (subLoss d t)

noncomputable def first (u : {x // localRep d x}) : M :=
  Classical.choose u.property.2

theorem witness (u : {x // localRep d x}) : d.T.app u.val = d.N.app (first d u) :=
  Classical.choose_spec u.property.2

noncomputable def edge (t : Nat) : Quotient (dom d t) -> Quotient (cod d t) :=
  Quotient.lift (fun u => Quotient.mk (cod d t)
    ⟨d.Y.app (first d u), inB d u.property.1 (witness d u)⟩) (by
    intro u x h
    exact Quotient.sound ((difference d t u.property.1 (witness d u)
      x.property.1 (witness d x)).mp h))

theorem evaluate (t : Nat) (u : {x // localRep d x}) {v : M}
    (hv : d.T.app u.val = d.N.app v) :
    edge d t (Quotient.mk (dom d t) u) =
      Quotient.mk (cod d t) ⟨d.Y.app v, inB d u.property.1 hv⟩ := by
  apply Quotient.sound
  apply (difference d t u.property.1 (witness d u) u.property.1 hv).mp
  exact (dom d t).iseqv.refl u

theorem injective (t : Nat) : Function.Injective (edge d t) := by
  intro p q
  induction p using Quotient.inductionOn with
  | _ u =>
    induction q using Quotient.inductionOn with
    | _ x =>
      rw [evaluate d t u (witness d u), evaluate d t x (witness d x)]
      intro h
      exact Quotient.sound ((difference d t u.property.1 (witness d u)
        x.property.1 (witness d x)).mpr (Quotient.exact h))

theorem surjective (t : Nat) : Function.Surjective (edge d t) := by
  intro q
  induction q using Quotient.inductionOn with
  | _ b =>
    obtain ⟨_, _, u, v, hu, hv, rfl⟩ := b
    exact ⟨Quotient.mk (dom d t) ⟨u, hu, v, hv⟩, evaluate d t _ hv⟩

theorem scalarR (c : K) {a b : M} (h : R d a b) :
    R d (d.scale c a) (d.scale c b) := by
  obtain ⟨⟨⟨p, rfl⟩, hp⟩, u, v, hx, ht, rfl⟩ := h
  refine ⟨⟨⟨d.scale c p, d.Y.smul c p⟩, ?_⟩, d.scale c u, d.scale c v,
    ?_, ?_, d.Y.smul c v⟩
  · rw [d.N.smul, hp, d.scale0]
  · rw [d.X.smul, hx]
  · rw [d.T.smul, d.N.smul, ht]

theorem scalarB (c : K) {a : M} (h : B d a) : B d (d.scale c a) := by
  have e := scalarR d c h
  rw [d.scale0] at e
  exact e

theorem scalarStage (t : Nat) (c : K) {a : M} (h : stage d t a) :
    stage d t (d.scale c a) := by
  induction t generalizing a with
  | zero => exact d.fscale c h
  | succ i ih =>
    obtain ⟨b, hab, hb⟩ := h
    exact ⟨_, scalarR d c hab, ih hb⟩

theorem scalarLoss (t : Nat) (c : K) {a : M} (h : loss d t a) :
    loss d t (d.scale c a) := by
  obtain ⟨_, ⟨p, hp, rfl⟩, hb, hs⟩ := h
  refine ⟨d.scale c (d.Y.app p), ⟨d.scale c p, ?_, d.Y.smul c p⟩, ?_⟩
  · rw [d.N.smul, hp, d.scale0]
  · rw [← d.scaleSub]
    exact ⟨scalarB d c hb, scalarStage d t c hs⟩

theorem scalarLifts (t : Nat) (c : K) {u : M} (h : lifts d t u) :
    lifts d t (d.scale c u) := by
  obtain ⟨hu, v, hv, hz⟩ := h
  have hx : d.X.app (d.scale c u) = 0 := by rw [d.X.smul, hu, d.scale0]
  have ht : d.T.app (d.scale c u) = d.N.app (d.scale c v) := by
    rw [d.T.smul, d.N.smul, hv]
  apply (criterion d t hx ht).mpr
  rw [d.Y.smul]
  exact scalarLoss d t c ((criterion d t hu hv).mp ⟨hu, v, hv, hz⟩)

theorem subLocal {u x : M} (h : localRep d u) (g : localRep d x) :
    localRep d (u-x) := by
  obtain ⟨hu, v, hv⟩ := h
  obtain ⟨hx, y, hy⟩ := g
  refine ⟨?_, v-y, ?_⟩
  · rw [d.X.sub, hu, hx, d.self]
  · rw [d.T.sub, d.N.sub, hv, hy]

theorem scalarLocal (c : K) {u : M} (h : localRep d u) : localRep d (d.scale c u) := by
  obtain ⟨hu, v, hv⟩ := h
  refine ⟨?_, d.scale c v, ?_⟩
  · rw [d.X.smul, hu, d.scale0]
  · rw [d.T.smul, d.N.smul, hv]

def domSub (t : Nat) (x y : Quotient (dom d t)) : Quotient (dom d t) :=
  Quotient.liftOn₂ x y (fun u v => Quotient.mk (dom d t)
    ⟨u.val - v.val, subLocal d u.property v.property⟩) (by
    intro u v z w h g
    apply Quotient.sound
    change lifts d t ((u.val - v.val) - (z.val - w.val))
    rw [d.swap]
    exact subLifts d t h g)

def codSub (t : Nat) (x y : Quotient (cod d t)) : Quotient (cod d t) :=
  Quotient.liftOn₂ x y (fun u v => Quotient.mk (cod d t)
    ⟨u.val - v.val, subB d u.property v.property⟩) (by
    intro u v z w h g
    apply Quotient.sound
    change loss d t ((u.val - v.val) - (z.val - w.val))
    rw [d.swap]
    exact subLoss d t h g)

def domScale (t : Nat) (c : K) (x : Quotient (dom d t)) : Quotient (dom d t) :=
  Quotient.liftOn x (fun u => Quotient.mk (dom d t)
    ⟨d.scale c u.val, scalarLocal d c u.property⟩) (by
    intro u v h
    apply Quotient.sound
    change lifts d t (d.scale c u.val - d.scale c v.val)
    rw [← d.scaleSub]
    exact scalarLifts d t c h)

def codScale (t : Nat) (c : K) (x : Quotient (cod d t)) : Quotient (cod d t) :=
  Quotient.liftOn x (fun u => Quotient.mk (cod d t)
    ⟨d.scale c u.val, scalarB d c u.property⟩) (by
    intro u v h
    apply Quotient.sound
    change loss d t (d.scale c u.val - d.scale c v.val)
    rw [← d.scaleSub]
    exact scalarLoss d t c h)

theorem edgeSub (t : Nat) (x y : Quotient (dom d t)) :
    edge d t (domSub d t x y) = codSub d t (edge d t x) (edge d t y) := by
  induction x, y using Quotient.inductionOn₂ with
  | _ u v =>
    have ht : d.T.app (u.val - v.val) = d.N.app (first d u - first d v) := by
      rw [d.T.sub, d.N.sub, witness d u, witness d v]
    refine (evaluate d t ⟨_, subLocal d u.property v.property⟩ ht).trans ?_
    apply congrArg (Quotient.mk (cod d t))
    exact Subtype.ext (d.Y.sub _ _)

theorem edgeScale (t : Nat) (c : K) (x : Quotient (dom d t)) :
    edge d t (domScale d t c x) = codScale d t c (edge d t x) := by
  induction x using Quotient.inductionOn with
  | _ u =>
    have ht : d.T.app (d.scale c u.val) = d.N.app (d.scale c (first d u)) := by
      rw [d.T.smul, d.N.smul, witness d u]
    refine (evaluate d t ⟨_, scalarLocal d c u.property⟩ ht).trans ?_
    apply congrArg (Quotient.mk (cod d t))
    exact Subtype.ext (d.Y.smul _ _)

/- Exact identification on actual quotients. This includes independence of
   both the first witness and the representative modulo image N. -/
theorem representative (t : Nat) (u x : {z // localRep d z}) {v y w : M}
    (hv : d.T.app u.val = d.N.app v) (hy : d.T.app x.val = d.N.app y)
    (hw : u.val - x.val = d.N.app w) :
    Quotient.mk (cod d t) ⟨d.Y.app v, inB d u.property.1 hv⟩ =
      Quotient.mk (cod d t) ⟨d.Y.app y, inB d x.property.1 hy⟩ := by
  apply Quotient.sound
  apply (difference d t u.property.1 hv x.property.1 hy).mp
  rw [hw]
  exact boundary d t w

theorem edgeIso (t : Nat) :
    Function.Injective (edge d t) ∧ Function.Surjective (edge d t) ∧
    (∀ x y, edge d t (domSub d t x y) = codSub d t (edge d t x) (edge d t y)) ∧
    (∀ c x, edge d t (domScale d t c x) = codScale d t c (edge d t x)) :=
  ⟨injective d t, surjective d t, edgeSub d t, edgeScale d t⟩

theorem lossAsc (t : Nat) {a : M} (h : loss d t a) : loss d (t+1) a := by
  obtain ⟨w, hw, hb, hs⟩ := h
  exact ⟨w, hw, hb, ascending d t hs⟩

def project (t : Nat) : Quotient (cod d t) -> Quotient (cod d (t+1)) :=
  Quotient.lift (Quotient.mk (cod d (t+1))) (by
    intro u v h
    exact Quotient.sound (lossAsc d t h))

theorem ontoLater (t : Nat) : Function.Surjective (project d t) := by
  intro q
  induction q using Quotient.inductionOn with
  | _ b => exact ⟨Quotient.mk (cod d t) b, rfl⟩

theorem projectSub (t : Nat) (x y : Quotient (cod d t)) :
    project d t (codSub d t x y) =
      codSub d (t+1) (project d t x) (project d t y) := by
  induction x, y using Quotient.inductionOn₂ with
  | _ u v => rfl

theorem projectScale (t : Nat) (c : K) (x : Quotient (cod d t)) :
    project d t (codScale d t c x) =
      codScale d (t+1) c (project d t x) := by
  induction x using Quotient.inductionOn with
  | _ u => rfl

/- A plateau for the stages, not merely for the dimensions of the
   quotients, implies all subsequent projections are injective. -/
theorem plateau (t : Nat) (h : ∀ a, stage d (t+1) a -> stage d t a)
    (i : Nat) {a : M} (ha : stage d (t+i+1) a) : stage d (t+i) a := by
  induction i generalizing a with
  | zero => exact h a ha
  | succ i ih =>
    obtain ⟨b, hab, hb⟩ := ha
    exact ⟨b, hab, ih hb⟩

theorem stable (t : Nat) (h : ∀ a, stage d (t+1) a -> stage d t a)
    (i : Nat) : Function.Injective (project d (t+i)) := by
  intro x y
  induction x, y using Quotient.inductionOn₂ with
  | _ u v =>
    intro e
    change Quotient.mk (cod d (t+i+1)) u = Quotient.mk (cod d (t+i+1)) v at e
    have he : loss d (t+i+1) (u.val-v.val) := Quotient.exact e
    obtain ⟨w, hw, hb, hs⟩ := he
    exact Quotient.sound (show loss d (t+i) (u.val-v.val) from
      ⟨w, hw, hb, plateau d t h i hs⟩)


/- One input supplies both profiles. L models N^(r-2). -/
structure Joint (K M : Type) [Zero M] [Sub M] extends Base K M where
  L : LinearOp K M scale
  NL : forall x, N.app (L.app x) = X.app x
  LN : forall x, L.app (N.app x) = X.app x
  TL : forall x, T.app (L.app x) = L.app (T.app x)
  XY : forall x, X.app (Y.app x) = Y.app (X.app x)

variable (j : Joint K M)

theorem NX (x : M) : j.N.app (j.X.app x) = 0 := by
  rw [← j.LN, j.NL, j.XN]

theorem XT (x : M) : j.X.app (j.T.app x) = j.T.app (j.X.app x) := by
  rw [← j.NL, ← j.TL, j.NT, j.NL]

def C (a : M) : Prop :=
  (exists v, j.Y.app v = a) ∧ exists u, j.N.app u = a ∧ j.T.app u = 0

def odd : Model K M where
  toBase := j.toBase
  finish := fun x => x = 0
  fzero := rfl
  fsub := by rintro _ _ rfl rfl; exact j.self 0
  fscale := by rintro c _ rfl; exact j.scale0 c
  fV := by rintro _ rfl; exact ⟨⟨0, j.Y.zero⟩, j.N.zero⟩
  fker := by rintro _ rfl; exact ⟨0, j.X.zero, j.T.zero⟩

def flipped : Base K M :=
  { j.toBase with N := j.X, X := j.N, XN := NX j, NT := XT j, NY := j.XY }

def even : Model K M where
  toBase := flipped j
  finish := C j
  fzero := ⟨⟨0, j.Y.zero⟩, 0, j.N.zero, j.T.zero⟩
  fsub := by
    rintro a b ⟨⟨v, rfl⟩, u, hu, ht⟩ ⟨⟨w, rfl⟩, z, hz, hs⟩
    refine ⟨⟨v-w, j.Y.sub v w⟩, u-z, ?_, ?_⟩
    · rw [j.N.sub, hu, hz]
    · rw [j.T.sub, ht, hs, j.self]
  fscale := by
    rintro c a ⟨⟨v, rfl⟩, u, hu, ht⟩
    change C j (j.scale c (j.Y.app v))
    refine ⟨⟨j.scale c v, j.Y.smul c v⟩, j.scale c u, ?_, ?_⟩
    · rw [j.N.smul, hu]
    · rw [j.T.smul, ht, j.scale0]
  fV := by
    rintro a ⟨ha, u, rfl, _⟩
    exact ⟨ha, j.XN u⟩
  fker := fun h => h.2

theorem oddEnd (v : M) : zig (odd j) 0 v ↔ j.Y.app v = 0 := Iff.rfl

theorem evenEnd (v : M) :
    zig (even j) 0 v ↔ exists u, j.N.app u = j.Y.app v ∧ j.T.app u = 0 :=
  ⟨fun h => h.2, fun h => ⟨⟨v, rfl⟩, h⟩⟩

theorem oddRelation (a b : M) :
    R (odd j) a b ↔ (exists w, j.Y.app w = a) ∧
      exists u v, j.X.app u = a ∧ j.T.app u = j.N.app v ∧ j.Y.app v = b := by
  constructor
  · exact fun h => ⟨h.1.1, h.2⟩
  · rintro ⟨ha, u, v, rfl, ht, hy⟩
    exact ⟨⟨ha, NX j u⟩, u, v, rfl, ht, hy⟩

theorem evenRelation (a b : M) :
    R (even j) a b ↔ (exists w, j.Y.app w = a) ∧
      exists u v, j.N.app u = a ∧ j.T.app u = j.X.app v ∧ j.Y.app v = b := by
  constructor
  · exact fun h => ⟨h.1.1, h.2⟩
  · rintro ⟨ha, u, v, rfl, ht, hy⟩
    exact ⟨⟨ha, j.XN u⟩, u, v, rfl, ht, hy⟩

theorem R_in_S {a b : M} (h : R (odd j) a b) : R (even j) a b := by
  obtain ⟨ha, u, v, rfl, ht, hy⟩ := (oddRelation j a b).mp h
  apply (evenRelation j _ _).mpr
  refine ⟨ha, j.L.app u, v, j.NL u, ?_, hy⟩
  rw [j.TL, ht, j.LN]

theorem W_nested {a : M} (h : W (odd j) a) : W (even j) a := by
  obtain ⟨v, hv, hy⟩ := h
  change j.N.app v = 0 at hv
  refine ⟨v, ?_, hy⟩
  change j.X.app v = 0
  rw [← j.LN, hv, j.L.zero]

theorem C_in_kernel {a : M} (h : C j a) : R (even j) a 0 := by
  obtain ⟨ha, u, hu, ht⟩ := h
  exact (evenRelation j _ _).mpr ⟨ha, u, 0, hu, ht.trans j.X.zero.symm, j.Y.zero⟩

theorem stage_nested (t : Nat) {a : M} (h : stage (odd j) t a) :
    stage (even j) t a := by
  induction t generalizing a with
  | zero =>
    change a = 0 at h
    exact h.symm ▸ zero_stage (even j) 0
  | succ i ih =>
    obtain ⟨b, hab, hb⟩ := h
    exact ⟨b, R_in_S j hab, ih hb⟩

theorem loss_nested (t : Nat) {a : M} (h : loss (odd j) t a) :
    loss (even j) t a := by
  obtain ⟨w, hw, hb, hs⟩ := h
  exact ⟨w, W_nested j hw, R_in_S j hb, stage_nested j t hs⟩

def identifies (t : Nat) : Prop :=
    Function.Injective (edge d t) ∧ Function.Surjective (edge d t) ∧
    (∀ x y, edge d t (domSub d t x y) = codSub d t (edge d t x) (edge d t y)) ∧
    (∀ c x, edge d t (domScale d t c x) = codScale d t c (edge d t x))

theorem profiles (t : Nat) : identifies (odd j) t ∧ identifies (even j) t :=
  ⟨edgeIso (odd j) t, edgeIso (even j) t⟩

end Parity
#print axioms Parity.V
#print axioms Parity.R
#print axioms Parity.B
#print axioms Parity.W
#print axioms Parity.stage
#print axioms Parity.localRep
#print axioms Parity.zig
#print axioms Parity.lifts
#print axioms Parity.zeroV
#print axioms Parity.inV
#print axioms Parity.endpoints
#print axioms Parity.inB
#print axioms Parity.W_in_B
#print axioms Parity.zeroB
#print axioms Parity.stage_in_V
#print axioms Parity.zero_stage
#print axioms Parity.ascending
#print axioms Parity.recurrence
#print axioms Parity.loss
#print axioms Parity.criterion
#print axioms Parity.subR
#print axioms Parity.subB
#print axioms Parity.subStage
#print axioms Parity.subLoss
#print axioms Parity.zeroLoss
#print axioms Parity.boundary
#print axioms Parity.difference
#print axioms Parity.subLifts
#print axioms Parity.absorb
#print axioms Parity.cosets
#print axioms Parity.dom
#print axioms Parity.cod
#print axioms Parity.first
#print axioms Parity.witness
#print axioms Parity.edge
#print axioms Parity.evaluate
#print axioms Parity.injective
#print axioms Parity.surjective
#print axioms Parity.scalarR
#print axioms Parity.scalarB
#print axioms Parity.scalarStage
#print axioms Parity.scalarLoss
#print axioms Parity.scalarLifts
#print axioms Parity.subLocal
#print axioms Parity.scalarLocal
#print axioms Parity.domSub
#print axioms Parity.codSub
#print axioms Parity.domScale
#print axioms Parity.codScale
#print axioms Parity.edgeSub
#print axioms Parity.edgeScale
#print axioms Parity.representative
#print axioms Parity.edgeIso
#print axioms Parity.lossAsc
#print axioms Parity.project
#print axioms Parity.ontoLater
#print axioms Parity.projectSub
#print axioms Parity.projectScale
#print axioms Parity.plateau
#print axioms Parity.stable
#print axioms Parity.NX
#print axioms Parity.XT
#print axioms Parity.C
#print axioms Parity.odd
#print axioms Parity.flipped
#print axioms Parity.even
#print axioms Parity.oddEnd
#print axioms Parity.evenEnd
#print axioms Parity.oddRelation
#print axioms Parity.evenRelation
#print axioms Parity.R_in_S
#print axioms Parity.W_nested
#print axioms Parity.C_in_kernel
#print axioms Parity.stage_nested
#print axioms Parity.loss_nested
#print axioms Parity.identifies
#print axioms Parity.profiles

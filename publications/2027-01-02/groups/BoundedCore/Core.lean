import Std

/- Bounded core: the all-stages argument. Work in shared coordinates.
   A step is a pair of consecutive edges for alternating relations,
   one edge for marked relations. Stops are respectively the one-
   or two-edge zero test, or the zero / C test. Marks in the
   alternating case are just zero. The small two-edge step must use
   a SMALL intermediate point, not merely have small endpoints.

   Inputs: subtraction laws, subspace and transport data, stage-zero
   repair on starts, and the two span facts of the ambient string
   decomposition. Generators below include scalar multiples. The
   retained finite witnesses are paths, not injectivity hypotheses.
   No dimension, basis existence or construction of the repairs here. -/
namespace CoreRestriction

class Coord (X : Type) extends Zero X, Sub X where
  self : ∀ x : X, x - x = 0
  right : ∀ x : X, x - 0 = x
  exchange : ∀ x y z w : X, (x-y)-(z-w) = (x-z)-(y-w)

variable {X Y : Type} [Coord X] [Coord Y]

structure Side (X : Type) [Coord X] where
  start : X → Prop
  mark : X → Prop
  stop : X → Prop
  step : X → X → Prop
  startZero : start 0
  startSub : ∀ {x y}, start x → start y → start (x-y)
  markZero : mark 0
  markSub : ∀ {x y}, mark x → mark y → mark (x-y)
  stopZero : stop 0
  stopSub : ∀ {x y}, stop x → stop y → stop (x-y)
  stepSub : ∀ {x y z w}, step x y → step z w → step (x-z) (y-w)
  pad : ∀ {x}, stop x → ∃ y, step x y ∧ stop y

def path (a : Side X) : Nat → X → Prop
  | 0, x => a.stop x
  | t+1, x => ∃ y, a.step x y ∧ path a t y

def loss (a : Side X) (t : Nat) (x : X) : Prop :=
  ∃ w, a.mark w ∧ path a t (x-w)

variable {a b : Side X} {c d : Side Y} {x y : X} {t n : Nat}

theorem pathSub (hx : path a t x) (hy : path a t y) : path a t (x-y) := by
  induction t generalizing x y with
  | zero => exact a.stopSub hx hy
  | succ t ih =>
    obtain ⟨z,hz,pz⟩ := hx
    obtain ⟨w,hw,pw⟩ := hy
    exact ⟨z-w,a.stepSub hz hw,ih pz pw⟩

theorem pathNext (h : path a t x) : path a (t+1) x := by
  induction t generalizing x with
  | zero => exact a.pad h
  | succ t ih =>
    obtain ⟨y,e,p⟩ := h
    exact ⟨y,e,ih p⟩

theorem pathLater (h : path a n x) (k : n ≤ t) : path a t x := by
  induction k with
  | refl => exact h
  | step _ ih => exact pathNext ih

theorem lossLater (h : loss a n x) (k : n ≤ t) : loss a t x := by
  obtain ⟨w,m,p⟩ := h
  exact ⟨w,m,pathLater p k⟩

theorem pathLoss (h : path a t x) : loss a t x := by
  exact ⟨0,a.markZero,by rw [Coord.right]; exact h⟩

theorem lossZero (s : Side X) (i : Nat) : loss s i 0 :=
  pathLoss (pathLater (a := s) (n := 0) s.stopZero (Nat.zero_le i))

theorem lossSub (hx : loss a t x) (hy : loss a t y) : loss a t (x-y) := by
  obtain ⟨z,mz,pz⟩ := hx
  obtain ⟨w,mw,pw⟩ := hy
  exact ⟨z-w,a.markSub mz mw,by rw [Coord.exchange]; exact pathSub pz pw⟩

theorem reverseDiff (s : Side X) (i : Nat) (h : loss s i (x-y)) :
    loss s i (y-x) := by
  have r := lossSub (lossZero s i) h
  rw [← Coord.self y,Coord.exchange,Coord.self,Coord.right] at r
  exact r

def heads (s : Side X) := {v : X // s.start v}

def congruence (s : Side X) (i : Nat) : Setoid (heads s) where
  r u v := loss s i (u.val-v.val)
  iseqv := by
    constructor
    · intro u
      rw [Coord.self]
      exact lossZero s i
    · intro u v h
      exact reverseDiff s i h
    · intro u v w h k
      have m := lossSub h (reverseDiff s i k)
      rw [Coord.exchange,Coord.self,Coord.right] at m
      exact m

def output (s : Side X) (i : Nat) := Quotient (congruence s i)

structure Restriction (small large : Side X) : Prop where
  starts : ∀ {v}, small.start v → large.start v
  marks : ∀ {v}, small.mark v → large.mark v
  stops : ∀ {v}, small.stop v → large.stop v
  steps : ∀ {v w}, small.step v w → large.step v w

theorem liftPath (r : Restriction a b) (h : path a t x) : path b t x := by
  induction t generalizing x with
  | zero => exact r.stops h
  | succ t ih =>
    obtain ⟨w,e,p⟩ := h
    exact ⟨w,r.steps e,ih p⟩

theorem liftLoss (r : Restriction a b) (h : loss a t x) : loss b t x := by
  obtain ⟨w,m,p⟩ := h
  exact ⟨w,r.marks m,liftPath r p⟩

def inclusion (r : Restriction a b) (i : Nat) : output a i → output b i :=
  Quotient.lift (fun u : heads a =>
    Quotient.mk (congruence b i) ⟨u.val,r.starts u.property⟩)
    (fun _ _ h => Quotient.sound (liftLoss r h))

/- Subtraction hull; take as generators all scaled head representatives. -/
inductive Hull (g : X → Prop) : X → Prop where
  | zero : Hull g 0
  | gen {v} : g v → Hull g v
  | diff {v w} : Hull g v → Hull g w → Hull g (v-w)

theorem hullInd {g p : X → Prop} (hz : p 0) (hg : ∀ v, g v → p v)
    (hd : ∀ {v w}, p v → p w → p (v-w)) (h : Hull g x) : p x := by
  induction h with
  | zero => exact hz
  | gen h => exact hg _ h
  | diff _ _ u v => exact hd u v

structure Data (small large : Side X) where
  sub : Restriction small large
  repair : ∀ v, small.start v → loss large 0 v → loss small 0 v
  head : X → Prop
  finite : Nat → X → Prop
  kept : ∀ v, head v → small.start v
  among : ∀ i v, finite i v → head v
  witness : ∀ i v, finite i v → path small i v
  span : ∀ v, large.start v → ∃ w, Hull head w ∧ loss large 0 (v-w)
  kernel : ∀ i v, large.start v → loss large i v →
    ∃ w, Hull (fun z => ∃ j, j ≤ i ∧ finite j z) w ∧ loss large 0 (v-w)

theorem allStarts (h : Data a b) (u : Hull h.head x) : a.start x :=
  hullInd a.startZero h.kept a.startSub u

theorem dyingHull (h : Data a b)
    (u : Hull (fun z => ∃ j, j ≤ t ∧ h.finite j z) x) :
    a.start x ∧ loss a t x := by
  apply hullInd (p := fun z => a.start z ∧ loss a t z) _ _ _ u
  · exact ⟨a.startZero,lossZero a t⟩
  · rintro v ⟨j,l,k⟩
    exact ⟨h.kept _ (h.among j v k),pathLoss (pathLater (h.witness j v k) l)⟩
  · intro v w hv hw
    exact ⟨a.startSub hv.1 hw.1,lossSub hv.2 hw.2⟩

theorem reflected (h : Data a b) (s : a.start x) (k : loss b t x) :
    loss a t x := by
  obtain ⟨w,hw,e⟩ := h.kernel t x (h.sub.starts s) k
  obtain ⟨sw,lw⟩ := dyingHull h hw
  have er := lossLater (h.repair _ (a.startSub s sw) e) (Nat.zero_le t)
  have res := lossSub er (lossSub (lossZero a t) lw)
  rw [Coord.exchange,Coord.self,Coord.right,Coord.right] at res
  exact res

theorem injective (h : Data a b) (i : Nat) (u v : output a i)
    (e : inclusion h.sub i u = inclusion h.sub i v) : u = v := by
  induction u using Quotient.inductionOn with
  | _ x =>
    induction v using Quotient.inductionOn with
    | _ y =>
      apply Quotient.sound
      apply reflected h (a.startSub x.property y.property)
      exact Quotient.exact e

theorem onto (h : Data a b) (i : Nat) (u : output b i) :
    ∃ v, inclusion h.sub i v = u := by
  induction u using Quotient.inductionOn with
  | _ x =>
    obtain ⟨w,hw,e⟩ := h.span x.val x.property
    refine ⟨Quotient.mk (congruence a i) ⟨w,allStarts h hw⟩,?_⟩
    exact Eq.symm (Quotient.sound (lossLater e (Nat.zero_le i)))

structure Arrow (src : Side X) (dst : Side Y) (j : Nat) (f : X → Y) : Prop where
  starts : ∀ {v}, src.start v → dst.start (f v)
  marks : ∀ {v}, src.mark v → dst.mark (f v)
  steps : ∀ {v w}, src.step v w → dst.step (f v) (f w)
  stops : ∀ {v}, src.stop v → path dst j (f v)
  diff : ∀ v w, f (v-w) = f v - f w

variable {f : X → Y} {j : Nat}

theorem transport (m : Arrow a c j f) (p : path a t x) : path c (j+t) (f x) := by
  induction t generalizing x with
  | zero => exact m.stops p
  | succ t ih =>
    obtain ⟨w,e,q⟩ := p
    exact ⟨f w,m.steps e,ih q⟩

theorem mapLoss (m : Arrow a c j f) (p : loss a t x) : loss c (j+t) (f x) := by
  obtain ⟨w,mw,q⟩ := p
  exact ⟨f w,m.marks mw,by rw [← m.diff]; exact transport m q⟩

def action (m : Arrow a c j f) (i : Nat) : output a i → output c (j+i) :=
  Quotient.lift (fun u : heads a =>
    Quotient.mk (congruence c (j+i)) ⟨f u.val,m.starts u.property⟩) (by
      intro u v h
      apply Quotient.sound
      change loss c (j+i) (f u.val - f v.val)
      rw [← m.diff]
      exact mapLoss m h)

theorem square (r : Restriction a b) (s : Restriction c d)
    (small : Arrow a c j f) (large : Arrow b d j f) (i : Nat) (u : output a i) :
    inclusion s (j+i) (action small i u) = action large i (inclusion r i u) := by
  induction u using Quotient.inductionOn with
  | _ => rfl

theorem period (s : Side X) : Arrow s s 1 id where
  starts := fun h => h
  marks := fun h => h
  steps := fun h => h
  stops := fun h => pathNext (a := s) (t := 0) h
  diff _ _ := rfl

theorem periodSquare (r : Restriction a b) (i : Nat) (u : output a i) :
    inclusion r (1+i) (action (period a) i u) =
      action (period b) i (inclusion r i u) :=
  square r r (period a) (period b) i u

end CoreRestriction

#print axioms CoreRestriction.path
#print axioms CoreRestriction.loss
#print axioms CoreRestriction.pathSub
#print axioms CoreRestriction.pathNext
#print axioms CoreRestriction.pathLater
#print axioms CoreRestriction.lossLater
#print axioms CoreRestriction.pathLoss
#print axioms CoreRestriction.lossZero
#print axioms CoreRestriction.lossSub
#print axioms CoreRestriction.reverseDiff
#print axioms CoreRestriction.heads
#print axioms CoreRestriction.congruence
#print axioms CoreRestriction.output
#print axioms CoreRestriction.liftPath
#print axioms CoreRestriction.liftLoss
#print axioms CoreRestriction.inclusion
#print axioms CoreRestriction.hullInd
#print axioms CoreRestriction.allStarts
#print axioms CoreRestriction.dyingHull
#print axioms CoreRestriction.reflected
#print axioms CoreRestriction.injective
#print axioms CoreRestriction.onto
#print axioms CoreRestriction.transport
#print axioms CoreRestriction.mapLoss
#print axioms CoreRestriction.action
#print axioms CoreRestriction.square
#print axioms CoreRestriction.period
#print axioms CoreRestriction.periodSquare

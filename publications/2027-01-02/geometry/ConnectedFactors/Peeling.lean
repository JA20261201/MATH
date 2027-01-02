import Std

/-!
Quadratic splitting in the nonunital maximal ideal A.
K is the coefficient type. We list just the identities used below.
The input includes double annihilation for m², a lift U of
(0:m²)/((0:m²)∩m²), and representability of restricted product
functionals on U. Separation is derived without representability. No complement to U in A, projection, cross-product
vanishing, or multiplicative splitting is part of the input.
-/

namespace Peeling

variable {A K : Type} [Zero A] [Add A] [Neg A] [Mul A] [SMul K A]

def Socle (x : A) : Prop := ∀ y : A, x * y = 0

def AnnTwo (x : A) : Prop := ∀ y z : A, x * (y * z) = 0

/-- Linear span of products in the maximal ideal. -/
inductive Square (K : Type) {A : Type} [Zero A] [Add A] [Mul A] [SMul K A] :
    A → Prop where
  | zero : Square K (0 : A)
  | prod (x y : A) : Square K (x * y)
  | plus {x y : A} : Square K x → Square K y → Square K (x + y)
  | scale (a : K) {x : A} : Square K x → Square K (a • x)

structure Data (A K : Type) [Zero A] [Add A] [Neg A] [Mul A] [SMul K A] where
  plusComm : ∀ x y : A, x + y = y + x
  plusAssoc : ∀ x y z : A, (x + y) + z = x + (y + z)
  plusZero : ∀ x : A, x + 0 = x
  plusNeg : ∀ x : A, x + -x = 0
  timesComm : ∀ x y : A, x * y = y * x
  timesAssoc : ∀ x y z : A, (x * y) * z = x * (y * z)
  timesZero : ∀ x : A, x * 0 = 0
  timesPlus : ∀ x y z : A, x * (y + z) = x * y + x * z
  timesNeg : ∀ x y : A, x * -y = -(x * y)
  timesScale : ∀ (a : K) (x y : A), x * (a • y) = a • (x * y)
  scaleZero : ∀ a : K, a • (0 : A) = 0
  read : A → K
  socSep : ∀ x y : A, Socle x → Socle y → read x = read y → x = y
  U : A → Prop
  uZero : U 0
  uPlus : ∀ x y : A, U x → U y → U (x + y)
  uScale : ∀ (a : K) (x : A), U x → U (a • x)
  uAnn : ∀ x : A, U x → AnnTwo x
  uNeg : ∀ x : A, U x → U (-x)
  disjoint : ∀ x : A, U x → Square K x → x = 0
  covers : ∀ w : A, AnnTwo w → ∃ u r : A, U u ∧ Square K r ∧ w = u + r
  doubleAnn : ∀ x : A, (∀ w : A, AnnTwo w → w * x = 0) → Square K x
  represents : ∀ x : A, ∃ v : A, U v ∧ ∀ u : A, U u → read (u * v) = read (u * x)

namespace Data

variable (D : Data A K)

def Core (x : A) : Prop := ∀ u : A, D.U u → u * x = 0

def Block (x : A) : Prop := ∃ u s : A, D.U u ∧ Socle s ∧ x = u + s

noncomputable def proj (x : A) : A := Classical.choose (D.represents x)

theorem projMem (x : A) : D.U (D.proj x) :=
  (Classical.choose_spec (D.represents x)).1

theorem uProduct {u : A} (hu : D.U u) (x : A) : Socle (u * x) := by
  intro y
  rw [D.timesAssoc]
  exact D.uAnn u hu x y

include D in
theorem killsSquare {w x : A} (hw : AnnTwo w) (hx : Square K x) : w * x = 0 := by
  induction hx with
  | zero => exact D.timesZero w
  | prod x y => exact hw x y
  | plus _ _ ihx ihy => rw [D.timesPlus, ihx, ihy, D.plusZero]
  | scale a _ ih => rw [D.timesScale, ih, D.scaleZero]

include D in
theorem zeroSoc : Socle (0 : A) := by
  intro z
  rw [D.timesComm, D.timesZero]

include D in
theorem radical (x : A) :
    (∀ w : A, AnnTwo w → D.read (w * x) = D.read 0) ↔ Square K x := by
  constructor
  · intro h
    apply D.doubleAnn
    intro w hw
    have hs : Socle (w * x) := by
      intro y
      rw [D.timesAssoc, hw x y]
    exact D.socSep _ _ hs D.zeroSoc (h w hw)
  · intro hs w hw
    rw [D.killsSquare hw hs]

theorem separated (x y : A) (hx : D.U x) (hy : D.U y)
    (test : ∀ u : A, D.U u → D.read (u * x) = D.read (u * y)) : x = y := by
  have hm := D.uPlus _ _ hx (D.uNeg y hy)
  have hz : x + -y = 0 := by
    apply D.disjoint _ hm
    apply D.doubleAnn
    intro w hw
    obtain ⟨u, r, hu, hr, rfl⟩ := D.covers w hw
    have h := D.socSep _ _ (D.uProduct hu x) (D.uProduct hu y) (test u hu)
    rw [D.timesComm, D.timesPlus, D.killsSquare (D.uAnn _ hm) hr, D.plusZero,
      D.timesComm, D.timesPlus, D.timesNeg, h, D.plusNeg]
  calc
    x = x + (-y + y) := by rw [D.plusComm (-y), D.plusNeg, D.plusZero]
    _ = y := by rw [← D.plusAssoc, hz, D.plusComm 0, D.plusZero]

theorem projProduct {u : A} (hu : D.U u) (x : A) : u * D.proj x = u * x :=
  D.socSep _ _ (D.uProduct hu _) (D.uProduct hu _)
    ((Classical.choose_spec (D.represents x)).2 u hu)

theorem projUnique {x v : A} (hv : D.U v)
    (h : ∀ u : A, D.U u → u * v = u * x) : D.proj x = v := by
  apply D.separated _ _ (D.projMem x) hv
  intro u hu
  rw [D.projProduct hu, h u hu]

theorem retract {u : A} (hu : D.U u) : D.proj u = u :=
  D.projUnique hu (fun _ _ => rfl)

theorem idempotent (x : A) : D.proj (D.proj x) = D.proj x :=
  D.retract (D.projMem x)

theorem projPlus (x y : A) : D.proj (x + y) = D.proj x + D.proj y := by
  apply D.projUnique (D.uPlus _ _ (D.projMem x) (D.projMem y))
  intro u hu
  rw [D.timesPlus, D.timesPlus, D.projProduct hu, D.projProduct hu]

theorem projScale (a : K) (x : A) : D.proj (a • x) = a • D.proj x := by
  apply D.projUnique (D.uScale _ _ (D.projMem x))
  intro u hu
  rw [D.timesScale, D.timesScale, D.projProduct hu]

theorem coreIff (x : A) : D.Core x ↔ D.proj x = 0 := by
  constructor
  · intro hx
    exact D.projUnique D.uZero (fun u hu => (D.timesZero u).trans (hx u hu).symm)
  · intro hx u hu
    rw [← D.projProduct hu x, hx, D.timesZero]

theorem corePlus {x y : A} (hx : D.Core x) (hy : D.Core y) : D.Core (x + y) := by
  intro u hu
  rw [D.timesPlus, hx u hu, hy u hu, D.plusZero]

theorem coreScale (a : K) {x : A} (hx : D.Core x) : D.Core (a • x) := by
  intro u hu
  rw [D.timesScale, hx u hu, D.scaleZero]

theorem coreProduct (x y : A) : D.Core (x * y) := fun u hu => D.uAnn u hu x y

theorem squareCore {x : A} (hx : Square K x) : D.Core x := by
  induction hx with
  | zero => exact fun u _ => D.timesZero u
  | prod x y => exact D.coreProduct x y
  | plus _ _ ihx ihy => exact D.corePlus ihx ihy
  | scale a _ ih => exact D.coreScale a ih

theorem socCore {s : A} (hs : Socle s) : D.Core s := by
  intro u _
  rw [D.timesComm, hs u]

theorem direct {x : A} (hu : D.U x) (hc : D.Core x) : x = 0 :=
  (D.retract hu).symm.trans ((D.coreIff x).mp hc)

theorem remainder (x : A) : D.Core (x + -D.proj x) := by
  intro u hu
  rw [D.timesPlus, D.timesNeg, D.projProduct hu, D.plusNeg]

theorem split (x : A) : ∃ u v : A, D.U u ∧ D.Core v ∧ x = u + v := by
  refine ⟨D.proj x, x + -D.proj x, D.projMem x, D.remainder x, ?_⟩
  rw [D.plusComm x, ← D.plusAssoc, D.plusNeg, D.plusComm 0, D.plusZero]

theorem splitUnique {u v r s : A} (hu : D.U u) (hv : D.Core v)
    (hr : D.U r) (hs : D.Core s) (h : u + v = r + s) : u = r ∧ v = s := by
  have eq := congrArg D.proj h
  rw [D.projPlus, D.projPlus, D.retract hu, D.retract hr,
    (D.coreIff _).mp hv, (D.coreIff _).mp hs, D.plusZero, D.plusZero] at eq
  subst r
  have eq' := congrArg (fun x => -u + x) h
  change -u + (u + v) = -u + (u + s) at eq'
  rw [← D.plusAssoc, ← D.plusAssoc, D.plusComm (-u), D.plusNeg,
    D.plusComm 0, D.plusComm 0, D.plusZero, D.plusZero] at eq'
  exact ⟨rfl, eq'⟩

theorem coreSocle {x : A} (hx : D.Core x) :
    (∀ y : A, D.Core y → x * y = 0) ↔ Socle x := by
  constructor
  · intro h y
    obtain ⟨u, v, hu, hv, rfl⟩ := D.split y
    rw [D.timesPlus, D.timesComm x u, hx u hu, h v hv, D.plusZero]
  · exact fun h y _ => h y

theorem cross {x y : A} (hx : D.Block x) (hy : D.Core y) : x * y = 0 := by
  obtain ⟨u, s, hu, hs, rfl⟩ := hx
  rw [D.timesComm, D.timesPlus, D.timesComm y u, D.timesComm y s,
    hy u hu, hs y, D.plusZero]

theorem blockProduct {x : A} (hx : D.Block x) (y : A) : Socle (x * y) := by
  obtain ⟨u, s, hu, hs, rfl⟩ := hx
  rw [D.timesComm, D.timesPlus, D.timesComm y u, D.timesComm y s, hs y, D.plusZero]
  exact D.uProduct hu y

theorem blockSocle {x : A} (hx : D.Block x) :
    (∀ y : A, D.Block y → x * y = 0) ↔ Socle x := by
  constructor
  · intro h y
    obtain ⟨u, v, hu, hv, rfl⟩ := D.split y
    have hb : D.Block u := ⟨u, 0, hu, D.zeroSoc, (D.plusZero u).symm⟩
    rw [D.timesPlus, h u hb, D.cross hx hv, D.plusZero]
  · exact fun h y _ => h y

theorem common {x : A} : D.Block x ∧ D.Core x ↔ Socle x := by
  constructor
  · rintro ⟨hb, hc⟩
    apply (D.blockSocle hb).mp
    intro y hy
    rw [D.timesComm, D.cross hy hc]
  · intro h
    exact ⟨⟨0, x, D.uZero, h, (D.plusComm 0 x).trans (D.plusZero x) |>.symm⟩,
      D.socCore h⟩

theorem blockNontrivial {u : A} (hu : D.U u) (hn : u ≠ 0) :
    ∃ v : A, D.U v ∧ v * u ≠ 0 := by
  apply Classical.byContradiction
  intro h
  apply hn
  apply D.direct hu
  intro v hv
  exact Classical.byContradiction (fun hne => h ⟨v, hv, hne⟩)

noncomputable def rest (x : A) : A := x + -D.proj x

theorem parts (x : A) : D.proj x + D.rest x = x := by
  unfold rest
  rw [D.plusComm x, ← D.plusAssoc, D.plusNeg, D.plusComm 0, D.plusZero]

theorem projRest (x : A) : D.proj (D.rest x) = 0 :=
  (D.coreIff _).mp (D.remainder x)

include D in
theorem cancelLeft {x y z : A} (h : x + y = x + z) : y = z := by
  have h' : -x + (x + y) = -x + (x + z) := congrArg (fun t => -x + t) h
  rw [← D.plusAssoc, ← D.plusAssoc, D.plusComm (-x), D.plusNeg,
    D.plusComm 0, D.plusComm 0, D.plusZero, D.plusZero] at h'
  exact h'

include D in
theorem grid (x y z t : A) : (x + y) + (z + t) = (x + z) + (y + t) := by
  rw [D.plusAssoc, D.plusAssoc x z, ← D.plusAssoc y, D.plusComm y z,
    D.plusAssoc z]

include D in
theorem distribute (x y z t : A) :
    (x + y) * (z + t) = (x * z + x * t) + (y * z + y * t) := by
  rw [D.timesComm, D.timesPlus, D.timesComm (z + t) x, D.timesComm (z + t) y,
    D.timesPlus, D.timesPlus]

theorem restPlus (x y : A) : D.rest (x + y) = D.rest x + D.rest y := by
  apply D.cancelLeft (x := D.proj (x + y))
  rw [D.parts, D.projPlus, D.grid, D.parts, D.parts]

theorem restOfCore {x : A} (hx : D.Core x) : D.rest x = x := by
  have h := D.parts x
  rw [(D.coreIff _).mp hx, D.plusComm 0, D.plusZero] at h
  exact h

theorem restOfLift {x u r : A} (hu : D.U u) (hr : Square K r) (h : x = u + r) :
    D.rest x = r :=
  (D.splitUnique (D.projMem x) (D.remainder x) hu (D.squareCore hr)
    ((D.parts x).trans h)).2

theorem smallChange {t : A} (ht : AnnTwo t) : Square K (D.rest t) := by
  obtain ⟨u, r, hu, hr, eq⟩ := D.covers t ht
  rw [D.restOfLift hu hr eq]
  exact hr

end Data

/-!
Change of lift. Equality of the two lifts modulo the square
is derived in smallChange above. The half-form identity
is supplied, for example, by projection to one side of a hyperbolic
splitting on E.U. Its existence is not proved here.
-/
structure Transfer (D E : Data A K) where
  negSquare : ∀ t : A, Square K t → Square K (-t)
  scalePlus : ∀ (a : K) (x y : A), a • (x + y) = a • x + a • y
  half : A → A
  hMem : ∀ t : A, E.U t → E.U (half t)
  hPlus : ∀ x y : A, E.U x → E.U y → half (x + y) = half x + half y
  hScale : ∀ (a : K) (x : A), E.U x → half (a • x) = a • half x
  hSplit : ∀ x y : A, E.U x → E.U y → half x * y + x * half y = x * y

namespace Transfer

variable {D E : Data A K} (G : Transfer D E)

noncomputable def correction (x : A) : A := D.rest (G.half (E.proj x))

noncomputable def move (x : A) : A := E.rest x + G.correction x

theorem small (x : A) : Square K (G.correction x) :=
  D.smallChange (E.uAnn _ (G.hMem _ (E.projMem x)))

theorem mapsCore (x : A) : E.Core (G.move x) :=
  E.corePlus (E.remainder x) (E.squareCore (G.small x))

theorem balance (x : A) : E.proj x + G.move x = x + G.correction x := by
  unfold move
  rw [← D.plusAssoc, E.parts]

theorem movePlus (x y : A) : G.move (x + y) = G.move x + G.move y := by
  unfold move correction
  rw [E.restPlus, E.projPlus, G.hPlus _ _ (E.projMem x) (E.projMem y),
    D.restPlus, D.grid]

theorem restScale (B : Data A K) (a : K) (x : A)
    (h : ∀ y z : A, a • (y + z) = a • y + a • z) :
    B.rest (a • x) = a • B.rest x := by
  apply B.cancelLeft (x := B.proj (a • x))
  rw [B.parts, B.projScale, ← h, B.parts]

theorem moveScale (a : K) (x : A) : G.move (a • x) = a • G.move x := by
  unfold move correction
  rw [restScale E a x (G.scalePlus a), E.projScale, G.hScale a _ (E.projMem x),
    restScale D a _ (G.scalePlus a), G.scalePlus]

theorem fixesSquare {x : A} (h : Square K x) : G.move x = x := by
  have p : E.proj x = 0 := (E.coreIff x).mp (E.squareCore h)
  have z : G.half 0 = 0 := by
    apply D.cancelLeft (x := G.half 0)
    rw [← G.hPlus _ _ E.uZero E.uZero, D.plusZero, D.plusZero]
  have h0 : D.Core 0 := fun u _ => D.timesZero u
  unfold move correction
  rw [E.restOfCore (E.squareCore h), p, z, D.restOfCore h0, D.plusZero]

theorem correctionProduct (x : A) {y : A} (h : D.Core y) :
    G.correction x * y = G.half (E.proj x) * E.proj y := by
  let t := G.half (E.proj x)
  have ht : E.U t := G.hMem _ (E.projMem x)
  change D.rest t * y = t * E.proj y
  rw [E.projProduct ht]
  have eq := congrArg (fun w => y * w) (D.parts t)
  change y * (D.proj t + D.rest t) = y * t at eq
  rw [D.timesPlus, D.timesComm y (D.proj t), h _ (D.projMem t), D.plusComm 0,
    D.plusZero, D.timesComm y, D.timesComm y] at eq
  exact eq

theorem correctionZero (x y : A) : G.correction x * G.correction y = 0 := by
  rw [G.correctionProduct x (D.squareCore (G.small y)),
    (E.coreIff _).mp (E.squareCore (G.small y)), D.timesZero]

theorem moveTimes {x y : A} (hx : D.Core x) (hy : D.Core y) :
    G.move (x * y) = G.move x * G.move y := by
  have h := congrArg (fun z => z * (E.proj y + G.move y)) (G.balance x)
  change (E.proj x + G.move x) * (E.proj y + G.move y) =
    (x + G.correction x) * (E.proj y + G.move y) at h
  have h' : (E.proj x + G.move x) * (E.proj y + G.move y) =
      (x + G.correction x) * (y + G.correction y) :=
    h.trans (congrArg (fun z => (x + G.correction x) * z) (G.balance y))
  rw [D.distribute, G.mapsCore y _ (E.projMem x), D.timesComm (G.move x) (E.proj y),
    G.mapsCore x _ (E.projMem y), D.plusZero, D.plusComm 0, D.plusZero,
    D.distribute, G.correctionZero, D.plusZero, D.timesComm x (G.correction y),
    G.correctionProduct y hx, D.timesComm (G.half (E.proj y)), G.correctionProduct x hy,
    D.plusAssoc (x * y), D.plusComm (E.proj x * G.half (E.proj y)),
    G.hSplit _ _ (E.projMem x) (E.projMem y), D.plusComm (x * y)] at h'
  rw [G.fixesSquare (.prod x y)]
  exact (D.cancelLeft h').symm

theorem projRecover {x : A} (hx : D.Core x) :
    D.proj (E.proj x) + D.proj (G.move x) = 0 := by
  rw [← D.projPlus, G.balance, D.projPlus, (D.coreIff _).mp hx,
    (D.coreIff _).mp (D.squareCore (G.small x)), D.plusZero]

theorem recoverLift (D E : Data A K) (x : A) : E.proj (D.proj (E.proj x)) = E.proj x := by
  have h := congrArg E.proj (D.parts (E.proj x))
  rw [E.projPlus, (E.coreIff _).mp (E.squareCore (D.smallChange (E.uAnn _ (E.projMem x)))),
    D.plusZero, E.idempotent] at h
  exact h

theorem moveInjective {x y : A} (hx : D.Core x) (hy : D.Core y)
    (heq : G.move x = G.move y) : x = y := by
  have p : D.proj (E.proj x) = D.proj (E.proj y) := by
    apply D.cancelLeft (x := D.proj (G.move y))
    rw [D.plusComm _ (D.proj (E.proj y)), G.projRecover hy, ← heq,
      D.plusComm, G.projRecover hx]
  have q : E.proj x = E.proj y :=
    (recoverLift D E x).symm.trans ((congrArg E.proj p).trans (recoverLift D E y))
  have c : G.correction x = G.correction y := by unfold correction; rw [q]
  apply D.cancelLeft (x := G.correction x)
  rw [D.plusComm _ x, ← G.balance x, heq, q, G.balance y, c, D.plusComm y]

theorem moveSurjective {y : A} (hy : E.Core y) :
    ∃ x : A, D.Core x ∧ G.move x = y := by
  let v := D.rest y
  let w := E.rest (D.proj y)
  have h : w + E.rest v = y := by
    change E.rest (D.proj y) + E.rest (D.rest y) = y
    rw [← E.restPlus, D.parts, E.restOfCore hy]
  have hs : Square K (w + -G.correction v) :=
    .plus (E.smallChange (D.uAnn _ (D.projMem y))) (G.negSquare _ (G.small v))
  refine ⟨w + -G.correction v + v, D.corePlus (D.squareCore hs) (D.remainder y), ?_⟩
  rw [G.movePlus, G.fixesSquare hs]
  unfold move
  rw [D.grid, D.plusComm (-G.correction v), D.plusNeg, D.plusZero, h]

end Transfer
end Peeling

#print axioms Peeling.Socle
#print axioms Peeling.AnnTwo
#print axioms Peeling.Data.Core
#print axioms Peeling.Data.Block
#print axioms Peeling.Data.proj
#print axioms Peeling.Data.projMem
#print axioms Peeling.Data.uProduct
#print axioms Peeling.Data.killsSquare
#print axioms Peeling.Data.zeroSoc
#print axioms Peeling.Data.radical
#print axioms Peeling.Data.separated
#print axioms Peeling.Data.projProduct
#print axioms Peeling.Data.projUnique
#print axioms Peeling.Data.retract
#print axioms Peeling.Data.idempotent
#print axioms Peeling.Data.projPlus
#print axioms Peeling.Data.projScale
#print axioms Peeling.Data.coreIff
#print axioms Peeling.Data.corePlus
#print axioms Peeling.Data.coreScale
#print axioms Peeling.Data.coreProduct
#print axioms Peeling.Data.squareCore
#print axioms Peeling.Data.socCore
#print axioms Peeling.Data.direct
#print axioms Peeling.Data.remainder
#print axioms Peeling.Data.split
#print axioms Peeling.Data.splitUnique
#print axioms Peeling.Data.coreSocle
#print axioms Peeling.Data.cross
#print axioms Peeling.Data.blockProduct
#print axioms Peeling.Data.blockSocle
#print axioms Peeling.Data.common
#print axioms Peeling.Data.blockNontrivial
#print axioms Peeling.Data.rest
#print axioms Peeling.Data.parts
#print axioms Peeling.Data.projRest
#print axioms Peeling.Data.cancelLeft
#print axioms Peeling.Data.grid
#print axioms Peeling.Data.distribute
#print axioms Peeling.Data.restPlus
#print axioms Peeling.Data.restOfCore
#print axioms Peeling.Data.restOfLift
#print axioms Peeling.Data.smallChange
#print axioms Peeling.Transfer.correction
#print axioms Peeling.Transfer.move
#print axioms Peeling.Transfer.small
#print axioms Peeling.Transfer.mapsCore
#print axioms Peeling.Transfer.balance
#print axioms Peeling.Transfer.movePlus
#print axioms Peeling.Transfer.restScale
#print axioms Peeling.Transfer.moveScale
#print axioms Peeling.Transfer.fixesSquare
#print axioms Peeling.Transfer.correctionProduct
#print axioms Peeling.Transfer.correctionZero
#print axioms Peeling.Transfer.moveTimes
#print axioms Peeling.Transfer.projRecover
#print axioms Peeling.Transfer.recoverLift
#print axioms Peeling.Transfer.moveInjective
#print axioms Peeling.Transfer.moveSurjective

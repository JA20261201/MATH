import Std

/-! C325. Incidence for the orbit test on G/L.
    pull H x is x⁻¹ H x. Subgroups are predicates with explicit closure laws.
    We work on representatives when describing the N/H action; the orbit
    classification itself uses a quotient. No finiteness is needed until the
    assumption that nontrivial subgroups contain a subgroup of prime order. -/

namespace Incidence

class Group (G : Type u) extends Mul G, One G, Inv G where
  assoc (a b c : G) : (a * b) * c = a * (b * c)
  unitL (a : G) : 1 * a = a
  unitR (a : G) : a * 1 = a
  invL (a : G) : a⁻¹ * a = 1
  invR (a : G) : a * a⁻¹ = 1

open Group

variable {G : Type u} [Group G]

structure Sub (H : G → Prop) : Prop where
  unit : H 1
  prod : ∀ {x y}, H x → H y → H (x * y)
  inverse : ∀ {x}, H x → H x⁻¹

theorem inverseUnique {a b : G} (h : b * a = 1) : a⁻¹ = b := by
  calc
    a⁻¹ = b * a * a⁻¹ := by rw [h, unitL]
    _ = b := by rw [assoc, invR, unitR]

theorem inverseMul (a b : G) : (a * b)⁻¹ = b⁻¹ * a⁻¹ := by
  apply inverseUnique
  rw [assoc, ← assoc a⁻¹, invL, unitL, invL]

theorem inverseInv (x : G) : (x⁻¹)⁻¹ = x :=
  inverseUnique (invR x)

theorem cancelEnd (y x : G) : y * x * x⁻¹ = y := by
  rw [assoc, invR, unitR]

theorem cancelEndInv (y x : G) : y * x⁻¹ * x = y := by
  rw [assoc, invL, unitR]

def pull (H : G → Prop) (x a : G) : Prop := H (x * a * x⁻¹)

def normal (H : G → Prop) (n : G) : Prop := pull H n = H

def contributes (H L : G → Prop) (x : G) : Prop := ∀ a, L a → pull H x a

def eligible (H L K : G → Prop) : Prop :=
  (∃ x, pull H x = K) ∧ ∀ a, L a → K a

def orbit (H : G → Prop) (x y : G) : Prop := ∃ n, normal H n ∧ y = n * x

variable {H L : G → Prop}

theorem pullUnit (H : G → Prop) : pull H 1 = H := by
  have h : (1 : G)⁻¹ = 1 := inverseUnique (unitL 1)
  funext a
  unfold pull
  rw [h, unitL, unitR]

theorem pullMul (H : G → Prop) (n x : G) : pull H (n * x) = pull (pull H n) x := by
  funext a
  unfold pull
  rw [inverseMul]
  simp only [assoc]

theorem pullSub (hh : Sub H) (x : G) : Sub (pull H x) := by
  constructor
  · unfold pull
    rw [unitR, invR]
    exact hh.unit
  · intro a b ha hb
    have h := hh.prod ha hb
    unfold pull
    rw [← assoc, ← assoc _ x b, cancelEndInv, assoc x a b] at h
    exact h
  · intro a ha
    have h := hh.inverse ha
    rw [inverseMul, inverseMul, inverseInv, ← assoc] at h
    exact h

theorem normalSub (H : G → Prop) : Sub (normal H) := by
  constructor
  · exact pullUnit H
  · intro n m hn hm
    unfold normal at *
    rw [pullMul, hn, hm]
  · intro n hn
    unfold normal at *
    calc
      pull H n⁻¹ = pull (pull H n) n⁻¹ := congrArg (fun K => pull K n⁻¹) hn.symm
      _ = H := by rw [← pullMul, invR, pullUnit]

theorem inNormal (hh : Sub H) {h : G} (hH : H h) : normal H h := by
  unfold normal
  funext a
  apply propext
  constructor
  · intro ha
    have q := hh.prod (hh.inverse hH) (hh.prod ha hH)
    rw [cancelEndInv, ← assoc, invL, unitL] at q
    exact q
  · intro ha
    exact hh.prod (hh.prod hH ha) (hh.inverse hH)

theorem orbitIff (H : G → Prop) (x y : G) :
    orbit H x y ↔ pull H x = pull H y := by
  constructor
  · rintro ⟨n, hn, rfl⟩
    unfold normal at hn
    rw [pullMul, hn]
  · intro q
    refine ⟨y * x⁻¹, ?_, (cancelEndInv y x).symm⟩
    unfold normal
    rw [pullMul, ← q, ← pullMul, invR, pullUnit]

def orbits (H L : G → Prop) : Setoid {x // contributes H L x} where
  r x y := orbit H x.val y.val
  iseqv := by
    constructor
    · intro x
      exact (orbitIff H _ _).mpr rfl
    · intro x y h
      exact (orbitIff H _ _).mpr ((orbitIff H _ _).mp h).symm
    · intro x y z h k
      exact (orbitIff H _ _).mpr (((orbitIff H _ _).mp h).trans ((orbitIff H _ _).mp k))

def orbitMap (H L : G → Prop) : Quotient (orbits H L) → {K // eligible H L K} :=
  Quotient.lift (s := orbits H L)
    (fun x => ⟨pull H x.val, ⟨x.val, rfl⟩, x.property⟩)
    (fun x y q => Subtype.ext ((orbitIff H x.val y.val).mp q))

theorem orbitBijection (H L : G → Prop) :
    Function.Injective (orbitMap H L) ∧ Function.Surjective (orbitMap H L) := by
  constructor
  · intro u v
    refine Quotient.inductionOn₂ u v ?_
    intro x y e
    apply Quotient.sound
    exact (orbitIff H x.val y.val).mpr (congrArg Subtype.val e)
  · rintro ⟨K, ⟨x, rfl⟩, hx⟩
    exact ⟨Quotient.mk (orbits H L) ⟨x, hx⟩, rfl⟩

/-! The points of H ∖ G/L under consideration are represented by x with
    x L x⁻¹ ≤ H. On that part of G the right L-factor is absorbed on the left. -/

def sameDouble (H L : G → Prop) (x y : G) : Prop :=
  ∃ h l, H h ∧ L l ∧ y = h * x * l

theorem doubleCriterion (hh : Sub H) (hl : Sub L) {x y : G}
    (hx : contributes H L x) : sameDouble H L x y ↔ H (y * x⁻¹) := by
  constructor
  · rintro ⟨h, l, hH, lL, rfl⟩
    rw [assoc h, assoc h]
    exact hh.prod hH (hx l lL)
  · intro q
    exact ⟨y * x⁻¹, 1, q, hl.unit, by rw [unitR, cancelEndInv]⟩

theorem shift {n x : G} (hn : normal H n) (hx : contributes H L x) :
    contributes H L (n * x) := by
  unfold contributes
  unfold normal at hn
  rw [pullMul, hn]
  exact hx

theorem doubleStable (hh : Sub H) (hl : Sub L) {x y : G}
    (hx : contributes H L x) (hxy : sameDouble H L x y) : contributes H L y := by
  have t := shift (inNormal hh ((doubleCriterion hh hl hx).mp hxy)) hx
  rw [cancelEndInv] at t
  exact t

def leftClasses (hh : Sub H) (S : G → Prop) : Setoid {x // S x} where
  r x y := H (y.val * x.val⁻¹)
  iseqv := by
    constructor
    · intro x
      rw [invR]
      exact hh.unit
    · intro x y h
      have e := hh.inverse h
      rw [inverseMul, inverseInv] at e
      exact e
    · intro x y z h k
      have e := hh.prod k h
      rw [← assoc, cancelEndInv] at e
      exact e

theorem shiftedDiff (n x m y : G) :
    m * y * (n * x)⁻¹ = (m * n⁻¹) * (n * (y * x⁻¹) * n⁻¹) := by
  rw [inverseMul, ← assoc (m * n⁻¹), ← assoc (m * n⁻¹), cancelEndInv]
  simp only [assoc]

theorem shiftRespects (hh : Sub H) {n m x y : G} (hn : normal H n)
    (q : H (m * n⁻¹)) (r : H (y * x⁻¹)) : H (m * y * (n * x)⁻¹) := by
  rw [shiftedDiff]
  apply hh.prod q
  change pull H n (y * x⁻¹)
  unfold normal at hn
  rw [hn]
  exact r

def act (hh : Sub H) (L : G → Prop) :
    Quotient (leftClasses hh (normal H)) → Quotient (leftClasses hh (contributes H L)) →
    Quotient (leftClasses hh (contributes H L)) :=
  Quotient.lift₂ (s₁ := leftClasses hh (normal H)) (s₂ := leftClasses hh (contributes H L))
    (fun n x => Quotient.mk (leftClasses hh (contributes H L))
      ⟨n.val * x.val, shift n.property x.property⟩)
    (fun n _ _ _ q r => Quotient.sound (shiftRespects hh n.property q r))

theorem actUnit (hh : Sub H) (L : G → Prop)
    (u : Quotient (leftClasses hh (contributes H L))) :
    act hh L (Quotient.mk _ ⟨1, pullUnit H⟩) u = u := by
  refine Quotient.inductionOn u ?_
  intro x
  apply Quotient.sound
  change H (x.val * (1 * x.val)⁻¹)
  rw [unitL, invR]
  exact hh.unit

theorem actMul (hh : Sub H) (L : G → Prop) {n m : G} (hn : normal H n) (hm : normal H m)
    (u : Quotient (leftClasses hh (contributes H L))) :
    act hh L (Quotient.mk _ ⟨n * m, (normalSub H).prod hn hm⟩) u =
    act hh L (Quotient.mk _ ⟨n, hn⟩) (act hh L (Quotient.mk _ ⟨m, hm⟩) u) := by
  refine Quotient.inductionOn u ?_
  intro x
  apply Quotient.sound
  change H ((n * (m * x.val)) * (n * m * x.val)⁻¹)
  rw [assoc n m, invR]
  exact hh.unit

theorem actionFree (hh : Sub H) (L : G → Prop)
    (u : Quotient (leftClasses hh (contributes H L))) :
    Function.Injective (fun v => act hh L v u) := by
  refine Quotient.inductionOn u ?_
  intro x v w
  refine Quotient.inductionOn₂ v w ?_
  intro n m e
  have q : H (m.val * x.val * (n.val * x.val)⁻¹) := Quotient.exact e
  rw [inverseMul, ← assoc, cancelEnd] at q
  exact Quotient.sound q

/-! Labels on the actual H-orbits, with fibres exactly the N/H-orbits. -/

def label (hh : Sub H) (L : G → Prop) :
    Quotient (leftClasses hh (contributes H L)) → {K // eligible H L K} :=
  Quotient.lift (s := leftClasses hh (contributes H L))
    (fun x => ⟨pull H x.val, ⟨x.val, rfl⟩, x.property⟩)
    (fun x y q => Subtype.ext ((orbitIff H x.val y.val).mp
      ⟨y.val * x.val⁻¹, inNormal hh q, (cancelEndInv _ _).symm⟩))

theorem labelOnto (hh : Sub H) (L : G → Prop) : Function.Surjective (label hh L) := by
  rintro ⟨K, ⟨x, rfl⟩, hx⟩
  exact ⟨Quotient.mk (leftClasses hh (contributes H L)) ⟨x, hx⟩, rfl⟩

theorem labelFibres (hh : Sub H) (L : G → Prop)
    (u v : Quotient (leftClasses hh (contributes H L))) :
    label hh L u = label hh L v ↔ ∃ w, act hh L w u = v := by
  constructor
  · refine Quotient.inductionOn₂ u v ?_
    intro x y h
    obtain ⟨n, hn, e⟩ := (orbitIff H x.val y.val).mpr (congrArg Subtype.val h)
    refine ⟨Quotient.mk _ ⟨n, hn⟩, Quotient.sound ?_⟩
    change H (y.val * (n * x.val)⁻¹)
    rw [e, invR]
    exact hh.unit
  · rintro ⟨w, rfl⟩
    refine Quotient.inductionOn₂ w u ?_
    intro n x
    apply Subtype.ext
    exact (orbitIff H x.val (n.val * x.val)).mp ⟨n.val, n.property, rfl⟩

/-! A prime-order subgroup is a subgroup whose elements are enumerated
    without repetition by Fin p, p > 1 with no nontrivial positive divisor. -/

def primeOrder (L : G → Prop) : Prop := Sub L ∧
  ∃ p : Nat, 1 < p ∧ (∀ d : Nat, d ∣ p → d = 1 ∨ d = p) ∧
    ∃ f : Fin p → G, Function.Injective f ∧ ∀ a, L a ↔ ∃ i, f i = a

theorem primeNontrivial (h : primeOrder L) : ∃ a, L a ∧ a ≠ 1 := by
  obtain ⟨_, p, hp, _, f, inj, e⟩ := h
  let i : Fin p := ⟨0, Nat.zero_lt_of_lt hp⟩
  let j : Fin p := ⟨1, hp⟩
  by_cases hi : f i = 1
  · refine ⟨f j, (e _).mpr ⟨j, rfl⟩, fun hj => ?_⟩
    have bad : (0 : Nat) = 1 := congrArg Fin.val (inj (hi.trans hj.symm))
    exact Nat.zero_ne_one bad
  · exact ⟨f i, (e _).mpr ⟨i, rfl⟩, hi⟩

def primeSupply (G : Type u) [Group G] : Prop :=
  ∀ S : G → Prop, Sub S → (∃ a, S a ∧ a ≠ 1) →
    ∃ L : G → Prop, primeOrder L ∧ ∀ a, L a → S a

def ti (H : G → Prop) : Prop :=
  ∀ x y, pull H x ≠ pull H y → ∀ a, pull H x a → pull H y a → a = 1

theorem tiIffPrime (hh : Sub H) (supply : primeSupply G) :
    ti H ↔ ∀ L, primeOrder L → ∀ K J, eligible H L K → eligible H L J → K = J := by
  constructor
  · rintro ht L hl K J ⟨⟨x, rfl⟩, hx⟩ ⟨⟨y, rfl⟩, hy⟩
    obtain ⟨a, ha, ne⟩ := primeNontrivial hl
    exact Classical.byContradiction fun h => ne (ht x y h a (hx a ha) (hy a ha))
  · intro test x y different a hx hy
    apply Classical.byContradiction
    intro ne
    have sub : Sub (fun z => pull H x z ∧ pull H y z) :=
      ⟨⟨(pullSub hh x).unit, (pullSub hh y).unit⟩,
       fun h k => ⟨(pullSub hh x).prod h.1 k.1, (pullSub hh y).prod h.2 k.2⟩,
       fun h => ⟨(pullSub hh x).inverse h.1, (pullSub hh y).inverse h.2⟩⟩
    obtain ⟨L, hl, inc⟩ := supply _ sub ⟨a, ⟨hx, hy⟩, ne⟩
    exact different (test L hl _ _ ⟨⟨x, rfl⟩, fun b hb => (inc b hb).1⟩
      ⟨⟨y, rfl⟩, fun b hb => (inc b hb).2⟩)

theorem tiIffOneOrbit (hh : Sub H) (supply : primeSupply G) :
    ti H ↔ ∀ L, primeOrder L → ∀ u v, ∃ w, act hh L w u = v := by
  rw [tiIffPrime hh supply]
  constructor
  · intro test L hl u v
    exact (labelFibres hh L u v).mp (Subtype.ext (test L hl _ _
      (label hh L u).property (label hh L v).property))
  · intro test L hl K J hk hj
    obtain ⟨u, hu⟩ := labelOnto hh L ⟨K, hk⟩
    obtain ⟨v, hv⟩ := labelOnto hh L ⟨J, hj⟩
    have h := (labelFibres hh L u v).mpr (test L hl u v)
    rw [hu, hv] at h
    exact congrArg Subtype.val h

/-! Separate set-level obstruction. TP and TQ can be singleton fixed vertex
    sets at P and P' mapping to TL; AP, AQ and AL are the component sets.
    Only a chosen vertex at each of P and P' is needed (not uniqueness).
    The geometry and comparison maps are inputs, not asserted here. -/

theorem incompatibleRestrictions
    {TP TQ TL AP AQ AL : Type}
    (p : TP) (q : TQ) (i : TP → TL) (j : TQ → TL) (different : i p ≠ j q)
    (cp : TP → AP) (cq : TQ → AQ) (cl : TL → AL) (faithful : Function.Injective cl)
    (rp : AP → AL) (rq : AQ → AL)
    (np : ∀ u, rp (cp u) = cl (i u)) (nq : ∀ v, rq (cq v) = cl (j v))
    (sp : ∀ a b : AP, a = b) (sq : ∀ a b : AQ, a = b) :
    ¬ ∃ a b c, rp a = c ∧ rq b = c := by
  rintro ⟨a, b, c, hp, hq⟩
  apply different
  apply faithful
  rw [← np, ← nq, sp (cp p) a, sq (cq q) b, hp, hq]

end Incidence
#print axioms Incidence.inverseUnique
#print axioms Incidence.inverseMul
#print axioms Incidence.inverseInv
#print axioms Incidence.cancelEnd
#print axioms Incidence.cancelEndInv
#print axioms Incidence.pull
#print axioms Incidence.normal
#print axioms Incidence.contributes
#print axioms Incidence.eligible
#print axioms Incidence.orbit
#print axioms Incidence.pullUnit
#print axioms Incidence.pullMul
#print axioms Incidence.pullSub
#print axioms Incidence.normalSub
#print axioms Incidence.inNormal
#print axioms Incidence.orbitIff
#print axioms Incidence.orbits
#print axioms Incidence.orbitMap
#print axioms Incidence.orbitBijection
#print axioms Incidence.sameDouble
#print axioms Incidence.doubleCriterion
#print axioms Incidence.shift
#print axioms Incidence.doubleStable
#print axioms Incidence.leftClasses
#print axioms Incidence.shiftedDiff
#print axioms Incidence.shiftRespects
#print axioms Incidence.act
#print axioms Incidence.actUnit
#print axioms Incidence.actMul
#print axioms Incidence.actionFree
#print axioms Incidence.label
#print axioms Incidence.labelOnto
#print axioms Incidence.labelFibres
#print axioms Incidence.primeOrder
#print axioms Incidence.primeNontrivial
#print axioms Incidence.primeSupply
#print axioms Incidence.ti
#print axioms Incidence.tiIffPrime
#print axioms Incidence.tiIffOneOrbit
#print axioms Incidence.incompatibleRestrictions

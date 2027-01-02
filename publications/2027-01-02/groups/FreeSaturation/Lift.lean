import Std

/- One extra layer suffices. M, V, U model the free module modulo t^s,
   its reduction, and the module modulo t^(s+1). The assumptions below
   are elementary diagram identities; neither the group resolution nor
   the construction of these rings as Lean types is part of this file.
   We work at the level of pairs of representatives, including scalar
   compatibility, with explicit equivalence tests for the quotients. -/
namespace Lift

structure Op (K M : Type) [Zero M] [Sub M] (mul : K → M → M) where
  act : M → M
  zero : act 0 = 0
  sub : ∀ x y, act (x-y) = act x - act y
  scale : ∀ c x, act (mul c x) = mul c (act x)

structure Layers (K M V : Type) [Zero M] [Sub M] [Zero V] [Sub V] where
  eq : ∀ x y : M, x-y = 0 ↔ x = y
  veq : ∀ x y : V, x-y = 0 ↔ x = y
  undo : ∀ x y : M, x - (x - y) = y
  m : K → M → M
  v : K → V → V
  t : Op K M m
  pi : M → V
  soc : V → M
  socSub : ∀ z w, soc (z-w) = soc z - soc w
  pi0 : pi 0 = 0
  pisub : ∀ x y, pi (x-y) = pi x - pi y
  piscale : ∀ c x, pi (m c x) = v c (pi x)
  onto : ∀ z, ∃ x, pi x = z
  kerPi : ∀ x, pi x = 0 ↔ ∃ y, t.act y = x
  kerT : ∀ x, t.act x = 0 ↔ ∃ z, soc z = x
  inj : ∀ z w, soc z = soc w → z = w

variable {K M V U : Type} [Zero M] [Sub M] [Zero V] [Sub V]

/- A is incoming, B outgoing. -/
structure Row (d : Layers K M V) where
  A : Op K M d.m
  B : Op K M d.m
  a : Op K V d.v
  b : Op K V d.v
  commute : ∀ x, d.t.act (A.act x) = A.act (d.t.act x)
  ba : ∀ x, B.act (A.act x) = 0
  ab : ∀ x, A.act (B.act x) = 0
  pa : ∀ x, d.pi (A.act x) = a.act (d.pi x)
  pb : ∀ x, d.pi (B.act x) = b.act (d.pi x)
  bs : ∀ z, B.act (d.soc z) = d.soc (b.act z)

variable {d : Layers K M V} (R : Row d)

/- q reduces U to M; j multiplies by t into U. The product hypothesis
   is the lifted identity B' A' = t^s K modulo t^(s+1). -/
structure Extension (U : Type) where
  q : U → M
  j : M → U
  A' : U → U
  B' : U → U
  obs : V → V
  onto : ∀ x, ∃ u, q u = x
  inj : ∀ x y, j x = j y → x = y
  reduce : ∀ x, q (j x) = d.t.act x
  exactJ : ∀ u, d.pi (q u) = 0 → ∃ x, j x = u
  qa : ∀ u, q (A' u) = R.A.act (q u)
  bj : ∀ x, B' (j x) = j (R.B.act x)
  product : ∀ u, B' (A' u) = j (d.soc (obs (d.pi (q u))))

def Pair (x y : M) : Prop := R.B.act x = 0 ∧ d.t.act x = R.A.act y

def W (z : V) : Prop := ∃ y, R.A.act y = 0 ∧ d.pi y = z

def Null (x : M) : Prop :=
  ∃ y, d.t.act (x - R.A.act y) = 0 ∧ R.B.act (x - R.A.act y) = 0

def Allowed (E : Extension R U) (z : V) : Prop :=
  R.a.act z = 0 ∧ ∃ w, R.b.act w = E.obs z

theorem subZero (D : Layers K M V) (x : M) : x - 0 = x :=
  (congrArg (fun v => x - v) ((D.eq x x).mpr rfl).symm).trans (D.undo x x)

theorem lower (x : M) : d.pi (d.t.act x) = 0 :=
  (d.kerPi _).mpr ⟨x,rfl⟩

theorem pairZero : Pair R 0 0 :=
  ⟨R.B.zero,d.t.zero.trans R.A.zero.symm⟩

theorem pairSub {x y u v : M} (h : Pair R x y) (g : Pair R u v) :
    Pair R (x-u) (y-v) := by
  constructor
  · rw [R.B.sub, h.1, g.1, d.eq]
  · rw [d.t.sub, h.2, g.2, R.A.sub]

theorem pairScale {x y : M} (h : Pair R x y) (c : K) (hz : d.m c 0 = 0) :
    Pair R (d.m c x) (d.m c y) ∧ d.pi (d.m c y) = d.v c (d.pi y) := by
  refine ⟨⟨?_,?_⟩,d.piscale c y⟩
  · rw [R.B.scale,h.1,hz]
  · rw [d.t.scale,h.2,R.A.scale]

theorem pairBoundary (w : M) : Pair R (R.A.act w) (d.t.act w) :=
  ⟨R.ba w,R.commute w⟩

theorem kerIff {x y : M} (h : Pair R x y) :
    Null R x ↔ W R (d.pi y) := by
  constructor
  · rintro ⟨w, hw, _⟩
    refine ⟨y - d.t.act w, ?_, ?_⟩
    · rw [d.t.sub,h.2,R.commute,← R.A.sub] at hw
      exact hw
    · rw [d.pisub,lower,← d.pi0,← d.pisub]
      rw [subZero d]
  · rintro ⟨z,hz,hzy⟩
    obtain ⟨w,hw⟩ := (d.kerPi (y-z)).mp (by rw [d.pisub,hzy,d.veq])
    refine ⟨w,?_,?_⟩
    · rw [d.t.sub,h.2,R.commute,hw,← R.A.sub,d.undo,hz]
    · rw [R.B.sub,h.1,R.ba,d.eq]

/- Equal defect classes iff equal classes modulo W. In particular
   the choice of a witness of t x = A y cannot change the result. -/
theorem classIff {x y u v : M} (h : Pair R x y) (g : Pair R u v) :
    Null R (x-u) ↔ W R (d.pi y - d.pi v) := by
  rw [← d.pisub]
  exact kerIff R (pairSub R h g)

theorem canonical (E : Extension R U) (y : M) (hy : R.a.act (d.pi y) = 0) :
    ∃ x, d.t.act x = R.A.act y ∧ R.B.act x = d.soc (E.obs (d.pi y)) := by
  obtain ⟨u,hu⟩ := E.onto y
  obtain ⟨x,hx⟩ := E.exactJ (E.A' u) (by rw [E.qa,hu,R.pa,hy])
  refine ⟨x,?_,E.inj _ _ ?_⟩
  · rw [← E.reduce,hx,E.qa,hu]
  · rw [← E.bj,hx,E.product,hu]

theorem solveIff (E : Extension R U) (y : M) :
    (∃ x, Pair R x y) ↔ Allowed R E (d.pi y) := by
  constructor
  · rintro ⟨x,h⟩
    have hy : R.a.act (d.pi y) = 0 := by rw [← R.pa,← h.2,lower]
    obtain ⟨c,hc,hb⟩ := canonical R E y hy
    obtain ⟨z,hz⟩ := (d.kerT (c-x)).mp (by rw [d.t.sub,hc,h.2,d.eq])
    refine ⟨hy,z,d.inj _ _ ?_⟩
    rw [← R.bs,hz,R.B.sub,hb,h.1]
    exact subZero d _
  · rintro ⟨hy,z,hz⟩
    obtain ⟨c,hc,hb⟩ := canonical R E y hy
    have ht := (d.kerT (d.soc z)).mpr ⟨z,rfl⟩
    refine ⟨c - d.soc z, ?_, ?_⟩
    · rw [R.B.sub,hb,R.bs,hz,d.eq]
    · rw [d.t.sub,hc,ht]
      exact subZero d _

theorem rangeIff (E : Extension R U) (z : V) :
    Allowed R E z ↔ ∃ x y, Pair R x y ∧ d.pi y = z := by
  constructor
  · intro h
    obtain ⟨y,rfl⟩ := d.onto z
    obtain ⟨x,hx⟩ := (solveIff R E y).mpr h
    exact ⟨x,y,hx,rfl⟩
  · rintro ⟨x,y,h,rfl⟩
    exact (solveIff R E y).mp ⟨x,h⟩

theorem wAllowed (E : Extension R U) {z : V} (h : W R z) : Allowed R E z := by
  obtain ⟨y,hy,rfl⟩ := h
  exact (solveIff R E y).mp ⟨0,R.B.zero,d.t.zero.trans hy.symm⟩

theorem imageW (w : V) : W R (R.b.act w) := by
  obtain ⟨x,rfl⟩ := d.onto w
  exact ⟨R.B.act x,R.ab x,R.pb x⟩

theorem independent {U' : Type} (E : Extension R U) (F : Extension R U') (z : V) :
    Allowed R E z ↔ Allowed R F z := by
  rw [rangeIff R E,rangeIff R F]

/- The actual obstruction values agree modulo im b, not only their kernels. -/
theorem sameObstruction {U' : Type} (E : Extension R U) (F : Extension R U')
    (z : V) (hz : R.a.act z = 0) : ∃ w, R.b.act w = E.obs z - F.obs z := by
  obtain ⟨y,rfl⟩ := d.onto z
  obtain ⟨x,hx,hb⟩ := canonical R E y hz
  obtain ⟨u,hu,hc⟩ := canonical R F y hz
  obtain ⟨w,hw⟩ := (d.kerT (x-u)).mp (by rw [d.t.sub,hx,hu,d.eq])
  refine ⟨w, d.inj _ _ ?_⟩
  rw [← R.bs,hw,R.B.sub,hb,hc,d.socSub]

/- The odd row R and the even row S have reversed differentials.
   L stands for N^(r-2), l for its reduction. -/
structure Turn (S : Row d) where
  L : Op K M d.m
  l : Op K V d.v
  piL : ∀ x, d.pi (L.act x) = l.act (d.pi x)
  tL : ∀ x, d.t.act (L.act x) = L.act (d.t.act x)
  forward : ∀ x, L.act (R.A.act x) = R.B.act x
  back : ∀ x, R.A.act (L.act x) = R.B.act x
  reverseA : ∀ x, S.A.act x = R.B.act x
  reverseB : ∀ x, S.B.act x = R.A.act x

variable {R} {S : Row d} (P : Turn R S)

theorem forwardPair {x y : M} (h : Pair R x y) : Pair S (P.L.act x) y := by
  constructor
  · rw [P.reverseB,P.back,h.1]
  · rw [P.tL,h.2,P.forward,P.reverseA]

theorem backwardPair {x y : M} (h : Pair S x y) : Pair R x (P.L.act y) := by
  constructor
  · have hx := h.1
    rw [P.reverseB] at hx
    rw [← P.forward,hx,P.L.zero]
  · rw [h.2,P.reverseA,P.back]

include P in
theorem forwardW {z : V} (h : W R z) : W S z := by
  obtain ⟨y,hy,rfl⟩ := h
  exact ⟨y,by rw [P.reverseA,← P.forward,hy,P.L.zero],rfl⟩

theorem backwardW {z : V} (h : W S z) : W R (P.l.act z) := by
  obtain ⟨y,hy,rfl⟩ := h
  exact ⟨P.L.act y,by rw [P.back,← P.reverseA,hy],P.piL y⟩

include P in
theorem forwardAllowed {U' : Type} (E : Extension R U) (F : Extension S U')
    {z : V} (h : Allowed R E z) : Allowed S F z := by
  obtain ⟨x,y,hp,rfl⟩ := (rangeIff R E z).mp h
  exact (rangeIff S F _).mpr ⟨_,y,forwardPair P hp,rfl⟩

theorem backwardAllowed {U' : Type} (E : Extension R U) (F : Extension S U')
    {z : V} (h : Allowed S F z) : Allowed R E (P.l.act z) := by
  obtain ⟨x,y,hp,rfl⟩ := (rangeIff S F z).mp h
  exact (rangeIff R E _).mpr ⟨x,_,backwardPair P hp,P.piL y⟩

/- Equal input classes give equal output classes. -/
theorem forwardWellDefined {x y u v : M} (h : Pair R x y) (g : Pair R u v)
    (he : Null R (x-u)) : Null S (P.L.act x - P.L.act u) :=
  (classIff S (forwardPair P h) (forwardPair P g)).mpr
    (forwardW P ((classIff R h g).mp he))

include P in
theorem backwardWellDefined {x y u v : M} (h : Pair S x y) (g : Pair S u v)
    (he : Null S (x-u)) : Null R (x-u) := by
  apply (classIff R (backwardPair P h) (backwardPair P g)).mpr
  rw [P.piL,P.piL,← P.l.sub]
  exact backwardW P ((classIff S h g).mp he)

end Lift

#print axioms Lift.Pair
#print axioms Lift.W
#print axioms Lift.Null
#print axioms Lift.Allowed
#print axioms Lift.subZero
#print axioms Lift.lower
#print axioms Lift.pairZero
#print axioms Lift.pairSub
#print axioms Lift.pairScale
#print axioms Lift.pairBoundary
#print axioms Lift.kerIff
#print axioms Lift.classIff
#print axioms Lift.canonical
#print axioms Lift.solveIff
#print axioms Lift.rangeIff
#print axioms Lift.wAllowed
#print axioms Lift.imageW
#print axioms Lift.independent
#print axioms Lift.sameObstruction
#print axioms Lift.forwardPair
#print axioms Lift.backwardPair
#print axioms Lift.forwardW
#print axioms Lift.backwardW
#print axioms Lift.forwardAllowed
#print axioms Lift.backwardAllowed
#print axioms Lift.forwardWellDefined
#print axioms Lift.backwardWellDefined

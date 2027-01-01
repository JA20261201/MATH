import Std

namespace SquareTest

-- Only the operations relevant to graph closure are used below.
-- In the geometric application K = Q_p, and V is the rational Tate module.
structure SpaceOps (K V : Type) where
  zero : V
  add : V → V → V
  smul : K → V → V
  add_zero_zero : add zero zero = zero
  smul_zero : ∀ a, smul a zero = zero

def Linear (ops : SpaceOps K V) (u : V → V) : Prop :=
  u ops.zero = ops.zero ∧
  (∀ x y, u (ops.add x y) = ops.add (u x) (u y)) ∧
  (∀ a x, u (ops.smul a x) = ops.smul a (u x))

-- A group action is represented by its actual operators, not by a formal label.
abbrev Operators (V : Type) := (V → V) → Prop

def Commutes (A : Operators V) (u : V → V) : Prop :=
  ∀ a, A a → ∀ x, a (u x) = u (a x)

def CommEqual (ops : SpaceOps K V) (N H : Operators V) : Prop :=
  ∀ u, Linear ops u → (Commutes N u ↔ Commutes H u)

def Graph (u : V → V) (z : V × V) : Prop := z.2 = u z.1

def PairStable (A : Operators V) (P : V × V → Prop) : Prop :=
  ∀ a, A a → ∀ z, P z → P (a z.1, a z.2)

-- No linearity, finite-dimensionality, invertibility or group axioms
-- are needed for the graph/commuting equivalence.
theorem graph_stable_iff_commutes (A : Operators V) (u : V → V) :
    PairStable A (Graph u) ↔ Commutes A u := by
  constructor
  · intro h a ha x
    exact h a ha (x, u x) rfl
  · intro h a ha z hz
    change z.2 = u z.1 at hz
    change a z.2 = u (a z.1)
    rw [hz]
    exact h a ha z.1

def act (a : V → V) (v : Fin m → V) : Fin m → V := fun i => a (v i)

def Stable (A : Operators V) (P : (Fin m → V) → Prop) : Prop :=
  ∀ a, A a → ∀ v, P v → P (act a v)

def planeZero (ops : SpaceOps K V) : Fin m → V := fun _ => ops.zero

def planeAdd (ops : SpaceOps K V) (v w : Fin m → V) :
    Fin m → V := fun i => ops.add (v i) (w i)

def planeSmul (ops : SpaceOps K V) (a : K) (v : Fin m → V) :
    Fin m → V := fun i => ops.smul a (v i)

def IsPlane (ops : SpaceOps K V) (P : (Fin m → V) → Prop) : Prop :=
  P (planeZero ops) ∧
  (∀ v w, P v → P w → P (planeAdd ops v w)) ∧
  (∀ a v, P v → P (planeSmul ops a v))

def PlaneDescent (ops : SpaceOps K V) (N H : Operators V) (m : Nat) : Prop :=
  ∀ P : (Fin m → V) → Prop, IsPlane ops P → Stable N P → Stable H P

def zeroFin (hm : 2 ≤ m) : Fin m := ⟨0, by omega⟩
def oneFin (hm : 2 ≤ m) : Fin m := ⟨1, by omega⟩

theorem zero_ne_one (hm : 2 ≤ m) : zeroFin hm ≠ oneFin hm := by
  intro h
  have hh := congrArg Fin.val h
  simp [zeroFin, oneFin] at hh

-- The graph is supported in the first two coordinates of any power m ≥ 2.
def GraphInPower (ops : SpaceOps K V) (hm : 2 ≤ m) (u : V → V)
    (v : Fin m → V) : Prop :=
  v (oneFin hm) = u (v (zeroFin hm)) ∧
  ∀ i, i ≠ zeroFin hm → i ≠ oneFin hm → v i = ops.zero

theorem graph_is_plane (ops : SpaceOps K V) (hm : 2 ≤ m) (u : V → V)
    (hu : Linear ops u) : IsPlane ops (GraphInPower ops hm u) := by
  refine ⟨?_, ?_, ?_⟩
  · exact ⟨hu.1.symm, fun _ _ _ => rfl⟩
  · intro v w hv hw
    constructor
    · change ops.add (v (oneFin hm)) (w (oneFin hm)) =
        u (ops.add (v (zeroFin hm)) (w (zeroFin hm)))
      rw [hv.1, hw.1, hu.2.1]
    · intro i hi hj
      change ops.add (v i) (w i) = ops.zero
      rw [hv.2 i hi hj, hw.2 i hi hj, ops.add_zero_zero]
  · intro a v hv
    constructor
    · change ops.smul a (v (oneFin hm)) = u (ops.smul a (v (zeroFin hm)))
      rw [hv.1, hu.2.2]
    · intro i hi hj
      change ops.smul a (v i) = ops.zero
      rw [hv.2 i hi hj, ops.smul_zero]

def graphVector (ops : SpaceOps K V) (hm : 2 ≤ m) (u : V → V) (x : V) :
    Fin m → V :=
  fun i => if i = zeroFin hm then x else if i = oneFin hm then u x else ops.zero

theorem graphVector_zero (ops : SpaceOps K V) (hm : 2 ≤ m) (u : V → V) (x : V) :
    graphVector ops hm u x (zeroFin hm) = x := by simp [graphVector]

theorem graphVector_one (ops : SpaceOps K V) (hm : 2 ≤ m) (u : V → V) (x : V) :
    graphVector ops hm u x (oneFin hm) = u x := by
  simp [graphVector, (zero_ne_one hm).symm]

theorem graphVector_mem (ops : SpaceOps K V) (hm : 2 ≤ m) (u : V → V) (x : V) :
    GraphInPower ops hm u (graphVector ops hm u x) := by
  constructor
  · rw [graphVector_zero, graphVector_one]
  · intro i hi hj
    simp [graphVector, hi, hj]

-- Actual diagonal action; the zero coordinates require operators fixing zero.
theorem graph_power_stable_iff_commutes (ops : SpaceOps K V) (A : Operators V)
    (ha : ∀ a, A a → a ops.zero = ops.zero) (hm : 2 ≤ m) (u : V → V) :
    Stable A (GraphInPower ops hm u) ↔ Commutes A u := by
  constructor
  · intro h a haja x
    have hs := (h a haja _ (graphVector_mem ops hm u x)).1
    change a (graphVector ops hm u x (oneFin hm)) =
      u (a (graphVector ops hm u x (zeroFin hm))) at hs
    rwa [graphVector_zero, graphVector_one] at hs
  · intro h a haja v hv
    constructor
    · change a (v (oneFin hm)) = u (a (v (zeroFin hm)))
      rw [hv.1]
      exact h a haja _
    · intro i hi hj
      change a (v i) = ops.zero
      rw [hv.2 i hi hj]
      exact ha a haja

-- Main geometric graph argument: descent in a single fixed power
-- forces equality of the rational linear commutants.
theorem descent_forces_commutant (ops : SpaceOps K V) (N H : Operators V)
    (hsub : ∀ a, N a → H a) (hzeroN : ∀ a, N a → a ops.zero = ops.zero)
    (hzeroH : ∀ a, H a → a ops.zero = ops.zero)
    (hm : 2 ≤ m) (hd : PlaneDescent ops N H m) :
    CommEqual ops N H := by
  intro u hu
  constructor
  · intro hn
    have hP : Stable N (GraphInPower ops hm u) :=
      (graph_power_stable_iff_commutes ops N hzeroN hm u).2 hn
    have hQ := hd _ (graph_is_plane ops hm u hu) hP
    exact (graph_power_stable_iff_commutes ops H hzeroH hm u).1 hQ
  · intro hh a ha x
    exact hh a (hsub a ha) x

def Generation (N H : Operators V) : Prop := ∀ a, H a ↔ N a

theorem generation_implies_descent (ops : SpaceOps K V) (N H : Operators V)
    (hg : Generation N H) (m : Nat) : PlaneDescent ops N H m := by
  intro P _ hn a ha v hv
  exact hn a ((hg a).1 ha) v hv

theorem generation_implies_commutant (ops : SpaceOps K V) (N H : Operators V)
    (hg : Generation N H) : CommEqual ops N H := by
  intro u _
  exact ⟨fun hn a ha x => hn a ((hg a).1 ha) x,
    fun hh a ha x => hh a ((hg a).2 ha) x⟩

-- Explicit structural inputs from the paper:
-- when H/N is not trivial, either there is an omitted derived factor,
-- or the quotient is a nontrivial torus admitting a character.
-- The Lie-ideal argument gives a rational commutant witness in the first
-- case; the actual zero-Hodge-profile finite-character argument excludes
-- the second.  Neither input is established by this elementary file.
theorem commutant_forces_generation
    (ops : SpaceOps K V) (N H : Operators V)
    (OmittedDerived NontrivialTorusCharacter : Prop)
    (hdecomp : ¬ Generation N H → OmittedDerived ∨ NontrivialTorusCharacter)
    (hwitness : OmittedDerived →
      ∃ u, Linear ops u ∧ Commutes N u ∧ ¬ Commutes H u)
    (hcharacter : ¬ NontrivialTorusCharacter)
    (hc : CommEqual ops N H) : Generation N H := by
  classical
  apply Classical.byContradiction
  intro ng
  rcases hdecomp ng with hd | ht
  · obtain ⟨u, hu, hnu, hnhu⟩ := hwitness hd
    exact hnhu ((hc u hu).1 hnu)
  · exact hcharacter ht

-- Explicit external geometric bridge: separate directions of the
-- fixed-prime rational-plane criterion (including the actual cocharacters'
-- coefficient descent and their diagonal identification on all powers).
-- Finite-level height finiteness, compactness and arithmetic descent are
-- not proved by this elementary file.
theorem square_criterion
    (ops : SpaceOps K V) (N H : Operators V) (Northcott : Nat → Prop)
    (hsub : ∀ a, N a → H a)
    (hzeroN : ∀ a, N a → a ops.zero = ops.zero)
    (hzeroH : ∀ a, H a → a ops.zero = ops.zero)
    (heightToPlane : ∀ m, 1 ≤ m → Northcott m → PlaneDescent ops N H m)
    (planeToHeight : ∀ m, 1 ≤ m → PlaneDescent ops N H m → Northcott m)
    (OmittedDerived NontrivialTorusCharacter : Prop)
    (hdecomp : ¬ Generation N H → OmittedDerived ∨ NontrivialTorusCharacter)
    (hwitness : OmittedDerived →
      ∃ u, Linear ops u ∧ Commutes N u ∧ ¬ Commutes H u)
    (hcharacter : ¬ NontrivialTorusCharacter) :
    (Generation N H ↔ CommEqual ops N H) ∧
    (Generation N H ↔ Northcott 2) ∧
    (Generation N H ↔ ∀ m, 1 ≤ m → Northcott m) ∧
    (∀ m, 2 ≤ m → (Northcott m ↔ Northcott 2)) := by
  have hgc : Generation N H ↔ CommEqual ops N H :=
    ⟨generation_implies_commutant ops N H,
      commutant_forces_generation ops N H OmittedDerived
        NontrivialTorusCharacter hdecomp hwitness hcharacter⟩
  have hgall : Generation N H → ∀ m, 1 ≤ m → Northcott m := by
    intro hg m hm
    exact planeToHeight m hm (generation_implies_descent ops N H hg m)
  have hmgen : ∀ m, 2 ≤ m → Northcott m → Generation N H := by
    intro m hm hheight
    have hd := heightToPlane m (by omega) hheight
    exact hgc.2 (descent_forces_commutant ops N H hsub hzeroN hzeroH hm hd)
  exact ⟨hgc, ⟨fun hg => hgall hg 2 (by decide), hmgen 2 (by decide)⟩,
    ⟨hgall, fun ha => hmgen 2 (by decide) (ha 2 (by decide))⟩,
    fun m hm => ⟨fun h => hgall (hmgen m hm h) 2 (by decide),
      fun h => hgall (hmgen 2 (by decide) h) m (by omega)⟩⟩

#print axioms graph_stable_iff_commutes
#print axioms graph_is_plane
#print axioms graph_power_stable_iff_commutes
#print axioms descent_forces_commutant
#print axioms generation_implies_descent
#print axioms generation_implies_commutant
#print axioms commutant_forces_generation
#print axioms square_criterion

end SquareTest

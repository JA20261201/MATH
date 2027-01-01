import Std

/-!
A quotient-level certificate for the common-facet compatibility criterion.

External geometric inputs: each actual one-sided witness has projection equal to a
positive multiple of an incident anchor plus a mass-zero vector supported on the
incident facets; for each incident facet and each side there is an actual
representative projecting to the same positive multiple of its coordinate vector.
These selected representatives for a fixed facet are linked by erased relations.

No inference from equal projections to equality of quotient classes is used.
The erased relations are abstract; the existence of the geometric witnesses and
the verification of these relations in a Picard group are not formalized here.
-/

namespace ProjectionWitness

abbrev Vec (n : Nat) := Fin n → Int

def Supported {n : Nat} (J : Fin n → Prop) (v : Vec n) : Prop :=
  ∀ j, v j ≠ 0 → J j

def unit {n : Nat} (a : Fin n) : Vec n :=
  fun j => if j = a then 1 else 0

def mass : (n : Nat) → Vec n → Int
  | 0, _ => 0
  | n + 1, v => v 0 + mass n (fun j => v j.succ)

theorem mass_zero (n : Nat) : mass n (fun _ => 0) = 0 := by
  induction n with
  | zero => rfl
  | succ n ih => simp [mass, ih]

theorem mass_add (n : Nat) (v w : Vec n) :
    mass n (fun j => v j + w j) = mass n v + mass n w := by
  induction n with
  | zero => simp [mass]
  | succ n ih =>
      simp only [mass]
      rw [ih (fun j => v j.succ) (fun j => w j.succ)]
      omega

theorem mass_smul (n : Nat) (m : Int) (v : Vec n) :
    mass n (fun j => m * v j) = m * mass n v := by
  induction n with
  | zero => simp [mass]
  | succ n ih =>
      simp only [mass]
      rw [ih (fun j => v j.succ), Int.mul_add]

theorem mass_unit {n : Nat} (a : Fin n) : mass n (unit a) = 1 := by
  induction n with
  | zero => exact Fin.elim0 a
  | succ n ih =>
      refine Fin.cases ?_ (fun b => ?_) a
      · have hz : (fun j : Fin n => unit (0 : Fin (n+1)) j.succ) = fun _ => 0 := by
          funext j
          simp [unit, Fin.succ_ne_zero]
        change unit (0 : Fin (n+1)) 0 + mass n (fun j => unit (0 : Fin (n+1)) j.succ) = 1
        rw [hz, mass_zero]
        simp [unit]
      · have hb : (fun j : Fin n => unit b.succ j.succ) = unit b := by
          funext j
          simp [unit]
        change unit b.succ 0 + mass n (fun j => unit b.succ j.succ) = 1
        rw [hb, ih b]
        simp [unit, Ne.symm (Fin.succ_ne_zero b)]

theorem unit_supported {n : Nat} {J : Fin n → Prop} {a : Fin n}
    (ha : J a) : Supported J (unit a) := by
  intro j hj
  by_cases h : j = a
  · simpa [h] using ha
  · simp [unit, h] at hj

/-- A positive total mass supported on incident facets, given in anchor form. -/
def Shape {n : Nat} (J : Fin n → Prop) (v : Vec n) : Prop :=
  ∃ a : Fin n, J a ∧
    ∃ m : Int, 0 < m ∧
      ∃ w : Vec n, Supported J w ∧ mass n w = 0 ∧
        v = fun j => m * unit a j + w j

theorem shape_support_mass {n : Nat} {J : Fin n → Prop} {v : Vec n}
    (h : Shape J v) : Supported J v ∧ 0 < mass n v := by
  rcases h with ⟨a, ha, m, hm, w, hw, hz, rfl⟩
  constructor
  · intro j hj
    by_cases hja : j = a
    · simpa [hja] using ha
    · apply hw j
      simpa [unit, hja] using hj
  · rw [mass_add n (fun j => m * unit a j) w, mass_smul n m (unit a), mass_unit, hz]
    simpa using hm

theorem unit_multiple_shape {n : Nat} {J : Fin n → Prop} {a : Fin n}
    {m : Int} (ha : J a) (hm : 0 < m) :
    Shape J (fun j => m * unit a j) := by
  refine ⟨a, ha, m, hm, (fun _ => 0), ?_, mass_zero n, ?_⟩
  · intro j hj
    exact False.elim (hj rfl)
  · funext j
    simp

theorem nonzero_coordinate {n : Nat} {v : Vec n} (h : 0 < mass n v) :
    ∃ j, v j ≠ 0 := by
  classical
  by_cases hex : ∃ j, v j ≠ 0
  · exact hex
  · have hz : ∀ j, v j = 0 := by
      intro j
      by_cases hj : v j = 0
      · exact hj
      · exact False.elim (hex ⟨j, hj⟩)
    have he : v = (fun _ => 0) := funext hz
    rw [he, mass_zero] at h
    omega

/-- The relation closure is explicit: equalities, erased edges, reversals and
finite concatenation. Distinct representatives may have equal projections
without being linked by such a chain. -/
inductive Chain {R : Type} (rel : R → R → Prop) : R → R → Prop
  | refl (x : R) : Chain rel x x
  | edge {x y : R} : rel x y → Chain rel x y
  | symm {x y : R} : Chain rel x y → Chain rel y x
  | trans {x y z : R} : Chain rel x y → Chain rel y z → Chain rel x z

theorem chain_quot_eq {R : Type} {rel : R → R → Prop} {x y : R}
    (h : Chain rel x y) : Quot.mk rel x = Quot.mk rel y := by
  induction h with
  | refl x => rfl
  | edge h => exact Quot.sound h
  | symm h ih => exact ih.symm
  | trans hxy hyz ihxy ihyz => exact ihxy.trans ihyz

/-- Representatives and their actual one-sided witness predicates. Selected
representatives depend on a proof of incidence; arbitrary representatives need
not be selected and need not have the same quotient class for equal projection.
Bool indexes the two sides; the result works for any finite list of requests. -/
structure System (n : Nat) (Label Rep : Type) where
  rel : Rep → Rep → Prop
  projection : Rep → Vec n
  erased : ∀ x y, rel x y → projection x = projection y
  incident : Label → Fin n → Prop
  witness : Label → Bool → Rep → Prop
  projectionShape : ∀ l side x, witness l side x → Shape (incident l) (projection x)
  scale : Int
  scalePositive : 0 < scale
  chosen : (l : Label) → (side : Bool) → (f : Fin n) → incident l f → Rep
  chosenWitness : ∀ l side f (h : incident l f),
    witness l side (chosen l side f h)
  chosenProjection : ∀ l side f (h : incident l f),
    projection (chosen l side f h) = fun j => scale * unit f j
  chosenChain : ∀ l side l' side' f (h : incident l f) (h' : incident l' f),
    Chain rel (chosen l side f h) (chosen l' side' f h')

namespace System

variable {n : Nat} {Label Rep : Type} (P : System n Label Rep)

/-- The projection on representatives genuinely factors through the quotient:
edge invariance is the only assumption used for the factorization. -/
def project : Quot P.rel → Vec n :=
  Quot.lift P.projection P.erased

theorem project_mk (x : Rep) : P.project (Quot.mk P.rel x) = P.projection x := rfl

theorem chosen_project (l : Label) (side : Bool) (f : Fin n) (h : P.incident l f) :
    P.project (Quot.mk P.rel (P.chosen l side f h)) =
      fun j => P.scale * unit f j := by
  rw [P.project_mk, P.chosenProjection]

theorem chosen_class_eq (l l' : Label) (side side' : Bool) (f : Fin n)
    (h : P.incident l f) (h' : P.incident l' f) :
    Quot.mk P.rel (P.chosen l side f h) =
      Quot.mk P.rel (P.chosen l' side' f h') :=
  chain_quot_eq (P.chosenChain l side l' side' f h h')

/-- Every requested side must have an actual representative of one common
quotient class. The representatives for different requests may differ. -/
def Common (requests : List (Label × Bool)) : Prop :=
  ∃ c : Quot P.rel, ∀ l side, (l, side) ∈ requests →
    ∃ x, P.witness l side x ∧ Quot.mk P.rel x = c

def CommonFacet (requests : List (Label × Bool)) : Prop :=
  ∃ f : Fin n, ∀ l side, (l, side) ∈ requests → P.incident l f

theorem witness_project_support_mass {l : Label} {side : Bool}
    {c : Quot P.rel} {x : Rep}
    (hw : P.witness l side x) (hx : Quot.mk P.rel x = c) :
    Supported (P.incident l) (P.project c) ∧ 0 < mass n (P.project c) := by
  rw [← hx, P.project_mk]
  exact shape_support_mass (P.projectionShape l side x hw)

/-- Necessity uses a nonzero coordinate of the common projected class, not
an assertion that any one selected representative works for every request. -/
theorem common_cons_facet (first : Label × Bool) (rest : List (Label × Bool)) :
    P.Common (first :: rest) → P.CommonFacet (first :: rest) := by
  rintro ⟨c, hc⟩
  obtain ⟨x, hw, hx⟩ := hc first.1 first.2 (by simp)
  have hpos := (P.witness_project_support_mass hw hx).2
  obtain ⟨f, hf⟩ := nonzero_coordinate hpos
  refine ⟨f, ?_⟩
  intro l side hm
  obtain ⟨y, wy, hy⟩ := hc l side hm
  exact (P.witness_project_support_mass wy hy).1 f hf

/-- Stronger sufficiency: the common class can have the prescribed projection
scale * e_f, and every requested side has an actual witness of that class.
The proof of agreement uses the erased-relation chain, not projection equality. -/
theorem facet_cons_lift (first : Label × Bool) (rest : List (Label × Bool))
    (f : Fin n) (hf : ∀ l side, (l, side) ∈ first :: rest → P.incident l f) :
    ∃ c : Quot P.rel, P.project c = (fun j => P.scale * unit f j) ∧
      ∀ l side, (l, side) ∈ first :: rest →
        ∃ x, P.witness l side x ∧ Quot.mk P.rel x = c := by
  have hfirst : P.incident first.1 f := hf first.1 first.2 (by simp)
  refine ⟨Quot.mk P.rel (P.chosen first.1 first.2 f hfirst),
    P.chosen_project first.1 first.2 f hfirst, ?_⟩
  intro l side hm
  have h : P.incident l f := hf l side hm
  exact ⟨P.chosen l side f h, P.chosenWitness l side f h,
    P.chosen_class_eq l first.1 side first.2 f h hfirst⟩

theorem common_cons_iff (first : Label × Bool) (rest : List (Label × Bool)) :
    P.Common (first :: rest) ↔ P.CommonFacet (first :: rest) := by
  constructor
  · exact P.common_cons_facet first rest
  · rintro ⟨f, hf⟩
    obtain ⟨c, _, hc⟩ := P.facet_cons_lift first rest f hf
    exact ⟨c, hc⟩

/-- Exact arbitrary-list statement including the empty list. For the empty
list the two sides are vacuous except for existence of a class and a facet;
the assumptions ensure both. No such assumptions are needed for a cons list. -/
theorem common_iff (requests : List (Label × Bool))
    (hn : 0 < n) (hr : Nonempty Rep) :
    P.Common requests ↔ P.CommonFacet requests := by
  cases requests with
  | nil =>
      constructor
      · intro _
        exact ⟨⟨0, hn⟩, by simp⟩
      · intro _
        obtain ⟨x⟩ := hr
        exact ⟨Quot.mk P.rel x, by simp⟩
  | cons first rest => exact P.common_cons_iff first rest

/-- An ordinary label with empty incidence has no witness under the positive
shape hypothesis. This is an abstract boundary case, NOT the geometric ghost
with two opposite nonzero rays, treated separately below. -/
theorem ghost_no_witness {l : Label}
    (ghost : ∀ f, ¬ P.incident l f) (side : Bool) (x : Rep) :
    ¬ P.witness l side x := by
  intro h
  obtain ⟨a, ha, _⟩ := P.projectionShape l side x h
  exact ghost a ha

theorem ghost_no_common {l : Label} (ghost : ∀ f, ¬ P.incident l f)
    (requests : List (Label × Bool)) (side : Bool) (hm : (l, side) ∈ requests) :
    ¬ P.Common requests := by
  rintro ⟨c, hc⟩
  obtain ⟨x, hx, _⟩ := hc l side hm
  exact P.ghost_no_witness ghost side x hx

def both (labels : List Label) : List (Label × Bool) :=
  labels.flatMap (fun l => [(l, false), (l, true)])

theorem mem_both (labels : List Label) (l : Label) (side : Bool) :
    (l, side) ∈ both labels ↔ l ∈ labels := by
  cases side <;> simp [both, List.mem_flatMap, Prod.mk.injEq]

/-- The requested conclusion for every sublist of labels, with both sides
required at each label (and the empty collection allowed). -/
theorem common_both_iff (labels : List Label) (hn : 0 < n) (hr : Nonempty Rep) :
    (∃ c : Quot P.rel, ∀ l ∈ labels, ∀ side,
      ∃ x, P.witness l side x ∧ Quot.mk P.rel x = c) ↔
    (∃ f : Fin n, ∀ l ∈ labels, P.incident l f) := by
  have hc : P.Common (both labels) ↔
      (∃ c : Quot P.rel, ∀ l ∈ labels, ∀ side,
        ∃ x, P.witness l side x ∧ Quot.mk P.rel x = c) := by
    constructor
    · rintro ⟨c, h⟩
      exact ⟨c, fun l hl side => h l side ((mem_both labels l side).2 hl)⟩
    · rintro ⟨c, h⟩
      exact ⟨c, fun l side hl => h l ((mem_both labels l side).1 hl) side⟩
  have hf : P.CommonFacet (both labels) ↔
      (∃ f : Fin n, ∀ l ∈ labels, P.incident l f) := by
    constructor
    · rintro ⟨f, h⟩
      exact ⟨f, fun l hl => h l false ((mem_both labels l false).2 hl)⟩
    · rintro ⟨f, h⟩
      exact ⟨f, fun l side hl => h l ((mem_both labels l side).1 hl)⟩
  exact hc.symm.trans ((P.common_iff (both labels) hn hr).trans hf)

end System

/-- Opposite nonzero rays cannot meet, even if the direction has total mass
zero. Cancellation is performed at an actual nonzero coordinate. -/
theorem opposite_rays_disjoint {k : Nat} {u : Vec k} {a b : Int}
    (hu : ∃ j, u j ≠ 0) (ha : 0 < a) (hb : 0 < b) :
    (fun j => a * u j) ≠ (fun j => (-b) * u j) := by
  intro h
  obtain ⟨j, hj⟩ := hu
  have he : a * u j = (-b) * u j := congrFun h j
  have hc : a = -b := Int.eq_of_mul_eq_mul_right hj he
  omega

/-- In particular, positive and negative total masses of the same projected
class cannot be reconciled. -/
theorem opposite_masses_disjoint {k : Nat} {v w : Vec k}
    (hv : 0 < mass k v) (hw : mass k w < 0) : v ≠ w := by
  intro h
  rw [h] at hv
  omega

/-- Geometric ghost labels may have witnesses separately on each side. Their
two ray directions, however, are opposite and nonzero after passing to an
erased-invariant readout. This readout can be the ordinary projection, or a
separate auxiliary projection when the ordinary coordinates omit ghosts. -/
structure GhostSides {n : Nat} {Label Rep : Type} (P : System n Label Rep)
    (Ghost : Type) (k : Nat) where
  witness : Ghost → Bool → Rep → Prop
  projection : Ghost → Rep → Vec k
  erased : ∀ g x y, P.rel x y → projection g x = projection g y
  direction : Ghost → Vec k
  directionNonzero : ∀ g, ∃ j, direction g j ≠ 0
  ray : ∀ g side x, witness g side x →
    ∃ a : Int, 0 < a ∧
      projection g x = fun j => (if side then -a else a) * direction g j

namespace GhostSides

variable {n k : Nat} {Label Rep Ghost : Type} {P : System n Label Rep}
    (G : GhostSides P Ghost k)

def project (g : Ghost) : Quot P.rel → Vec k :=
  Quot.lift (G.projection g) (G.erased g)

theorem project_mk (g : Ghost) (x : Rep) :
    G.project g (Quot.mk P.rel x) = G.projection g x := rfl

theorem no_common_sides (g : Ghost) (x y : Rep)
    (hx : G.witness g false x) (hy : G.witness g true y) :
    Quot.mk P.rel x ≠ Quot.mk P.rel y := by
  intro h
  obtain ⟨a, ha, hax⟩ := G.ray g false x hx
  obtain ⟨b, hb, hby⟩ := G.ray g true y hy
  have he := congrArg (G.project g) h
  rw [G.project_mk, G.project_mk, hax, hby] at he
  exact opposite_rays_disjoint (G.directionNonzero g) ha hb (by simpa using he)

/-- Mixed labels are ordinary labels or genuine ghosts. Ghosts belong to no
facet, but unlike empty-incidence ordinary labels may have one-sided witnesses. -/
def mixedWitness : Sum Label Ghost → Bool → Rep → Prop
  | .inl l => P.witness l
  | .inr g => G.witness g

def mixedIncident : Sum Label Ghost → Fin n → Prop
  | .inl l => P.incident l
  | .inr _ => fun _ => False

def ordinary (labels : List (Sum Label Ghost)) : List Label :=
  labels.filterMap (fun l => match l with
    | .inl a => some a
    | .inr _ => none)

theorem ordinary_mem (labels : List (Sum Label Ghost)) (l : Label) :
    l ∈ ordinary labels ↔ Sum.inl l ∈ labels := by
  simp only [ordinary, List.mem_filterMap]
  constructor
  · rintro ⟨a, ha, he⟩
    cases a with
    | inl a =>
      simp at he
      subst a
      exact ha
    | inr g => simp at he
  · intro h
    exact ⟨Sum.inl l, h, rfl⟩

theorem mixed_ghost_exclusion (labels : List (Sum Label Ghost)) (g : Ghost)
    (hg : Sum.inr g ∈ labels)
    (hc : ∃ c : Quot P.rel, ∀ l ∈ labels, ∀ side,
      ∃ x, G.mixedWitness l side x ∧ Quot.mk P.rel x = c) : False := by
  obtain ⟨c, h⟩ := hc
  obtain ⟨x, hx, he⟩ := h (.inr g) hg false
  obtain ⟨y, hy, hf⟩ := h (.inr g) hg true
  exact G.no_common_sides g x y hx hy (he.trans hf.symm)

/-- Exact compatibility for arbitrary mixed sublists; if a ghost appears
both-side compatibility is impossible, even if its individual sides exist. -/
theorem mixed_common_iff (labels : List (Sum Label Ghost))
    (hn : 0 < n) (hr : Nonempty Rep) :
    (∃ c : Quot P.rel, ∀ l ∈ labels, ∀ side,
      ∃ x, G.mixedWitness l side x ∧ Quot.mk P.rel x = c) ↔
    (∃ f : Fin n, ∀ l ∈ labels, mixedIncident (P := P) l f) := by
  constructor
  · intro hc
    have h := hc
    obtain ⟨c, hp⟩ := h
    have ho : ∃ c : Quot P.rel, ∀ l ∈ ordinary labels, ∀ side,
        ∃ x, P.witness l side x ∧ Quot.mk P.rel x = c := by
      refine ⟨c, ?_⟩
      intro l hl side
      exact hp (.inl l) ((ordinary_mem labels l).1 hl) side
    obtain ⟨f, hf⟩ := (P.common_both_iff (ordinary labels) hn hr).1 ho
    refine ⟨f, ?_⟩
    intro l hl
    cases l with
    | inl l => exact hf l ((ordinary_mem labels l).2 hl)
    | inr g => exact G.mixed_ghost_exclusion labels g hl hc
  · rintro ⟨f, hf⟩
    have ho : ∃ a : Fin n, ∀ l ∈ ordinary labels, P.incident l a :=
      ⟨f, fun l hl => hf (.inl l) ((ordinary_mem labels l).1 hl)⟩
    obtain ⟨c, hc⟩ := (P.common_both_iff (ordinary labels) hn hr).2 ho
    refine ⟨c, ?_⟩
    intro l hl side
    cases l with
    | inl l => exact hc l ((ordinary_mem labels l).2 hl) side
    | inr g => exact False.elim (hf (.inr g) hl)

end GhostSides

/-- A non-vacuity fixture for arbitrary incidence data. Representatives have
a facet, a side and a hidden color. Erased relations identify the sides, not
colors. The chosen lifts have color false. -/
def coordinateSystem {n : Nat} {Label : Type} (J : Label → Fin n → Prop) :
    System n Label (Fin n × (Bool × Bool)) where
  rel x y := x.1 = y.1 ∧ x.2.2 = y.2.2
  projection x := unit x.1
  erased := by
    intro x y h
    exact congrArg unit h.1
  incident := J
  witness l side x := J l x.1 ∧ x.2.1 = side
  projectionShape := by
    intro l side x h
    simpa using (unit_multiple_shape h.1 (show 0 < (1 : Int) by decide))
  scale := 1
  scalePositive := by decide
  chosen _ side f _ := (f, side, false)
  chosenWitness := by
    intro l side f h
    exact ⟨h, rfl⟩
  chosenProjection := by
    intro l side f h
    funext j
    simp
  chosenChain := by
    intro l side l' side' f h h'
    exact Chain.edge ⟨rfl, rfl⟩

/-- The full hypotheses permit different quotient classes with the SAME
projection. Thus the main proof cannot hide a projection-injectivity premise. -/
theorem coordinate_projection_not_injective {n : Nat} {Label : Type}
    (J : Label → Fin n → Prop) (f : Fin n) :
    ∃ x y : Fin n × (Bool × Bool),
      (coordinateSystem J).projection x = (coordinateSystem J).projection y ∧
      Quot.mk (coordinateSystem J).rel x ≠ Quot.mk (coordinateSystem J).rel y := by
  refine ⟨(f, false, false), (f, false, true), rfl, ?_⟩
  intro h
  let color : Quot (coordinateSystem J).rel → Bool :=
    Quot.lift (fun x => x.2.2) (fun _ _ e => e.2)
  have he : false = true := congrArg color h
  cases he

end ProjectionWitness

#print axioms ProjectionWitness.mass_unit
#print axioms ProjectionWitness.shape_support_mass
#print axioms ProjectionWitness.unit_multiple_shape
#print axioms ProjectionWitness.nonzero_coordinate
#print axioms ProjectionWitness.chain_quot_eq
#print axioms ProjectionWitness.System.project_mk
#print axioms ProjectionWitness.System.chosen_project
#print axioms ProjectionWitness.System.chosen_class_eq
#print axioms ProjectionWitness.System.witness_project_support_mass
#print axioms ProjectionWitness.System.common_cons_facet
#print axioms ProjectionWitness.System.facet_cons_lift
#print axioms ProjectionWitness.System.common_cons_iff
#print axioms ProjectionWitness.System.common_iff
#print axioms ProjectionWitness.System.ghost_no_witness
#print axioms ProjectionWitness.System.ghost_no_common
#print axioms ProjectionWitness.System.common_both_iff
#print axioms ProjectionWitness.opposite_rays_disjoint
#print axioms ProjectionWitness.opposite_masses_disjoint
#print axioms ProjectionWitness.GhostSides.project_mk
#print axioms ProjectionWitness.GhostSides.no_common_sides
#print axioms ProjectionWitness.GhostSides.mixed_ghost_exclusion
#print axioms ProjectionWitness.GhostSides.mixed_common_iff
#print axioms ProjectionWitness.coordinateSystem
#print axioms ProjectionWitness.coordinate_projection_not_injective

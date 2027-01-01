import Std

/-!
Algebraic core of the vanishing-space argument in finite-covers.tex.
The geometric intersection theorem (Chern classes and Lefschetz),
existence of a nonempty point space, and an equivariant linear splitting
are inputs. No formalization of algebraic geometry, averaging, dimension,
or descent of vector bundles is claimed. Fiberwise injectivity and the
separator iff are proved here for abstract additive sections with scalars.
-/
namespace Vanishing

structure LinearData (𝕜 V : Type) where
  zero : V
  add : V → V → V
  neg : V → V
  smul : 𝕜 → V → V
  add_assoc : ∀ a b c, add (add a b) c = add a (add b c)
  add_comm : ∀ a b, add a b = add b a
  add_zero : ∀ a, add a zero = a
  add_neg : ∀ a, add a (neg a) = zero
  neg_zero : neg zero = zero
  smul_zero : ∀ c, smul c zero = zero

namespace LinearData
variable {𝕜 V : Type} (L : LinearData 𝕜 V)

theorem zero_add (a : V) : L.add L.zero a = a := by
  rw [L.add_comm, L.add_zero]

theorem diff_zero_iff (a b : V) : L.add a (L.neg b) = L.zero ↔ a = b := by
  constructor
  · intro h
    have hh := congrArg (fun t => L.add t b) h
    change L.add (L.add a (L.neg b)) b = L.add L.zero b at hh
    rw [L.add_assoc, L.add_comm (L.neg b) b, L.add_neg b,
      L.add_zero, L.zero_add] at hh
    exact hh
  · intro h
    rw [h, L.add_neg]
end LinearData

structure Evaluation (𝕜 W Z : Type) (F : Z → Type) where
  sections : LinearData 𝕜 W
  fibers : ∀ z, LinearData 𝕜 (F z)
  ev : ∀ z, W → F z
  ev_zero : ∀ z, ev z sections.zero = (fibers z).zero
  ev_add : ∀ z a b, ev z (sections.add a b) = (fibers z).add (ev z a) (ev z b)
  ev_neg : ∀ z a, ev z (sections.neg a) = (fibers z).neg (ev z a)
  ev_smul : ∀ z c a, ev z (sections.smul c a) = (fibers z).smul c (ev z a)

namespace Evaluation

variable {𝕜 W Z : Type} {F : Z → Type} (E : Evaluation 𝕜 W Z F)
def Vanishes (a : W) : Prop := ∃ z, E.ev z a = (E.fibers z).zero

def CommonZero : Prop :=
  ∀ a b, E.Vanishes a → E.Vanishes b →
    ∃ z, E.ev z a = (E.fibers z).zero ∧ E.ev z b = (E.fibers z).zero

-- This conditional common-zero hypothesis is the precise geometric input:
-- if there is a nowhere-zero section, every pair of nonempty zero loci meets.
def IntersectionInput : Prop :=
  (∃ a, ¬ E.Vanishes a) → E.CommonZero

theorem vanishes_zero (p : Z) : E.Vanishes E.sections.zero :=
  ⟨p, E.ev_zero p⟩

theorem vanishes_add (H : E.IntersectionInput) {a b : W}
    (ha : E.Vanishes a) (hb : E.Vanishes b) :
    E.Vanishes (E.sections.add a b) := by
  classical
  by_cases h : ∃ a, ¬ E.Vanishes a
  · obtain ⟨z, hz, hz'⟩ := H h a b ha hb
    exact ⟨z, by rw [E.ev_add, hz, hz', (E.fibers z).add_zero]⟩
  · exact Classical.byContradiction (fun hn => h ⟨_, hn⟩)

theorem vanishes_neg {a : W} (ha : E.Vanishes a) :
    E.Vanishes (E.sections.neg a) := by
  obtain ⟨z, hz⟩ := ha
  exact ⟨z, by rw [E.ev_neg, hz, (E.fibers z).neg_zero]⟩

theorem vanishes_smul (c : 𝕜) {a : W} (ha : E.Vanishes a) :
    E.Vanishes (E.sections.smul c a) := by
  obtain ⟨z, hz⟩ := ha
  exact ⟨z, by rw [E.ev_smul, hz, (E.fibers z).smul_zero]⟩

def Rel (a b : W) : Prop := ∃ z, E.ev z a = E.ev z b

theorem rel_iff_difference (a b : W) :
    E.Rel a b ↔ E.Vanishes (E.sections.add a (E.sections.neg b)) := by
  constructor
  · rintro ⟨z, h⟩
    exact ⟨z, by rw [E.ev_add, E.ev_neg, (E.fibers z).diff_zero_iff, h]⟩
  · rintro ⟨z, h⟩
    rw [E.ev_add, E.ev_neg, (E.fibers z).diff_zero_iff] at h
    exact ⟨z, h⟩

theorem simultaneous_equalities (H : E.CommonZero) {a b c d : W}
    (hab : E.Rel a b) (hcd : E.Rel c d) :
    ∃ z, E.ev z a = E.ev z b ∧ E.ev z c = E.ev z d := by
  obtain ⟨z, h1, h2⟩ :=
    H _ _ ((E.rel_iff_difference a b).mp hab) ((E.rel_iff_difference c d).mp hcd)
  rw [E.ev_add, E.ev_neg, (E.fibers z).diff_zero_iff] at h1 h2
  exact ⟨z, h1, h2⟩

-- In the all-vanish alternative the relation is universal (not assumed).
theorem all_related (H : ∀ a, E.Vanishes a) (a b : W) : E.Rel a b :=
  (E.rel_iff_difference a b).mpr (H _)

theorem rel_trans (H : E.IntersectionInput) {a b c : W} :
    E.Rel a b → E.Rel b c → E.Rel a c := by
  intro hab hbc
  classical
  by_cases h : ∃ a, ¬ E.Vanishes a
  · obtain ⟨z, hz, hz'⟩ := E.simultaneous_equalities (H h) hab hbc
    exact ⟨z, hz.trans hz'⟩
  · exact E.all_related (fun a => Classical.byContradiction (fun hn => h ⟨a, hn⟩)) a c

def relationSetoid (p : Z) (H : E.IntersectionInput) : Setoid W where
  r := E.Rel
  iseqv := ⟨fun _ => ⟨p, rfl⟩, fun ⟨z, h⟩ => ⟨z, h.symm⟩,
    fun h1 h2 => E.rel_trans H h1 h2⟩

abbrev U (p : Z) (H : E.IntersectionInput) := Quotient (E.relationSetoid p H)

def cls {p : Z} {H : E.IntersectionInput} (a : W) : E.U p H :=
  Quotient.mk (E.relationSetoid p H) a

theorem cls_eq_iff {p : Z} {H : E.IntersectionInput} (a b : W) :
    E.cls (p := p) (H := H) a = E.cls b ↔ E.Rel a b := by
  constructor
  · intro h
    exact Quotient.exact h
  · intro h
    apply Quotient.sound
    exact h

theorem cls_zero_iff {p : Z} {H : E.IntersectionInput} (a : W) :
    E.cls (p := p) (H := H) a = E.cls E.sections.zero ↔ E.Vanishes a := by
  rw [E.cls_eq_iff]
  constructor
  · rintro ⟨z, h⟩
    rw [E.ev_zero] at h
    exact ⟨z,h⟩
  · rintro ⟨z,h⟩
    exact ⟨z, by rw [E.ev_zero, h]⟩

theorem rel_add (H : E.IntersectionInput) {a b c d : W}
    (hab : E.Rel a b) (hcd : E.Rel c d) :
    E.Rel (E.sections.add a c) (E.sections.add b d) := by
  classical
  by_cases h : ∃ a, ¬ E.Vanishes a
  · obtain ⟨z, hz, hz'⟩ := E.simultaneous_equalities (H h) hab hcd
    exact ⟨z, by rw [E.ev_add, E.ev_add, hz, hz']⟩
  · exact E.all_related (fun a => Classical.byContradiction (fun hn => h ⟨a, hn⟩)) _ _

theorem rel_smul (c : 𝕜) {a b : W} (hab : E.Rel a b) :
    E.Rel (E.sections.smul c a) (E.sections.smul c b) := by
  obtain ⟨z,h⟩ := hab
  exact ⟨z, by rw [E.ev_smul, E.ev_smul, h]⟩

def uAdd {p : Z} {H : E.IntersectionInput} (a b : E.U p H) : E.U p H :=
  Quotient.liftOn₂ a b (fun a b => E.cls (E.sections.add a b))
    (fun _ _ _ _ h1 h2 => Quotient.sound (E.rel_add H h1 h2))

def uSmul {p : Z} {H : E.IntersectionInput} (c : 𝕜) (a : E.U p H) : E.U p H :=
  Quotient.liftOn a (fun a => E.cls (E.sections.smul c a))
    (fun _ _ h => Quotient.sound (E.rel_smul c h))

def uNeg {p : Z} {H : E.IntersectionInput} (a : E.U p H) : E.U p H :=
  Quotient.liftOn a (fun a => E.cls (E.sections.neg a)) (by
    rintro a b ⟨z,h⟩
    exact Quotient.sound ⟨z, by rw [E.ev_neg, E.ev_neg, h]⟩)

-- The actual quotient carries the same additive and scalar-operation laws.
def quotientData (p : Z) (H : E.IntersectionInput) : LinearData 𝕜 (E.U p H) where
  zero := E.cls E.sections.zero
  add := E.uAdd
  neg := E.uNeg
  smul := E.uSmul
  add_assoc := by
    intro a b c
    refine Quotient.inductionOn a ?_
    intro x
    refine Quotient.inductionOn b ?_
    intro y
    refine Quotient.inductionOn c ?_
    intro z
    change E.cls (E.sections.add (E.sections.add x y) z) =
      E.cls (E.sections.add x (E.sections.add y z))
    rw [E.sections.add_assoc]
  add_comm := by
    intro a b
    refine Quotient.inductionOn a ?_
    intro x
    refine Quotient.inductionOn b ?_
    intro y
    change E.cls (E.sections.add x y) = E.cls (E.sections.add y x)
    rw [E.sections.add_comm]
  add_zero := by
    intro a
    refine Quotient.inductionOn a ?_
    intro x
    change E.cls (E.sections.add x E.sections.zero) = E.cls x
    rw [E.sections.add_zero]
  add_neg := by
    intro a
    refine Quotient.inductionOn a ?_
    intro x
    change E.cls (E.sections.add x (E.sections.neg x)) = E.cls E.sections.zero
    rw [E.sections.add_neg]
  neg_zero := by
    change E.cls (E.sections.neg E.sections.zero) = E.cls E.sections.zero
    rw [E.sections.neg_zero]
  smul_zero := by
    intro c
    change E.cls (E.sections.smul c E.sections.zero) = E.cls E.sections.zero
    rw [E.sections.smul_zero]

-- The action is encoded by endomorphisms and monoid laws. Compatibility
-- with point evaluations includes the permutation of the base points.
structure ActionData (G : Type) where
  one : G
  mul : G → G → G

structure EvalAction (G : Type) (A : ActionData G) where
  act : G → W → W
  point : G → Z → Z
  identity : ∀ a, act A.one a = a
  compose : ∀ g h a, act (A.mul g h) a = act g (act h a)
  preserve : ∀ g z a b, E.ev z a = E.ev z b →
    E.ev (point g z) (act g a) = E.ev (point g z) (act g b)
  act_zero : ∀ g, act g E.sections.zero = E.sections.zero

variable {G : Type} {A : ActionData G} (B : EvalAction E G A)

theorem vanishes_act (g : G) {a : W} (ha : E.Vanishes a) :
    E.Vanishes (B.act g a) := by
  obtain ⟨z,h⟩ := ha
  have he : E.ev z a = E.ev z E.sections.zero := by rw [E.ev_zero, h]
  have he' := B.preserve g z a E.sections.zero he
  rw [B.act_zero, E.ev_zero] at he'
  exact ⟨_,he'⟩

def uAct {p : Z} {H : E.IntersectionInput} (g : G) (a : E.U p H) : E.U p H :=
  Quotient.liftOn a (fun a => E.cls (B.act g a)) (by
    rintro a b ⟨z,h⟩
    exact Quotient.sound ⟨_, B.preserve g z a b h⟩)

theorem uAct_identity {p : Z} {H : E.IntersectionInput} (a : E.U p H) :
    E.uAct B A.one a = a := by
  refine Quotient.inductionOn a ?_
  intro w
  change E.cls (B.act A.one w) = E.cls w
  rw [B.identity]

theorem uAct_compose {p : Z} {H : E.IntersectionInput} (g h : G) (a : E.U p H) :
    E.uAct B (A.mul g h) a = E.uAct B g (E.uAct B h a) := by
  refine Quotient.inductionOn a ?_
  intro w
  change E.cls (B.act (A.mul g h) w) = E.cls (B.act g (B.act h w))
  rw [B.compose]

-- Each section of the quotient map is injective on evaluation at EVERY
-- point, not merely somewhere. Linear/equivariant splitting is extra input.
theorem pointwise_injective {p : Z} {H : E.IntersectionInput}
    (lift : E.U p H → W) (rightInv : ∀ u, E.cls (lift u) = u) (z : Z) :
    Function.Injective (fun u => E.ev z (lift u)) := by
  intro u v h
  have hh := (E.cls_eq_iff (p := p) (H := H) (lift u) (lift v)).mpr ⟨z,h⟩
  rw [rightInv, rightInv] at hh
  exact hh

variable {Λ : Type} (labelAct : G → Λ → Λ)
def Separates (s : Λ → W) : Prop :=
  ∀ x y, x ≠ y → ∀ z, E.ev z (s x) ≠ E.ev z (s y)

def EqSections (s : Λ → W) : Prop :=
  ∀ g x, s (labelAct g x) = B.act g (s x)

def EqQuotient {p : Z} {H : E.IntersectionInput} (i : Λ → E.U p H) : Prop :=
  ∀ g x, i (labelAct g x) = E.uAct B g (i x)

theorem separator_iff {p : Z} {H : E.IntersectionInput}
    (lift : E.U p H → W)
    (rightInv : ∀ u, E.cls (lift u) = u)
    (equiv : ∀ g u, lift (E.uAct B g u) = B.act g (lift u)) :
    (∃ s : Λ → W, E.EqSections B labelAct s ∧ E.Separates s) ↔
      ∃ i : Λ → E.U p H, E.EqQuotient B labelAct i ∧ Function.Injective i := by
  classical
  constructor
  · rintro ⟨s,hs,sep⟩
    refine ⟨fun x => E.cls (s x), ?_, ?_⟩
    · intro g x
      change E.cls (s (labelAct g x)) = E.cls (B.act g (s x))
      rw [hs g x]
    · intro x y hxy
      exact Classical.byContradiction (fun hn => by
        obtain ⟨z,hz⟩ := (E.cls_eq_iff (s x) (s y)).mp hxy
        exact sep x y hn z hz)
  · rintro ⟨i,hi,hinj⟩
    refine ⟨fun x => lift (i x), ?_, ?_⟩
    · intro g x
      change lift (i (labelAct g x)) = B.act g (lift (i x))
      rw [hi g x, equiv]
    · intro x y hxy z he
      exact hxy (hinj (E.pointwise_injective lift rightInv z he))

-- Scaling a vanishing perturbation never changes a quotient class.
theorem contraction_class {p : Z} {H : E.IntersectionInput}
    (c : 𝕜) (u k : W) (hk : E.Vanishes k) :
    E.cls (p := p) (H := H) (E.sections.add u (E.sections.smul c k)) = E.cls u := by
  apply (E.cls_eq_iff _ _).mpr
  obtain ⟨z,hz⟩ := E.vanishes_smul c hk
  exact ⟨z, by rw [E.ev_add, hz, (E.fibers z).add_zero]⟩

theorem contraction_separates {p : Z} {H : E.IntersectionInput}
    (c : 𝕜) (u k : Λ → W)
    (hk : ∀ x, E.Vanishes (k x))
    (hi : Function.Injective (fun x => E.cls (p := p) (H := H) (u x))) :
    E.Separates (fun x => E.sections.add (u x) (E.sections.smul c (k x))) := by
  intro x y hn z he
  have hh : E.cls (p := p) (H := H) (E.sections.add (u x) (E.sections.smul c (k x))) =
      E.cls (E.sections.add (u y) (E.sections.smul c (k y))) :=
    (E.cls_eq_iff _ _).mpr ⟨z, he⟩
  have hx := E.contraction_class (p := p) (H := H) c (u x) (k x) (hk x)
  have hy := E.contraction_class (p := p) (H := H) c (u y) (k y) (hk y)
  exact hn (hi (hx.symm.trans (hh.trans hy)))

#print axioms vanishes_add
#print axioms vanishes_neg
#print axioms vanishes_smul
#print axioms rel_iff_difference
#print axioms relationSetoid
#print axioms uAdd
#print axioms uSmul
#print axioms quotientData
#print axioms vanishes_act
#print axioms uAct_identity
#print axioms uAct_compose
#print axioms pointwise_injective
#print axioms separator_iff
#print axioms contraction_class
#print axioms contraction_separates

end Evaluation
end Vanishing

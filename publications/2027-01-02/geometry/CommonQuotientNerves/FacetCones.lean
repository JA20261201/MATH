import Std

/-!
# Strictly positive integer combinations of facet generators

Let F be a nonempty finite set of facets, represented by a complete
duplicate-free list. Every vertex v has a nonempty incidence set J_v,
with a chosen anchor a_v in J_v. Work in integer coordinate vectors
F → Int. For vertex v use the generators

  e_(a_v),  e_j - e_(a_v),  e_(a_v) - e_j  (j in J_v, j ≠ a_v).

Each generator must have a strictly positive integer coefficient.
We prove the stronger characterization of this strict cone:
its vectors are exactly those supported on J_v with positive total
coordinate sum. Thus the cones of any finite list of vertices have
a common vector iff some facet contains them all. Empty lists and
vertices of degree one are included.

The interpretation of these integer vectors as Picard/cohomology
classes or geometric witnesses is external to this module.
-/
namespace FacetCones

def sumOver {A : Type} : List A → (A → Int) → Int
  | [], _ => 0
  | a :: xs, f => f a + sumOver xs f

theorem sumOver_zero {A : Type} (xs : List A) (f : A → Int)
    (hz : ∀ a, a ∈ xs → f a = 0) : sumOver xs f = 0 := by
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    have ha := hz a (by simp)
    have ht : ∀ b, b ∈ xs → f b = 0 := fun b hb => hz b (List.mem_cons_of_mem a hb)
    change f a + sumOver xs f = 0
    rw [ha, ih ht]
    decide

theorem sumOver_add {A : Type} (xs : List A) (f g : A → Int) :
    sumOver xs (fun a => f a + g a) = sumOver xs f + sumOver xs g := by
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    change (f a + g a) + sumOver xs (fun a => f a + g a) =
      (f a + sumOver xs f) + (g a + sumOver xs g)
    rw [ih]
    omega

theorem sumOver_sub {A : Type} (xs : List A) (f g : A → Int) :
    sumOver xs (fun a => f a - g a) = sumOver xs f - sumOver xs g := by
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    change (f a - g a) + sumOver xs (fun a => f a - g a) =
      (f a + sumOver xs f) - (g a + sumOver xs g)
    rw [ih]
    omega

theorem sumOver_mul {A : Type} (xs : List A) (c : Int) (f : A → Int) :
    sumOver xs (fun a => c * f a) = c * sumOver xs f := by
  induction xs with
  | nil => simp [sumOver]
  | cons a xs ih =>
    change c * f a + sumOver xs (fun a => c * f a) =
      c * (f a + sumOver xs f)
    rw [ih, Int.mul_add]

theorem sumOver_swap {A B : Type} (xs : List A) (ys : List B)
    (f : A → B → Int) :
    sumOver xs (fun a => sumOver ys (f a)) =
      sumOver ys (fun b => sumOver xs (fun a => f a b)) := by
  induction xs with
  | nil =>
    change 0 = sumOver ys (fun _ => 0)
    exact (sumOver_zero ys (fun _ => 0) (fun _ _ => rfl)).symm
  | cons a xs ih =>
    change sumOver ys (f a) + sumOver xs (fun j => sumOver ys (f j)) =
      sumOver ys (fun b => f a b + sumOver xs (fun j => f j b))
    rw [ih, sumOver_add]

theorem sumOver_single {A : Type} (xs : List A) (f : A → Int) (j : A)
    (hm : j ∈ xs) (hn : xs.Nodup)
    (hz : ∀ a, a ≠ j → f a = 0) : sumOver xs f = f j := by
  induction xs with
  | nil => simp at hm
  | cons a xs ih =>
    have hn' := List.nodup_cons.mp hn
    by_cases he : a = j
    · subst a
      have ht : sumOver xs f = 0 := by
        apply sumOver_zero
        intro b hb
        apply hz
        intro h
        subst b
        exact hn'.1 hb
      change f j + sumOver xs f = f j
      rw [ht]
      omega
    · have hm' : j ∈ xs := by
        rcases List.mem_cons.mp hm with hh | hh
        · exact False.elim (he hh.symm)
        · exact hh
      change f a + sumOver xs f = f j
      rw [hz a he, ih hm' hn'.2]
      omega

structure System (V F : Type) where
  facets : List F
  full : ∀ f, f ∈ facets
  nodup : facets.Nodup
  someFacet : F
  J : V → List F
  anchor : V → F
  anchor_mem : ∀ v, anchor v ∈ J v

variable {V F : Type} [DecidableEq F]

/-- The unit coordinate vector. -/
def basis (j : F) : F → Int := fun f => if f = j then 1 else 0

theorem basis_same (j : F) : basis j j = 1 := by simp [basis]

theorem basis_other {j f : F} (h : f ≠ j) : basis j f = 0 := by
  simp [basis, h]

def mass (D : System V F) (x : F → Int) : Int := sumOver D.facets x

theorem mass_basis (D : System V F) (j : F) : mass D (basis j) = 1 := by
  unfold mass
  rw [sumOver_single D.facets (basis j) j (D.full j) D.nodup
    (fun _ h => basis_other h)]
  exact basis_same j

def Supported (D : System V F) (v : V) (x : F → Int) : Prop :=
  ∀ f, f ∉ D.J v → x f = 0

-- The active difference generators are precisely the incident facets
-- other than the anchor, each appearing once in the full facet list.
def Active (D : System V F) (v : V) (j : F) : Prop :=
  j ∈ D.J v ∧ j ≠ D.anchor v

def term (D : System V F) (v : V) (p m : F → Int) (j f : F) : Int :=
  if j ∈ D.J v ∧ j ≠ D.anchor v then
    p j * (basis j f - basis (D.anchor v) f) +
    m j * (basis (D.anchor v) f - basis j f)
  else 0

def combination (D : System V F) (v : V) (c : Int)
    (p m : F → Int) : F → Int :=
  fun f => c * basis (D.anchor v) f + sumOver D.facets (fun j => term D v p m j f)

/-- All actual generator coefficients are strictly positive integers.
Values of p and m at inactive facets are irrelevant. -/
def PosCone (D : System V F) (v : V) (x : F → Int) : Prop :=
  ∃ (c : Int) (p m : F → Int),
    0 < c ∧ (∀ j, Active D v j → 0 < p j ∧ 0 < m j) ∧
      x = combination D v c p m

/-- Every difference column has zero total mass, even with arbitrary
integer coefficients and with inactive columns ignored. -/
theorem mass_term (D : System V F) (v : V) (p m : F → Int) (j : F) :
    mass D (fun f => term D v p m j f) = 0 := by
  unfold mass
  by_cases hj : Active D v j
  · have he : (fun f => term D v p m j f) =
        (fun f => p j * (basis j f - basis (D.anchor v) f) +
          m j * (basis (D.anchor v) f - basis j f)) := by
      funext f
      exact ite_eq_left hj
    rw [he, sumOver_add, sumOver_mul, sumOver_mul, sumOver_sub, sumOver_sub]
    change p j * (mass D (basis j) - mass D (basis (D.anchor v))) +
      m j * (mass D (basis (D.anchor v)) - mass D (basis j)) = 0
    rw [mass_basis D j, mass_basis D (D.anchor v)]
    simp
  · apply sumOver_zero
    intro f hf
    exact ite_eq_right hj

theorem mass_combination (D : System V F) (v : V) (c : Int) (p m : F → Int) :
    mass D (combination D v c p m) = c := by
  unfold mass combination
  rw [sumOver_add, sumOver_mul, sumOver_swap]
  have hz : sumOver D.facets (fun j => sumOver D.facets (fun f => term D v p m j f)) = 0 := by
    apply sumOver_zero
    intro j hj
    exact mass_term D v p m j
  rw [hz]
  change c * mass D (basis (D.anchor v)) + 0 = c
  rw [mass_basis D (D.anchor v)]
  simp

/-- All vectors produced by the generators are supported on the
specified incidence set, independently of coefficient signs. -/
theorem combination_supported (D : System V F) (v : V) (c : Int) (p m : F → Int) :
    Supported D v (combination D v c p m) := by
  intro f hf
  have ha : f ≠ D.anchor v := by
    intro he
    exact hf (he.symm ▸ D.anchor_mem v)
  have hz : sumOver D.facets (fun j => term D v p m j f) = 0 := by
    apply sumOver_zero
    intro j hj
    by_cases hact : Active D v j
    · have hne : f ≠ j := by
        intro h
        exact hf (h.symm ▸ hact.1)
      unfold term
      change j ∈ D.J v ∧ j ≠ D.anchor v at hact
      rw [ite_eq_left hact, basis_other hne, basis_other ha]
      simp
    · exact ite_eq_right hact
  unfold combination
  rw [basis_other ha, hz]
  simp

/-- Strict positivity implies positive total mass (hence nonzero)
and the required coordinate support. -/
theorem positive_cone_support_mass (D : System V F) (v : V) {x : F → Int}
    (h : PosCone D v x) : Supported D v x ∧ 0 < mass D x := by
  obtain ⟨c, p, m, hc, hp, hx⟩ := h
  rw [hx]
  exact ⟨combination_supported D v c p m, by rw [mass_combination]; exact hc⟩

-- Every integer can be a difference of two strictly positive integers.
def posPart (z : Int) : Int := if 0 ≤ z then z + 1 else 1
def negPart (z : Int) : Int := if 0 ≤ z then 1 else 1 - z

theorem posPart_positive (z : Int) : 0 < posPart z := by
  unfold posPart
  by_cases h : 0 ≤ z
  · rw [ite_eq_left h]; omega
  · rw [ite_eq_right h]; omega

theorem negPart_positive (z : Int) : 0 < negPart z := by
  unfold negPart
  by_cases h : 0 ≤ z
  · rw [ite_eq_left h]; omega
  · rw [ite_eq_right h]; omega

theorem parts_difference (z : Int) : posPart z - negPart z = z := by
  unfold posPart negPart
  by_cases h : 0 ≤ z
  · rw [ite_eq_left h, ite_eq_left h]; omega
  · rw [ite_eq_right h, ite_eq_right h]; omega

/-- Away from the anchor, the selected positive coefficients reconstruct
the coordinate itself: only that coordinate's own difference terms
contribute. -/
theorem reconstruct_other (D : System V F) (v : V) (x : F → Int)
    (hs : Supported D v x) (c : Int) (f : F) (hf : f ≠ D.anchor v) :
    combination D v c (fun j => posPart (x j)) (fun j => negPart (x j)) f = x f := by
  unfold combination
  rw [basis_other hf]
  by_cases hmem : f ∈ D.J v
  · have ha : Active D v f := ⟨hmem, hf⟩
    rw [sumOver_single D.facets _ f (D.full f) D.nodup]
    · unfold term
      change f ∈ D.J v ∧ f ≠ D.anchor v at ha
      rw [ite_eq_left ha, basis_same f, basis_other hf]
      have hd := parts_difference (x f)
      simp
      omega
    · intro j hj
      unfold term
      by_cases hact : Active D v j
      · change j ∈ D.J v ∧ j ≠ D.anchor v at hact
        rw [ite_eq_left hact, basis_other (fun he => hj he.symm), basis_other hf]
        simp
      · exact ite_eq_right hact
  · have hz : sumOver D.facets
        (fun j => term D v (fun j => posPart (x j)) (fun j => negPart (x j)) j f) = 0 := by
      apply sumOver_zero
      intro j hj
      by_cases hact : Active D v j
      · have hne : f ≠ j := by
          intro he
          exact hmem (he.symm ▸ hact.1)
        unfold term
        change j ∈ D.J v ∧ j ≠ D.anchor v at hact
        rw [ite_eq_left hact, basis_other hne, basis_other hf]
        simp
      · exact ite_eq_right hact
    rw [hz, hs f hmem]
    simp

/-- The converse: a supported vector of positive total mass has a
strictly positive coefficient for EVERY actual generator. The anchor
coefficient is total mass; each other coordinate is a difference of
two positive integers. Equality at the anchor follows from total mass
and equality at all other coordinates. -/
theorem support_mass_positive_cone (D : System V F) (v : V) {x : F → Int}
    (hs : Supported D v x) (hm : 0 < mass D x) : PosCone D v x := by
  let p : F → Int := fun j => posPart (x j)
  let m : F → Int := fun j => negPart (x j)
  let y : F → Int := combination D v (mass D x) p m
  refine ⟨mass D x, p, m, hm, fun j _ => ⟨posPart_positive _, negPart_positive _⟩, ?_⟩
  have hother : ∀ f, f ≠ D.anchor v → y f = x f :=
    fun f hf => reconstruct_other D v x hs (mass D x) f hf
  have hmass : mass D y = mass D x := mass_combination D v _ p m
  have hdiff : sumOver D.facets (fun f => y f - x f) = 0 := by
    rw [sumOver_sub]
    change mass D y - mass D x = 0
    rw [hmass]
    omega
  have hsingle := sumOver_single D.facets (fun f => y f - x f) (D.anchor v)
    (D.full _) D.nodup (fun f hf => by rw [hother f hf]; omega)
  have hanchor : y (D.anchor v) = x (D.anchor v) := by omega
  change x = y
  funext f
  by_cases hf : f = D.anchor v
  · subst f
    exact hanchor.symm
  · exact (hother f hf).symm

/-- Exact characterization of the entire strict integer cone. -/
theorem positive_cone_iff_support_mass (D : System V F) (v : V) (x : F → Int) :
    PosCone D v x ↔ Supported D v x ∧ 0 < mass D x :=
  ⟨positive_cone_support_mass D v,
    fun h => support_mass_positive_cone D v h.1 h.2⟩

/-- Every incident unit coordinate has strictly positive coefficients
for all generators, including both directions of every difference. -/
theorem incident_basis_positive (D : System V F) (v : V) (j : F)
    (hj : j ∈ D.J v) : PosCone D v (basis j) := by
  apply (positive_cone_iff_support_mass D v _).mpr
  refine ⟨?_, ?_⟩
  · intro f hf
    apply basis_other
    intro he
    exact hf (he.symm ▸ hj)
  · rw [mass_basis]
    decide

omit [DecidableEq F] in
theorem positive_mass_exists_coordinate (D : System V F) (x : F → Int)
    (hm : 0 < mass D x) : ∃ f, x f ≠ 0 := by
  classical
  by_cases h : ∃ f, x f ≠ 0
  · exact h
  · have hz : mass D x = 0 := by
      apply sumOver_zero
      intro f hf
      exact Classical.byContradiction (fun hne => h ⟨f, hne⟩)
    omega

/-- The common STRICT-positive cone witness iff one facet contains
all vertices. The empty vertex list is covered by the nonempty facet
set in System.someFacet. Repeated vertices do not change the result. -/
theorem common_positive_cone_iff_facet (D : System V F) (vs : List V) :
    (∃ x : F → Int, ∀ v, v ∈ vs → PosCone D v x) ↔
      ∃ j : F, ∀ v, v ∈ vs → j ∈ D.J v := by
  constructor
  · rintro ⟨x, hx⟩
    cases vs with
    | nil =>
      exact ⟨D.someFacet, fun v hv => False.elim (by simp at hv)⟩
    | cons v vs =>
      have hmass := (positive_cone_support_mass D v (hx v (by simp))).2
      obtain ⟨j, hj⟩ := positive_mass_exists_coordinate D x hmass
      refine ⟨j, ?_⟩
      intro w hw
      have hs := (positive_cone_support_mass D w (hx w hw)).1
      exact Classical.byContradiction (fun hn => hj (hs j hn))
  · rintro ⟨j, hj⟩
    exact ⟨basis j, fun v hv => incident_basis_positive D v j (hj v hv)⟩

#print axioms sumOver_single
#print axioms sumOver_swap
#print axioms mass_basis
#print axioms mass_term
#print axioms mass_combination
#print axioms combination_supported
#print axioms positive_cone_support_mass
#print axioms parts_difference
#print axioms reconstruct_other
#print axioms support_mass_positive_cone
#print axioms positive_cone_iff_support_mass
#print axioms incident_basis_positive
#print axioms positive_mass_exists_coordinate
#print axioms common_positive_cone_iff_facet

end FacetCones

import Std

/-!
Recovering a hyperplane from a marked symmetric product.

In the application K is a field, V a vector space, P = Sym² V, and
p x y denotes xy. The first input of p is fixed in the comparison.
The two maps u,v : I → V parametrize the two hyperplanes, with the
second parametrization transported across the equivalence of products.
An independent pair in each image suffices; finiteness is not needed.

For a linear form f, the map p x y ↦ f(x)y + f(y)x extends to P by
symmetric bilinearity, even in characteristic two. The actual vector
space, existence of the contractions, and the Tate identifications
are inputs. No division by two or evaluation on quadratic powers is used.
-/

namespace Rigidity

structure Data (K V : Type) where
  z : K
  o : V
  add : V → V → V
  smul : K → V → V
  add_zero : ∀ x, add x o = x
  zero_smul : ∀ x, smul z x = o
  faithful : ∀ a x, x ≠ o → smul a x = o → a = z

variable {K V I P : Type}
variable (s : Data K V)

/-- Two independent image vectors, with the nonzero condition explicit. -/
def Pair (u : I → V) : Prop :=
  ∃ i j, u i ≠ s.o ∧
    ∀ a b, s.smul a (u i) = s.smul b (u j) → a = s.z ∧ b = s.z

def Cut (u : I → V) (f : V → K) : Prop :=
  ∀ x, (∃ i, u i = x) ↔ f x = s.z

def polar (f : V → K) (x y : V) : V :=
  s.add (s.smul (f x) y) (s.smul (f y) x)

def Contracts (p : V → V → P) (f : V → K) (D : P → V) : Prop :=
  ∀ x y, D (p x y) = polar s f x y

def Cross (p : V → V → P) (u v : I → V) : Prop :=
  ∀ i j, p (u i) (v j) = p (u j) (v i)

/-- The coefficient identity forces the entire coefficient family to be zero. -/
theorem coefficients {v : I → V} (h : Pair s v) (c : I → K)
    (eq : ∀ i j, s.smul (c i) (v j) = s.smul (c j) (v i)) :
    ∀ i, c i = s.z := by
  obtain ⟨i, j, hi, ij⟩ := h
  have ci := (ij (c j) (c i) (eq j i)).2
  intro t
  apply s.faithful _ _ hi
  rw [eq t i, ci, s.zero_smul]

theorem cut_zero {v : I → V} {f : V → K} (hv : Cut s v f) (i : I) :
    f (v i) = s.z :=
  (hv (v i)).mp ⟨i, rfl⟩

theorem polar_zero {f : V → K} {x y : V} (hy : f y = s.z) :
    polar s f x y = s.smul (f x) y := by
  unfold polar
  rw [hy, s.zero_smul, s.add_zero]

/-- It is enough to compare the images in one contraction to obtain one inclusion. -/
theorem polar_kills {u v : I → V} {f : V → K}
    (hv : Pair s v) (van : ∀ i, f (v i) = s.z)
    (eq : ∀ i j, polar s f (u i) (v j) = polar s f (u j) (v i)) :
    ∀ i, f (u i) = s.z := by
  refine coefficients s hv (fun i => f (u i)) ?_
  intro i j
  have t := eq i j
  rw [polar_zero s (van j), polar_zero s (van i)] at t
  exact t

theorem include_range {u v : I → V} {f : V → K}
    (hv : Pair s v) (cut : Cut s v f)
    (eq : ∀ i j, polar s f (u i) (v j) = polar s f (u j) (v i))
    (x : V) (hx : ∃ i, u i = x) : ∃ i, v i = x := by
  obtain ⟨i, rfl⟩ := hx
  exact (cut _).mpr (polar_kills s hv (cut_zero s cut) eq i)

theorem polar_range {u v : I → V} {f g : V → K}
    (hu : Pair s u) (hv : Pair s v) (cu : Cut s u f) (cv : Cut s v g)
    (uv : ∀ i j, polar s g (u i) (v j) = polar s g (u j) (v i))
    (vu : ∀ i j, polar s f (v i) (u j) = polar s f (v j) (u i))
    (x : V) : (∃ i, u i = x) ↔ ∃ i, v i = x :=
  ⟨include_range s hv cv uv x, include_range s hu cu vu x⟩

variable {p : V → V → P} {u v : I → V} {f g : V → K}

theorem cross_of_map (comm : ∀ x y, p x y = p y x)
    (A : P → P) (mark : ∀ x i, A (p x (u i)) = p x (v i)) :
    Cross p u v := by
  intro i j
  rw [← mark, ← mark, comm (u i) (u j)]

theorem cross_swap (comm : ∀ x y, p x y = p y x) (h : Cross p u v) :
    Cross p v u := by
  intro i j
  rw [comm (v i), comm (v j)]
  exact h j i

theorem cross_polar {D : P → V} (h : Cross p u v) (c : Contracts s p f D)
    (i j : I) : polar s f (u i) (v j) = polar s f (u j) (v i) := by
  rw [← c, ← c, h i j]

/-- Equivalence fixing the first input recovers the actual subspace of V.
The map on products need not even be assumed bijective. -/
theorem same_plane {Df Dg : P → V}
    (comm : ∀ x y, p x y = p y x)
    (cf : Contracts s p f Df) (cg : Contracts s p g Dg)
    (hu : Pair s u) (hv : Pair s v) (cu : Cut s u f) (cv : Cut s v g)
    (A : P → P) (mark : ∀ x i, A (p x (u i)) = p x (v i)) (x : V) :
    (∃ i, u i = x) ↔ ∃ i, v i = x := by
  have h := cross_of_map comm A mark
  exact polar_range s hu hv cu cv (cross_polar s h cg)
    (cross_polar s (cross_swap comm h) cf) x

theorem same_kernel {Df Dg : P → V}
    (comm : ∀ x y, p x y = p y x)
    (cf : Contracts s p f Df) (cg : Contracts s p g Dg)
    (hu : Pair s u) (hv : Pair s v) (cu : Cut s u f) (cv : Cut s v g)
    (A : P → P) (mark : ∀ x i, A (p x (u i)) = p x (v i)) (x : V) :
    f x = s.z ↔ g x = s.z :=
  (cu x).symm.trans ((same_plane s comm cf cg hu hv cu cv A mark x).trans (cv x))

/-- A normalized vector gives the projective scalar. The residual law
holds for subtraction in any vector space and a linear form. -/
def Residual (sub : V → V → V) (mul : K → K → K) (l : V → K) : Prop :=
  ∀ x a y, l (sub x (s.smul a y)) = s.z ↔ l x = mul a (l y)

theorem proportional {sub : V → V → V} {mul : K → K → K}
    (hf : Residual s sub mul f) (hg : Residual s sub mul g)
    (eq : ∀ x, f x = s.z ↔ g x = s.z)
    (y : V) (nz : f y ≠ s.z) (one : ∀ a, mul a (f y) = a) :
    ∃ c, c ≠ s.z ∧ ∀ x, g x = mul (f x) c := by
  refine ⟨g y, fun h => nz ((eq y).mpr h), ?_⟩
  intro x
  apply (hg x (f x) y).mp
  apply (eq _).mp
  exact (hf x (f x) y).mpr (one (f x)).symm

end Rigidity

#print axioms Rigidity.coefficients
#print axioms Rigidity.cut_zero
#print axioms Rigidity.polar_zero
#print axioms Rigidity.polar_kills
#print axioms Rigidity.include_range
#print axioms Rigidity.polar_range
#print axioms Rigidity.cross_of_map
#print axioms Rigidity.cross_swap
#print axioms Rigidity.cross_polar
#print axioms Rigidity.same_plane
#print axioms Rigidity.same_kernel
#print axioms Rigidity.proportional

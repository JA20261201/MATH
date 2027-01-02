import Std

/-!
Transfer of a cubic splitting to the quotient images of products, and
orthogonality of spans of products in the original product pairing.
The abstract structures specify exactly the identities needed; no
finite dimensionality or commutative algebra machinery is formalized.
-/

namespace Cubic

structure Data (M U K : Type) [Mul M] [Zero U] [Zero K] where
  pi : M → U
  ell : M → K
  c : U → U → U → K
  onto : ∀ u, ∃ x, pi x = u
  assoc : ∀ x y z : M, (x * y) * z = x * (y * z)
  agree : ∀ x y z, c (pi x) (pi y) (pi z) = ell ((x * y) * z)
  separate : ∀ u v, (∀ y z, c u y z = c v y z) → u = v
  firstZero : ∀ y z, c 0 y z = 0
  secondZero : ∀ x z, c x 0 z = 0

variable {M U K : Type} [Mul M] [Zero U] [Zero K]

structure Projection (F : Data M U K) where
  p : U → U
  zero : p 0 = 0
  idem : ∀ x, p (p x) = p x
  second : ∀ x y z, F.c (p x) y z = F.c x (p y) z
  third : ∀ x y z, F.c (p x) y z = F.c x y (p z)

variable {F : Data M U K}

/- Moving the projection into the first factor of a product:
   only the quartic equality from associativity is needed. -/
theorem transfer (P : Projection F) (x a t : M)
    (ha : F.pi a = P.p (F.pi x)) :
    P.p (F.pi (x * t)) = F.pi (a * t) := by
  apply F.separate
  intro u v
  obtain ⟨y, hy⟩ := F.onto u
  obtain ⟨z, hz⟩ := F.onto v
  obtain ⟨w, hw⟩ := F.onto (P.p (F.pi z))
  rw [← hy, ← hz, P.third, ← hw]
  calc
    F.c (F.pi (x * t)) (F.pi y) (F.pi w)
        = F.ell (((x * t) * y) * w) := F.agree _ _ _
    _ = F.ell ((x * (t * y)) * w) := by rw [F.assoc x t y]
    _ = F.c (F.pi x) (F.pi (t * y)) (F.pi w) := (F.agree _ _ _).symm
    _ = F.c (F.pi x) (F.pi (t * y)) (P.p (F.pi z)) := by rw [hw]
    _ = F.c (P.p (F.pi x)) (F.pi (t * y)) (F.pi z) := (P.third _ _ _).symm
    _ = F.c (F.pi a) (F.pi (t * y)) (F.pi z) := by rw [ha]
    _ = F.ell ((a * (t * y)) * z) := F.agree _ _ _
    _ = F.ell (((a * t) * y) * z) := by rw [F.assoc a t y]
    _ = F.c (F.pi (a * t)) (F.pi y) (F.pi z) := (F.agree _ _ _).symm

theorem fixed_product (P : Projection F) (x t : M)
    (hx : P.p (F.pi x) = F.pi x) :
    P.p (F.pi (x * t)) = F.pi (x * t) :=
  transfer P x x t hx.symm

theorem radical_product (x t : M) (hx : F.pi x = 0) :
    F.pi (x * t) = 0 := by
  apply F.separate
  intro u v
  obtain ⟨y, hy⟩ := F.onto u
  obtain ⟨z, hz⟩ := F.onto v
  rw [← hy, ← hz]
  calc
    F.c (F.pi (x * t)) (F.pi y) (F.pi z)
        = F.ell (((x * t) * y) * z) := F.agree _ _ _
    _ = F.ell ((x * (t * y)) * z) := by rw [F.assoc x t y]
    _ = F.c (F.pi x) (F.pi (t * y)) (F.pi z) := (F.agree _ _ _).symm
    _ = F.c 0 (F.pi y) (F.pi z) := by rw [hx, F.firstZero, F.firstZero]

theorem killed_product (P : Projection F) (x t : M)
    (hx : P.p (F.pi x) = 0) :
    P.p (F.pi (x * t)) = 0 := by
  obtain ⟨a, ha⟩ := F.onto 0
  have hp : F.pi a = P.p (F.pi x) := by rw [hx, ha]
  rw [transfer P x a t hp, radical_product a t ha]

theorem mixed_triple (P : Projection F) (x y z : M)
    (hx : P.p (F.pi x) = F.pi x)
    (hy : P.p (F.pi y) = 0) :
    F.ell ((x * y) * z) = 0 := by
  calc
    F.ell ((x * y) * z) = F.c (F.pi x) (F.pi y) (F.pi z) := (F.agree _ _ _).symm
    _ = F.c (P.p (F.pi x)) (F.pi y) (F.pi z) := by rw [hx]
    _ = F.c (F.pi x) (P.p (F.pi y)) (F.pi z) := P.second _ _ _
    _ = 0 := by rw [hy, F.secondZero]

theorem mixed_quotient (P : Projection F) (x y : M)
    (hx : P.p (F.pi x) = F.pi x)
    (hy : P.p (F.pi y) = 0) (comm : ∀ u v : M, u * v = v * u) :
    F.pi (x * y) = 0 := by
  have h1 := fixed_product P x y hx
  have h2 := killed_product P y x hy
  rw [comm y x] at h2
  exact h1.symm.trans h2

variable {V : Type} [Zero V] [Add V] [Add K]

structure Pairing (F : Data M U K) (V : Type) [Zero V] [Add V] where
  q : M → V
  b : V → V → K
  agree : ∀ x y, b (q x) (q y) = F.ell (x * y)
  onto : ∀ v : V, ∃ x, q x = v
  separate : ∀ v w, (∀ z, b v z = b w z) → v = w
  zeroLeft : ∀ v, b 0 v = 0
  zeroRight : ∀ v, b v 0 = 0
  addLeft : ∀ u v w, b (u + v) w = b u w + b v w
  addRight : ∀ u v w, b u (v + w) = b u v + b u w
  zeroAdd : (0 : K) + 0 = 0

/- In the application V=m/socle. Thus q(x*y)=0 says the mixed product
   lies in the socle. -/
theorem mixed_pairing_image (B : Pairing F V) (P : Projection F)
    (x y : M) (hx : P.p (F.pi x) = F.pi x)
    (hy : P.p (F.pi y) = 0) :
    B.q (x * y) = 0 := by
  apply B.separate
  intro v
  obtain ⟨z, hz⟩ := B.onto v
  rw [← hz, B.agree, mixed_triple P x y z hx hy, B.zeroLeft]

theorem mixed_socle [Zero M] (B : Pairing F V) (P : Projection F)
    (x y z : M) (hx : P.p (F.pi x) = F.pi x)
    (hy : P.p (F.pi y) = 0) (d : ∀ t v : M, B.q t = 0 → t * v = 0)
    : (x * y) * z = 0 :=
  d (x * y) z (mixed_pairing_image B P x y hx hy)

/- In particular all original pairings between products from
   different cubic summands vanish, not just cubic pairings. -/
theorem product_orthogonal (B : Pairing F V) (P : Projection F)
    (x t y z : M) (hx : P.p (F.pi x) = F.pi x)
    (hy : P.p (F.pi y) = 0) :
    B.b (B.q (x * t)) (B.q (y * z)) = 0 := by
  calc
    B.b (B.q (x * t)) (B.q (y * z))
        = F.ell ((x * t) * (y * z)) := B.agree _ _
    _ = F.ell (((x * t) * y) * z) := by rw [F.assoc (x * t) y z]
    _ = 0 := mixed_triple P (x * t) y z (fixed_product P x t hx) hy

def productSum (B : Pairing F V) (L : List (M × M)) : V :=
  L.foldr (fun w a => B.q (w.1 * w.2) + a) 0

theorem product_sum_left (B : Pairing F V) (P : Projection F)
    (L : List (M × M)) (hL : ∀ w ∈ L, P.p (F.pi w.1) = F.pi w.1)
    (y z : M) (hy : P.p (F.pi y) = 0) :
    B.b (productSum B L) (B.q (y * z)) = 0 := by
  induction L with
  | nil => exact B.zeroLeft _
  | cons w L ih =>
    have hw := hL w (List.mem_cons_self ..)
    have hh := ih (fun a ha => hL a (List.mem_cons_of_mem w ha))
    change B.b (B.q (w.1 * w.2) + productSum B L) (B.q (y * z)) = 0
    rw [B.addLeft, product_orthogonal B P w.1 w.2 y z hw hy, hh, B.zeroAdd]

theorem product_sums_orthogonal (B : Pairing F V) (P : Projection F)
    (L R : List (M × M)) (hL : ∀ w ∈ L, P.p (F.pi w.1) = F.pi w.1)
    (hR : ∀ w ∈ R, P.p (F.pi w.1) = 0) :
    B.b (productSum B L) (productSum B R) = 0 := by
  induction R with
  | nil => exact B.zeroRight _
  | cons w R ih =>
    have hw := hR w (List.mem_cons_self ..)
    have hh := ih (fun a ha => hR a (List.mem_cons_of_mem w ha))
    change B.b (productSum B L) (B.q (w.1 * w.2) + productSum B R) = 0
    rw [B.addRight, product_sum_left B P L hL w.1 w.2 hw, hh, B.zeroAdd]

end Cubic

#print axioms Cubic.transfer
#print axioms Cubic.fixed_product
#print axioms Cubic.radical_product
#print axioms Cubic.killed_product
#print axioms Cubic.mixed_triple
#print axioms Cubic.mixed_quotient
#print axioms Cubic.mixed_pairing_image
#print axioms Cubic.mixed_socle
#print axioms Cubic.product_orthogonal
#print axioms Cubic.productSum
#print axioms Cubic.product_sum_left
#print axioms Cubic.product_sums_orthogonal

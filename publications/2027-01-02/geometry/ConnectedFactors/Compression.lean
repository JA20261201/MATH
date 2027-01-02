import Std

/-!
Compression and matching of primitive projections. The field and vector
space operations enter only through the identities listed below. In the
application b is the perfect product pairing and c is the cubic tensor,
not merely its diagonal polynomial. The translation between projections
and algebra factors is not assumed to be formalized here.
-/

namespace Compression

structure Forms (V K : Type) [Zero V] [Add V] [Sub V] [Zero K] [Sub K] where
  act : K → V → V
  b : V → V → K
  c : V → V → V → K
  zeroAdd : ∀ x : V, 0 + x = x
  diff : ∀ a b : K, a - b = 0 ↔ a = b
  left : ∀ x y z, b (x - y) z = b x z - b y z
  right : ∀ x y z, b x (y - z) = b x y - b x z
  first : ∀ x y u v, c (x - y) u v = c x u v - c y u v
  separate : ∀ x y, (∀ z, b x z = b y z) → x = y
  isotropic : ∀ x y, (∀ u v, c x u v = 0) → (∀ u v, c y u v = 0) → b x y = 0

variable {V K : Type} [Zero V] [Add V] [Sub V] [Zero K] [Sub K]

structure Projection (F : Forms V K) where
  p : V → V
  zero : p 0 = 0
  add : ∀ x y, p (x + y) = p x + p y
  scale : ∀ a x, p (F.act a x) = F.act a (p x)
  idem : ∀ x, p (p x) = p x
  adj : ∀ x y, F.b (p x) y = F.b x (p y)
  second : ∀ x y z, F.c (p x) y z = F.c x (p y) z
  third : ∀ x y z, F.c (p x) y z = F.c x y (p z)

variable {F : Forms V K}

theorem commute_mod (P Q : Projection F) (x u v : V) :
    F.c (P.p (Q.p x) - Q.p (P.p x)) u v = 0 := by
  rw [F.first, F.diff]
  calc
    F.c (P.p (Q.p x)) u v = F.c (Q.p x) (P.p u) v := P.second _ _ _
    _ = F.c x (P.p u) (Q.p v) := Q.third _ _ _
    _ = F.c (P.p x) u (Q.p v) := (P.second _ _ _).symm
    _ = F.c (Q.p (P.p x)) u v := (Q.third _ _ _).symm

theorem deviation (P Q : Projection F) (x u v : V) :
    F.c (P.p (Q.p (P.p x)) - Q.p (P.p x)) u v = 0 := by
  have h := commute_mod P Q (P.p x) u v
  rw [P.idem] at h
  exact h

/- Pa-a and Pd-d are in the cubic radical. Their pairing vanishes.
   Pairing Pa-a with Pd also vanishes, by self-adjointness. -/
theorem sandwich (P Q R : Projection F) (x : V) :
    P.p (Q.p (P.p (R.p (P.p x)))) = P.p (Q.p (R.p (P.p x))) := by
  apply F.separate
  intro z
  let a := R.p (P.p x)
  let d := Q.p (P.p z)
  have h := F.isotropic (P.p a - a) (P.p d - d) (deviation P R x) (deviation P Q z)
  have k : F.b (P.p a - a) (P.p d) = 0 := by
    rw [F.left, F.diff, P.adj, P.idem]
  rw [F.right, F.diff, k] at h
  have e := h.symm
  rw [F.left, F.diff] at e
  rw [P.adj, P.adj, Q.adj, Q.adj]
  exact e

theorem compress_idem (P Q : Projection F) (x : V) :
    P.p (Q.p (P.p (P.p (Q.p (P.p x))))) = P.p (Q.p (P.p x)) := by
  rw [P.idem, sandwich P Q Q, Q.idem]

theorem compress_orthogonal (P Q R : Projection F) (h : ∀ v, Q.p (R.p v) = 0) (x : V) :
    P.p (Q.p (P.p (P.p (R.p (P.p x))))) = 0 := by
  rw [P.idem, sandwich P Q R, h, P.zero]

def compress (P Q : Projection F) : Projection F where
  p x := P.p (Q.p (P.p x))
  zero := by rw [P.zero, Q.zero, P.zero]
  add x y := by rw [P.add, Q.add, P.add]
  scale a x := by rw [P.scale, Q.scale, P.scale]
  idem := compress_idem P Q
  adj x y := by rw [P.adj, Q.adj, P.adj]
  second x y z := by rw [P.second, Q.second, P.second]
  third x y z := by rw [P.third, Q.third, P.third]

def Primitive (P : Projection F) : Prop :=
  (∃ x, P.p x ≠ 0) ∧ ∀ T : Projection F,
    (∀ x, P.p (T.p x) = T.p x) → (∀ x, T.p (P.p x) = T.p x) →
    (∀ x, T.p x = 0) ∨ (∀ x, T.p x = P.p x)

def Matches (P Q : Projection F) : Prop :=
  ∀ x, P.p (Q.p (P.p x)) = P.p x

theorem dichotomy (P Q : Projection F) (hP : Primitive P) :
    (∀ x, P.p (Q.p (P.p x)) = 0) ∨ Matches P Q := by
  apply hP.2 (compress P Q)
  · exact fun x => P.idem (Q.p (P.p x))
  · intro x
    change P.p (Q.p (P.p (P.p x))) = P.p (Q.p (P.p x))
    rw [P.idem]

theorem reverse_match (P Q : Projection F) (hP : Primitive P) (hQ : Primitive Q)
    (h : Matches P Q) : Matches Q P := by
  rcases dichotomy Q P hQ with h0 | h1
  · obtain ⟨x, hx⟩ := hP.1
    exfalso
    apply hx
    calc
      P.p x = P.p (Q.p (P.p x)) := (h x).symm
      _ = P.p (Q.p (P.p (Q.p (P.p x)))) := (congrArg P.p (congrArg Q.p (h x))).symm
      _ = 0 := by rw [h0, P.zero]
  · exact h1

def total (L : List (Projection F)) (x : V) : V :=
  L.foldr (fun Q a => Q.p x + a) 0

def Frame (L : List (Projection F)) : Prop :=
  L.Nodup ∧ (∀ Q ∈ L, Primitive Q) ∧ (∀ x, total L x = x) ∧
    ∀ Q ∈ L, ∀ R ∈ L, Q ≠ R → ∀ x, Q.p (R.p x) = 0

theorem total_zero (P : Projection F) (L : List (Projection F))
    (h : ∀ Q ∈ L, ∀ v, P.p (Q.p (P.p v)) = 0) (x : V) :
    P.p (total L (P.p x)) = 0 := by
  induction L with
  | nil => exact P.zero
  | cons Q t ih =>
    have hQ := h Q (List.mem_cons_self ..) x
    have ht := ih (fun R hr => h R (List.mem_cons_of_mem Q hr))
    change P.p (Q.p (P.p x) + total t (P.p x)) = 0
    rw [P.add, hQ, F.zeroAdd, ht]

theorem frame_exists (P : Projection F) (hP : Primitive P)
    (L : List (Projection F)) (hL : Frame L) : ∃ Q ∈ L, Matches P Q := by
  apply Classical.byContradiction
  intro h
  have allZero : ∀ Q ∈ L, ∀ v, P.p (Q.p (P.p v)) = 0 := by
    intro Q hQ
    exact (dichotomy P Q hP).resolve_right (fun m => h ⟨Q, hQ, m⟩)
  obtain ⟨x, hx⟩ := hP.1
  have e := total_zero P L allZero x
  rw [hL.2.2.1, P.idem] at e
  exact hx e

theorem frame_unique (P : Projection F) (hP : Primitive P)
    (L : List (Projection F)) (hL : Frame L)
    (Q R : Projection F) (hq : Q ∈ L) (hr : R ∈ L)
    (m : Matches P Q) (n : Matches P R) : Q = R := by
  apply Classical.byContradiction
  intro h
  obtain ⟨x, hx⟩ := hP.1
  have e := compress_orthogonal P Q R (hL.2.2.2 Q hq R hr h) x
  rw [n x, P.idem, m x] at e
  exact hx e

theorem match_frame (P : Projection F) (hP : Primitive P)
    (L : List (Projection F)) (hL : Frame L) :
    ∃ Q ∈ L, Matches P Q ∧ Matches Q P ∧ (∀ R ∈ L, Matches P R → R = Q) := by
  obtain ⟨Q, hq, m⟩ := frame_exists P hP L hL
  exact ⟨Q, hq, m, reverse_match P Q hP (hL.2.1 Q hq) m,
    fun R hr n => frame_unique P hP L hL R Q hr hq n m⟩

theorem inverse_on_image (P Q : Projection F) (h : Matches P Q)
    (x : V) (hx : P.p x = x) : P.p (Q.p x) = x := by
  have e := h x
  rw [hx] at e
  exact e

theorem preserve_b (P Q : Projection F) (h : Matches P Q)
    (x y : V) (hx : P.p x = x) (hy : P.p y = y) :
    F.b (Q.p x) (Q.p y) = F.b x y := by
  calc
    F.b (Q.p x) (Q.p y) = F.b x (Q.p y) := by rw [Q.adj, Q.idem]
    _ = F.b (P.p x) (Q.p y) := by rw [hx]
    _ = F.b x y := by rw [P.adj, inverse_on_image P Q h y hy]

theorem preserve_c (P Q : Projection F) (h : Matches P Q)
    (x y z : V) (hx : P.p x = x) (hz : P.p z = z) :
    F.c (Q.p x) (Q.p y) (Q.p z) = F.c x y z := by
  calc
    F.c (Q.p x) (Q.p y) (Q.p z) = F.c x (Q.p y) (Q.p z) := by rw [Q.second, Q.idem]
    _ = F.c (Q.p x) y (Q.p z) := (Q.second _ _ _).symm
    _ = F.c x y (Q.p z) := by rw [Q.third, Q.idem]
    _ = F.c (P.p x) y (Q.p z) := by rw [hx]
    _ = F.c x y z := by rw [P.third, inverse_on_image P Q h z hz]

end Compression

#print axioms Compression.commute_mod
#print axioms Compression.deviation
#print axioms Compression.sandwich
#print axioms Compression.compress_idem
#print axioms Compression.compress_orthogonal
#print axioms Compression.compress
#print axioms Compression.Primitive
#print axioms Compression.Matches
#print axioms Compression.dichotomy
#print axioms Compression.reverse_match
#print axioms Compression.total
#print axioms Compression.Frame
#print axioms Compression.total_zero
#print axioms Compression.frame_exists
#print axioms Compression.frame_unique
#print axioms Compression.match_frame
#print axioms Compression.inverse_on_image
#print axioms Compression.preserve_b
#print axioms Compression.preserve_c

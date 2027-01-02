import Std

/-!
Homology of successive regular quotients in characteristic two.
All spaces are arbitrary. A quotient step C_i -> C_{i+1} has
kernel the image of q_i on C_i. The comparison f_i on C_0 need only
agree with q_i on images of cycles modulo boundaries.
The proofs below use no long exact sequence as input.
-/

namespace MaximalLocus

variable {C : Nat → Type} [∀ i, Zero (C i)] [∀ i, Add (C i)]
variable (D : ∀ i, C i → C i) (p : ∀ i, C i → C (i+1))
variable (q : ∀ i, C i → C i) (f : Nat → C 0 → C 0)

/-- The composite quotient on terms. -/
def project : ∀ i, C 0 → C i
  | 0, x => x
  | i+1, x => p i (project i x)

/-- Membership in boundaries plus the images of the first n operators
on cycles of C_0. In characteristic two subtraction is addition. -/
def generated : Nat → C 0 → Prop
  | 0, x => ∃ v, D 0 v = x
  | i+1, x => ∃ t, D 0 t = 0 ∧ generated i (x + f i t)

/-- The two assertions specifying the quotient isomorphism: all cycles
lift, and the inverse image of the boundaries among cycles is exactly
the relation submodule. -/
def comparison (i : Nat) : Prop :=
  (∀ y, D i y = 0 → ∃ x, D 0 x = 0 ∧ project p i x = y) ∧
  (∀ x, D 0 x = 0 → ((∃ y, D i y = project p i x) ↔ generated D f i x))

theorem cancel {X : Type} [Zero X] [Add X]
    (assoc : ∀ x y z : X, (x + y) + z = x + (y + z))
    (dup : ∀ x : X, x + x = 0) (unit : ∀ x : X, x + 0 = x)
    (x y : X) : (x + y) + y = x := by
  rw [assoc, dup, unit]

/-- Translation by a boundary preserves membership in the boundaries. -/
theorem shift {X : Type} [Zero X] [Add X]
    (assoc : ∀ x y z : X, (x + y) + z = x + (y + z))
    (dup : ∀ x : X, x + x = 0) (unit : ∀ x : X, x + 0 = x)
    (d : X → X) (lin : ∀ a b, d (a + b) = d a + d b)
    (x u : X) :
    (∃ v, d v = x + d u) ↔ ∃ v, d v = x := by
  constructor
  · rintro ⟨v, hv⟩
    exact ⟨v + u, by rw [lin, hv, cancel assoc dup unit]⟩
  · rintro ⟨v, hv⟩
    exact ⟨v + u, by rw [lin, hv]⟩

/-- Lift a cycle through a term quotient, by correcting a lift by qz. -/
theorem lift_cycle {X Y : Type} [Zero X] [Add X] [Zero Y] [Add Y]
    (dup : ∀ x : X, x + x = 0) (unit : ∀ y : Y, y + 0 = y)
    (d : X → X) (e : Y → Y) (r : X → X) (π : X → Y)
    (lin : ∀ a b, d (a+b) = d a + d b)
    (add : ∀ a b, π (a+b) = π a + π b)
    (square : ∀ x, d (d x) = 0)
    (chain : ∀ x, π (d x) = e (π x)) (comm : ∀ x, d (r x) = r (d x))
    (inj : ∀ x, r x = 0 → x = 0)
    (onto : ∀ y, ∃ x, π x = y)
    (ker : ∀ x, π x = 0 ↔ ∃ y, r y = x)
    (injH : ∀ y, d y = 0 → (∃ b, d b = r y) → ∃ z, d z = y)
    (y : Y) (hy : e y = 0) : ∃ x, d x = 0 ∧ π x = y := by
  obtain ⟨a, ha⟩ := onto y
  obtain ⟨b, hb⟩ := (ker (d a)).mp (by rw [chain, ha, hy])
  have db := inj (d b) (by rw [← comm, hb, square])
  obtain ⟨c, hc⟩ := injH b db ⟨a, hb.symm⟩
  have killed := (ker (r c)).mpr ⟨c, rfl⟩
  exact ⟨a + r c, by rw [lin, comm, hc, hb, dup], by rw [add, killed, unit, ha]⟩

/-- For a cycle, becoming a boundary downstairs is precisely being
in the image of r modulo boundaries upstairs. -/
theorem kernel_cycle {X Y : Type} [Zero X] [Add X] [Zero Y] [Add Y]
    (assoc : ∀ x y z : X, (x + y) + z = x + (y + z))
    (dup : ∀ x : X, x + x = 0)
    (left : ∀ x : X, 0 + x = x)
    (twice : ∀ y : Y, y + y = 0) (right : ∀ y : Y, y + 0 = y)
    (d : X → X) (e : Y → Y) (r : X → X) (π : X → Y)
    (lin : ∀ a b, d (a+b) = d a + d b)
    (add : ∀ a b, π (a+b) = π a + π b)
    (square : ∀ x, d (d x) = 0)
    (chain : ∀ x, π (d x) = e (π x)) (comm : ∀ x, d (r x) = r (d x))
    (inj : ∀ x, r x = 0 → x = 0)
    (onto : ∀ y, ∃ x, π x = y)
    (ker : ∀ x, π x = 0 ↔ ∃ y, r y = x)
    (x : X) (hx : d x = 0) :
    (∃ y, e y = π x) ↔ ∃ t, d t = 0 ∧ ∃ b, d b = x + r t := by
  constructor
  · rintro ⟨y, hy⟩
    obtain ⟨b, hb⟩ := onto y
    obtain ⟨t, ht⟩ := (ker (x + d b)).mp (by rw [add, chain, hb, hy, twice])
    have dt := inj (d t) (by rw [← comm, ht, lin, square, hx, dup])
    have k : r t = x + d b := ht
    have h : d b = x + r t := by
      rw [k, ← assoc, dup, left]
    exact ⟨t, dt, b, h⟩
  · rintro ⟨t, _, b, hb⟩
    have killed := (ker (r t)).mpr ⟨t, rfl⟩
    exact ⟨π b, by rw [← chain, hb, add, killed, right]⟩


omit [∀ i, Zero (C i)] in
theorem project_add
    (n : Nat) (lin : ∀ i, i < n → ∀ a b, p i (a+b) = p i a + p i b)
    (x y : C 0) : project p n (x+y) = project p n x + project p n y := by
  induction n with
  | zero => rfl
  | succ i ih =>
    rw [project, project, project, ih (fun j hj => lin j (Nat.lt_succ_of_lt hj)),
      lin i (Nat.lt_succ_self _)]

omit [∀ i, Add (C i)] in
theorem project_cycle
    (n : Nat) (chain : ∀ i, i < n → ∀ x, p i (D i x) = D (i+1) (p i x))
    (zero : ∀ i, i < n → p i 0 = 0)
    (x : C 0) (hx : D 0 x = 0) : D n (project p n x) = 0 := by
  induction n with
  | zero => exact hx
  | succ i ih =>
    rw [project, ← chain i (Nat.lt_succ_self _),
      ih (fun j hj => chain j (Nat.lt_succ_of_lt hj))
         (fun j hj => zero j (Nat.lt_succ_of_lt hj)), zero i (Nat.lt_succ_self _)]

/-- Inductive descent. The regularity hypothesis is solely on the
initial cycles modulo the preceding f-relations, not on the unknown
homology of any subsequent complex. -/
theorem successive_quotients (n : Nat)
    (assoc : ∀ i, ∀ x y z : C i, (x + y) + z = x + (y + z))
    (dup : ∀ i, ∀ x : C i, x + x = 0)
    (unit : ∀ i, ∀ x : C i, x + 0 = x)
    (left : ∀ i, ∀ x : C i, 0 + x = x)
    (lin : ∀ i a b, D i (a+b) = D i a + D i b)
    (square : ∀ i x, D i (D i x) = 0)
    (add : ∀ i, i < n → ∀ a b, p i (a+b) = p i a + p i b)
    (zero : ∀ i, i < n → p i 0 = 0)
    (chain : ∀ i, i < n → ∀ x, p i (D i x) = D (i+1) (p i x))
    (comm : ∀ i, i < n → ∀ x, D i (q i x) = q i (D i x))
    (inj : ∀ i, i < n → ∀ x, q i x = 0 → x = 0)
    (onto : ∀ i, i < n → ∀ y, ∃ x, p i x = y)
    (ker : ∀ i, i < n → ∀ x, p i x = 0 ↔ ∃ y, q i y = x)
    (cycles : ∀ i, i < n → ∀ t, D 0 t = 0 → D 0 (f i t) = 0)
    (reduce : ∀ i, i < n → ∀ t, D 0 t = 0 →
        ∃ u, project p i (f i t) = q i (project p i t) + D i u)
    (regular : ∀ i, i < n → ∀ t, D 0 t = 0 →
        generated D f i (f i t) → generated D f i t) :
    comparison D p f n := by
  induction n with
  | zero => exact ⟨fun y hy => ⟨y, hy, rfl⟩, fun _ _ => Iff.rfl⟩
  | succ i ih =>
    have step := Nat.lt_succ_self i
    have less : ∀ j, j < i → j < i+1 := fun _ hj => Nat.lt_succ_of_lt hj
    have hi := ih (fun j hj => add j (less j hj)) (fun j hj => zero j (less j hj))
      (fun j hj => chain j (less j hj)) (fun j hj => comm j (less j hj))
      (fun j hj => inj j (less j hj)) (fun j hj => onto j (less j hj))
      (fun j hj => ker j (less j hj)) (fun j hj => cycles j (less j hj))
      (fun j hj => reduce j (less j hj)) (fun j hj => regular j (less j hj))
    obtain ⟨lift, relation⟩ := hi
    have injH : ∀ y, D i y = 0 → (∃ b, D i b = q i y) → ∃ z, D i z = y := by
      intro y hy hb
      obtain ⟨t, ht, hty⟩ := lift y hy
      rw [← hty] at hb ⊢
      apply (relation t ht).mpr
      apply regular i step t ht
      apply (relation _ (cycles i step t ht)).mp
      obtain ⟨u, hu⟩ := reduce i step t ht
      rw [hu]
      exact (shift (assoc i) (dup i) (unit i) (D i) (lin i) _ u).mpr hb
    constructor
    · intro y hy
      obtain ⟨v, hv, hvy⟩ := lift_cycle (dup i) (unit (i+1)) (D i) (D (i+1))
        (q i) (p i) (lin i) (add i step) (square i) (chain i step)
        (comm i step) (inj i step) (onto i step) (ker i step) injH y hy
      obtain ⟨x, hx, hxv⟩ := lift v hv
      exact ⟨x, hx, by rw [project, hxv, hvy]⟩
    · intro x hx
      have pc := project_cycle D p i (fun j hj => chain j (less j hj))
        (fun j hj => zero j (less j hj))
      have equiv (t : C 0) (ht : D 0 t = 0) :
          (∃ b, D i b = project p i x + q i (project p i t)) ↔
          generated D f i (x + f i t) := by
        have hxt : D 0 (x + f i t) = 0 := by rw [lin, hx, cycles i step t ht, dup]
        obtain ⟨u, hu⟩ := reduce i step t ht
        rw [← relation _ hxt, project_add p i (fun j hj => add j (less j hj)),
          hu, ← assoc i, shift (assoc i) (dup i) (unit i) (D i) (lin i)]
      rw [project, kernel_cycle (assoc i) (dup i) (left i) (dup (i+1)) (unit (i+1))
        (D i) (D (i+1)) (q i) (p i) (lin i) (add i step) (square i)
        (chain i step) (comm i step) (inj i step) (onto i step)
        (ker i step) _ (pc x hx), generated]
      constructor
      · rintro ⟨v, hv, hb⟩
        obtain ⟨t, ht, htv⟩ := lift v hv
        rw [← htv] at hb
        exact ⟨t, ht, (equiv t ht).mp hb⟩
      · rintro ⟨t, ht, hrel⟩
        exact ⟨project p i t, pc t ht, (equiv t ht).mpr hrel⟩

end MaximalLocus
#print axioms MaximalLocus.project
#print axioms MaximalLocus.generated
#print axioms MaximalLocus.comparison
#print axioms MaximalLocus.cancel
#print axioms MaximalLocus.shift
#print axioms MaximalLocus.lift_cycle
#print axioms MaximalLocus.kernel_cycle
#print axioms MaximalLocus.project_add
#print axioms MaximalLocus.project_cycle
#print axioms MaximalLocus.successive_quotients

import Std

/- C328, lem:strings. Zero-based columns. Use I as the finite set of
   strings, rows its enumeration, M the ambient additive space.
   Only the indicated laws of a linear relation are needed. -/
namespace Strings

structure System (k M I : Type) [Zero k] [Zero M] [Add M] [Neg M] where
  smul : k → M → M
  R : M → M → Prop
  W : M → Prop
  az : ∀ x : M, x + 0 = x
  za : ∀ x : M, 0 + x = x
  an : ∀ x : M, x + -x = 0
  smZero : ∀ c, smul c 0 = 0
  zeroSm : ∀ v, smul 0 v = 0
  rz : R 0 0
  ra : ∀ {x y u v}, R x y → R u v → R (x + u) (y + v)
  rn : ∀ {x y}, R x y → R (-x) (-y)
  rs : ∀ c {x y}, R x y → R (smul c x) (smul c y)
  wz : W 0
  wb : ∀ {x}, W x → R 0 x
  rows : List I
  len : I → Nat
  a : I → Nat → M
  start : ∀ i, R 0 (a i 0)
  next : ∀ i j, j+1 < len i → R (a i j) (a i (j+1))

variable {k M I : Type} [Zero k] [Zero M] [Add M] [Neg M] (D : System k M I)

def reach : Nat → M → Prop
  | 0, x => x = 0
  | n+1, x => ∃ y, D.R x y ∧ reach n y

theorem step (n : Nat) (x : M) (h : reach D n x) : reach D (n+1) x := by
  induction n generalizing x with
  | zero =>
    change x = 0 at h
    subst x
    exact ⟨0, D.rz, rfl⟩
  | succ n ih =>
    obtain ⟨y, r, v⟩ := h
    exact ⟨y, r, ih y v⟩

theorem mono {n m : Nat} {x : M} (h : n ≤ m) (v : reach D n x) : reach D m x := by
  induction h with
  | refl => exact v
  | step _ ih => exact step D _ x ih

def combo (c : I → k) (x : I → M) : List I → M
  | [] => 0
  | i :: l => D.smul (c i) (x i) + combo c x l

theorem vanish (c : I → k) (x : I → M) (l : List I)
    (h : ∀ i ∈ l, D.smul (c i) (x i) = 0) : combo D c x l = 0 := by
  induction l with
  | nil => rfl
  | cons i l ih =>
    rw [combo, h i (by simp), D.za]
    exact ih (fun j hj => h j (List.mem_cons_of_mem _ hj))

def head (c : I → k) := combo D c (fun i => D.a i 0) D.rows

def Valid (c : Nat → I → k) := ∀ j i, D.len i ≤ j → c j i = 0

def cell (t j : Nat) (i : I) := if t ≤ j then D.a i (j-t) else 0

def total (c : Nat → I → k) (t : Nat) : Nat → M
  | 0 => 0
  | m+1 => combo D (c m) (cell D t m) D.rows + total c t m

theorem column {c : Nat → I → k} (hc : Valid D c) (t j : Nat) (l : List I) :
    D.R (combo D (c j) (cell D (t+1) j) l) (combo D (c j) (cell D t j) l) := by
  induction l with
  | nil => exact D.rz
  | cons i l ih =>
    apply D.ra _ ih
    by_cases h : D.len i ≤ j
    · rw [hc j i h, D.zeroSm, D.zeroSm]
      exact D.rz
    apply D.rs
    by_cases ht : j < t
    · rw [cell, cell, ite_eq_right (by omega), ite_eq_right (by omega)]
      exact D.rz
    by_cases he : j = t
    · subst j
      simpa [cell, show ¬ t+1 ≤ t by omega] using D.start i
    have e : j-t = (j-(t+1))+1 := by omega
    rw [cell, cell, ite_eq_left (by omega), ite_eq_left (by omega), e]
    exact D.next i _ (by omega)

theorem pair {c : Nat → I → k} (hc : Valid D c) (t n : Nat) :
    D.R (total D c (t+1) n) (total D c t n) := by
  induction n with
  | zero => exact D.rz
  | succ n ih => exact D.ra (column D hc t n D.rows) ih

theorem empty (c : Nat → I → k) (t n : Nat) (h : n ≤ t) :
    total D c t n = 0 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [total, ih (by omega), D.az]
    apply vanish
    intro i _
    rw [cell, ite_eq_right (by omega), D.smZero]

theorem top (c : Nat → I → k) (n : Nat) : total D c n (n+1) = head D (c n) := by
  rw [total, empty D c n n (by omega), D.az]
  have eq : cell D n n = fun i => D.a i 0 := by funext i; simp [cell]
  rw [eq, head]

theorem positive {c : Nat → I → k} (hc : Valid D c) (n : Nat)
    (h : D.W (total D c 0 n)) (t : Nat) : reach D (t+1) (total D c (t+1) n) := by
  induction t with
  | zero =>
    have z := D.ra (pair D hc 0 n) (D.rn (D.wb h))
    have negzero : -(0:M) = 0 := by rw [← D.za (-0), D.an]
    rw [negzero, D.az, D.an] at z
    exact ⟨0, z, rfl⟩
  | succ t ih => exact ⟨_, pair D hc (t+1) n, ih⟩

/-- Independence hypothesis only on first entries. Column j in this
    file corresponds to position j+1 in the statement. -/
def Firsts (j d : Nat) := ∀ b : I → k, (∀ i, D.len i ≤ j → b i = 0) →
    (∃ w v, D.W w ∧ reach D d v ∧ head D b = w + v) → ∀ i ∈ D.rows, b i = 0

theorem lastZero (adapt : ∀ j, Firsts D j j) {c : Nat → I → k}
    (hc : Valid D c) (n : Nat) (h : D.W (total D c 0 (n+1))) :
    ∀ i ∈ D.rows, c n i = 0 := by
  apply adapt n _ (hc n)
  cases n with
  | zero =>
    rw [top] at h
    exact ⟨_, 0, h, rfl, (D.az _).symm⟩
  | succ n =>
    have p := positive D hc _ h n
    rw [top] at p
    exact ⟨0, _, D.wz, p, (D.za _).symm⟩

theorem elimination (adapt : ∀ j, Firsts D j j) {c : Nat → I → k}
    (hc : Valid D c) (n : Nat) (h : D.W (total D c 0 n)) :
    ∀ j, j < n → ∀ i ∈ D.rows, c j i = 0 := by
  induction n with
  | zero => intro j hj; omega
  | succ n ih =>
    have hz := lastZero D adapt hc n h
    intro j hj
    by_cases e : j = n
    · subst j; exact hz
    have van : combo D (c n) (cell D 0 n) D.rows = 0 := by
      apply vanish
      intro i hi
      rw [hz i hi, D.zeroSm]
    rw [total, van, D.za] at h
    exact ih h j (by omega)

def pad (C : (i : I) → Fin (D.len i) → k) (j : Nat) (i : I) :=
  if h : j < D.len i then C i ⟨j,h⟩ else 0

/-- Lemma lem:strings, with one coefficient per actual entry. -/
theorem independent (adapt : ∀ j, Firsts D j j)
    (height : Nat) (bound : ∀ i ∈ D.rows, D.len i ≤ height)
    (C : (i : I) → Fin (D.len i) → k) (h : D.W (total D (pad D C) 0 height)) :
    ∀ i ∈ D.rows, ∀ j, C i j = 0 := by
  have valid : Valid D (pad D C) := by
    intro j i hj
    simp [pad, show ¬ j < D.len i by omega]
  intro i hi j
  have hj := Nat.lt_of_lt_of_le j.isLt (bound i hi)
  simpa [pad, j.isLt] using elimination D adapt valid height h j.val hj i hi

/-- Odd-depth adaptation alone suffices (take W = {0} in the Klein case). -/
theorem klein (odd : ∀ t, Firsts D (2*t) (2*t+1))
    (height : Nat) (bound : ∀ i ∈ D.rows, D.len i ≤ height)
    (C : (i : I) → Fin (D.len i) → k) (h : total D (pad D C) 0 height = 0) :
    ∀ i ∈ D.rows, ∀ j, C i j = 0 := by
  apply independent D _ height bound C (by rw [h]; exact D.wz)
  intro j b hs hv
  obtain ⟨w, v, hw, hr, he⟩ := hv
  apply odd (j/2) b (fun i hi => hs i (by omega))
  exact ⟨w, v, hw, mono D (by omega) hr, he⟩

end Strings
#print axioms Strings.reach
#print axioms Strings.step
#print axioms Strings.mono
#print axioms Strings.combo
#print axioms Strings.vanish
#print axioms Strings.head
#print axioms Strings.Valid
#print axioms Strings.cell
#print axioms Strings.total
#print axioms Strings.column
#print axioms Strings.pair
#print axioms Strings.empty
#print axioms Strings.top
#print axioms Strings.positive
#print axioms Strings.Firsts
#print axioms Strings.lastZero
#print axioms Strings.elimination
#print axioms Strings.pad
#print axioms Strings.independent
#print axioms Strings.klein

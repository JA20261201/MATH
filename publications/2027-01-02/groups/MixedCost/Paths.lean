import Std

/- Abstract path peeling. The additive and scalar laws used are supplied
   explicitly, rather than importing a vector-space library. Indices i
   enumerate the finite head basis. Positions j are one-based. -/
namespace Paths
variable {K A : Type} [Zero K] [Zero A] [Add A]
structure Model (K A : Type) [Zero K] [Zero A] [Add A] where
  smul : K → A → A
  smulZero : ∀ c, smul c 0 = 0
  zeroSmul : ∀ x, smul 0 x = 0
  zeroAdd : ∀ x : A, 0+x=x
  addZero : ∀ x : A, x+0=x
  rel : A → A → Prop
  relZero : rel 0 0
  relAdd : ∀ {x y z w}, rel x y → rel z w → rel (x+z) (y+w)
  relScale : ∀ c {x y}, rel x y → rel (smul c x) (smul c y)

variable (m : Model K A)
def stage : Nat → A → Prop
  | 0, x => x = 0
  | t+1, x => ∃ y, m.rel x y ∧ stage t y

variable (z : Nat → Nat → A) (len : Nat → Nat)
def pad (i j k : Nat) : A :=
  if k < j ∧ j ≤ len i then z i (j-k) else 0

theorem padEdge
    (incoming : ∀ i, m.rel 0 (z i 1))
    (step : ∀ i t, 1 ≤ t → t < len i → m.rel (z i t) (z i (t+1)))
    (i j k : Nat) :
    m.rel (pad z len i j (k+1)) (pad z len i j k) := by
  by_cases h : j ≤ len i
  · by_cases h1 : k+1 < j
    · have h2 : k < j := by omega
      simp only [pad, h, h1, h2, and_self, ite_true]
      have ht : 1 ≤ j-(k+1) := by omega
      have hl : j-(k+1) < len i := by omega
      have he : j-k = (j-(k+1))+1 := by omega
      rw [he]
      exact step i _ ht hl
    · by_cases h2 : k < j
      · have he : j-k=1 := by omega
        simp [pad, h, h1, h2, he, incoming]
      · simp [pad, h, h1, h2, m.relZero]
  · simp [pad, h, m.relZero]

/- Sums over the head index. -/
def row (c : Nat → Nat → K) (j k : Nat) : Nat → A
  | 0 => 0
  | i+1 => row c j k i + m.smul (c i j) (pad z len i j k)

theorem rowEdge (c : Nat → Nat → K) (j k n : Nat)
    (h : ∀ i, m.rel (pad z len i j (k+1)) (pad z len i j k)) :
    m.rel (row m z len c j (k+1) n) (row m z len c j k n) := by
  induction n with
  | zero => exact m.relZero
  | succ n ih => exact m.relAdd ih (m.relScale (c n j) (h n))

theorem rowZero (c : Nat → Nat → K) (j k n : Nat)
    (h : ∀ i, i<n → m.smul (c i j) (pad z len i j k) = 0) :
    row m z len c j k n = 0 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [row, ih (fun i hi => h i (by omega)), h n (by omega), m.addZero]

/- Sum of the columns, from position one up to d. -/
def total (c : Nat → Nat → K) (n k : Nat) : Nat → A
  | 0 => 0
  | d+1 => total c n k d + row m z len c (d+1) k n

theorem totalEdge (c : Nat → Nat → K) (n k d : Nat)
    (h : ∀ i j, m.rel (pad z len i j (k+1)) (pad z len i j k)) :
    m.rel (total m z len c n (k+1) d) (total m z len c n k d) := by
  induction d with
  | zero => exact m.relZero
  | succ d ih =>
    exact m.relAdd ih (rowEdge m z len c (d+1) k n (fun i => h i (d+1)))

theorem rewind (v : Nat → A) (h : ∀ k, m.rel (v (k+1)) (v k))
    (h0 : v 0 = 0) (t : Nat) : stage m t (v t) := by
  induction t with
  | zero => exact h0
  | succ t ih => exact ⟨v t, h t, ih⟩

theorem totalZero (c : Nat → Nat → K) (n k d : Nat) (h : d ≤ k) :
    total m z len c n k d = 0 := by
  induction d with
  | zero => rfl
  | succ d ih =>
    rw [total, ih (by omega)]
    rw [rowZero m z len c (d+1) k n]
    · exact m.zeroAdd 0
    · intro i _
      have hk : ¬ k < d+1 := by omega
      simp [pad, hk, m.smulZero]

/- Independent heads modulo their surviving stage, supplied in its exact
   finite-sum form. A coefficient on a missing path position is zero. -/
theorem peel (c : Nat → Nat → K) (n d : Nat)
    (incoming : ∀ i, m.rel 0 (z i 1))
    (step : ∀ i t, 1 ≤ t → t < len i → m.rel (z i t) (z i (t+1)))
    (heads : ∀ j, 1≤j → stage m (j-1) (row m z len c j (j-1) n) →
        ∀ i, i<n → c i j = 0)
    (h0 : total m z len c n 0 d = 0) :
    ∀ i j, i<n → 1≤j → j≤d → c i j=0 := by
  induction d with
  | zero => omega
  | succ d ih =>
    have hv : stage m d (total m z len c n d (d+1)) :=
      rewind m (fun k => total m z len c n k (d+1))
        (fun k => totalEdge m z len c n k (d+1)
          (fun i j => padEdge m z len incoming step i j k)) h0 d
    rw [total, totalZero m z len c n d d (by omega), m.zeroAdd] at hv
    have hc : ∀ i, i<n → c i (d+1)=0 :=
      heads (d+1) (by omega) (by simpa using hv)
    have hz : row m z len c (d+1) 0 n = 0 :=
      rowZero m z len c (d+1) 0 n (fun i hi => by rw [hc i hi, m.zeroSmul])
    rw [total, hz, m.addZero] at h0
    intro i j hi hj hle
    by_cases ht : j=d+1
    · simpa [ht] using hc i hi
    · exact ih h0 i j hi hj (by omega)

#print axioms Paths.stage
#print axioms Paths.pad
#print axioms Paths.padEdge
#print axioms Paths.row
#print axioms Paths.rowEdge
#print axioms Paths.rowZero
#print axioms Paths.total
#print axioms Paths.totalEdge
#print axioms Paths.rewind
#print axioms Paths.totalZero
#print axioms Paths.peel
end Paths

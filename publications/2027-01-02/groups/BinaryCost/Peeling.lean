import Std

/- The padded sum primitives below adapt the companion MixedCost / Paths.lean.
   Here the ambient space is the direct sum of the two alternating spaces.
   The single relation combines D and G; a lag of one means a final edge
   from a B entry to zero. The argument handles endpoint lags and the
   distinction between transported and original odd heads. The additive and scalar laws used are supplied
   explicitly, rather than importing a vector-space library. Indices i
   enumerate the finite head basis. Positions j are one-based. -/
namespace Peeling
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
    (lag : Nat) (h0 : stage m lag (v 0)) (t : Nat) : stage m (lag+t) (v t) := by
  induction t with
  | zero => exact h0
  | succ t ih => rw [← Nat.add_assoc]; exact ⟨v t, h t, ih⟩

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

theorem grows {s t : Nat} {x : A} (hs : stage m s x) (h : s ≤ t) :
    stage m t x := by
  have step : ∀ d y, stage m d y → stage m (d+1) y := by
    intro d
    induction d with
    | zero =>
      intro y hy
      change y = 0 at hy
      exact ⟨0, by rw [hy]; exact m.relZero, rfl⟩
    | succ d ih =>
      intro y hy
      obtain ⟨w, e, f⟩ := hy
      exact ⟨w, e, ih w f⟩
  induction h with
  | refl => exact hs
  | step _ ih => exact step _ _ ih

/- side = 1 for odd heads in B, 0 for even heads in A.
   The end is in A when lag is 0, and in B when lag is 1.
   life = 0 means persistent. len counts the actual prefix retained,
   which may be shorter than the largest possible prefix. -/
def sample (side t : Nat) := if side = 1 then 2*t+1 else 2*t+2

def inspectAt (steps : Nat) := (steps-1)/2

theorem covers (steps : Nat) :
    steps ≤ sample (steps%2) (inspectAt steps) := by
  unfold sample inspectAt
  split <;> omega

theorem survives (j lag side life keep : Nat)
    (hj : 1 ≤ j) (hl : lag ≤ 1) (hk : j ≤ keep)
    (hp : side = (lag+(j-1))%2)
    (hc : life ≠ 0 → keep ≤ 2*life+(1-side)) :
    life = 0 ∨ inspectAt (lag+(j-1)) < life := by
  by_cases h : life = 0
  · exact Or.inl h
  · have := hc h
    unfold inspectAt
    omega

/- A probe separates one head among the heads allowed at column j.
   This is the quotient-coordinate hypothesis, not independence of
   the path entries. At stage zero only unshifted heads are tested.
   Shifted odd heads need agree with their block labels only in O₁.
   The test may use the entire ambient space by linear extension. -/
variable [Add K]
variable (side life : Nat → Nat) (shifted : Nat → Prop)

def probes (n lag : Nat) : Prop :=
  ∀ (j t i : Nat), 1 ≤ j → i < n → j ≤ len i → side i = (lag+(j-1))%2 →
    (life i = 0 ∨ t < life i) → (shifted i → 1 ≤ t) →
    ∃ f : A → K, f 0 = 0 ∧ (∀ x y, f (x+y) = f x + f y) ∧
      (∀ x, stage m (sample (side i) t) x → f x = 0) ∧
      (∀ k, k < n → j ≤ len k → side k = side i →
        (shifted k → 1 ≤ t) → ∀ a,
        f (m.smul a (z k 1)) = if k = i then a else 0)

def supported (c : Nat → Nat → K) (n lag : Nat) : Prop :=
  ∀ i j, i < n → 1 ≤ j → c i j ≠ 0 →
      j ≤ len i ∧ side i = (lag+(j-1))%2

theorem readRow (c : Nat → Nat → K) (n lag j i t : Nat)
    (ladd : ∀ a : K, 0+a=a) (radd : ∀ a : K, a+0=a)
    (tests : probes m z len side life shifted n lag)
    (support : supported len side c n lag)
    (hj : 1 ≤ j) (hi : i < n) (active : c i j ≠ 0)
    (survive : life i = 0 ∨ t < life i)
    (ready : ∀ k, k < n → c k j ≠ 0 → shifted k → 1 ≤ t)
    (vanish : stage m (sample (side i) t) (row m z len c j (j-1) n)) :
    False := by
  obtain ⟨le,par⟩ := support i j hi hj active
  obtain ⟨f,fz,fa,fv,ft⟩ := tests j t i hj hi le par survive (ready i hi active)
  have read : ∀ k, k ≤ n →
      f (row m z len c j (j-1) k) = if i < k then c i j else 0 := by
    intro k
    induction k with
    | zero => intro _; simp [row, fz]
    | succ k ih =>
      intro hk
      have hk' : k < n := by omega
      have term : f (m.smul (c k j) (pad z len k j (j-1))) =
          if k = i then c k j else 0 := by
        by_cases a : c k j = 0
        · simp [a, m.zeroSmul, fz]
        · obtain ⟨ok,eq⟩ := support k j hk' hj a
          have pad1 : pad z len k j (j-1) = z k 1 := by
            simp [pad, ok, show j-1 < j by omega, show j-(j-1)=1 by omega]
          rw [pad1]
          exact ft k hk' ok (eq.trans par.symm) (ready k hk' a) _
      rw [row, fa, ih (by omega), term]
      by_cases eq : k = i
      · subst k; simp [ladd]
      · rw [ite_eq_right eq, radd]; congr 1; exact propext (by omega)
  have r := read n (Nat.le_refl n)
  rw [ite_eq_left hi, fv _ vanish] at r
  exact active r.symm

/- For a leading column, first eliminate transported odd heads,
   projecting even a one-step zero witness through to O₁. Then apply
   the stage originally warranted by the position, including O₀ for
   a length-one original odd head. -/
theorem noColumn (c : Nat → Nat → K) (n lag : Nat)
    (ladd : ∀ a : K, 0+a=a) (radd : ∀ a : K, a+0=a)
    (tests : probes m z len side life shifted n lag)
    (support : supported len side c n lag)
    (limits : ∀ i, i<n → life i ≠ 0 → len i ≤ 2*life i+(1-side i))
    (back : ∀ i, i<n → shifted i → life i = 0 ∨ 2 ≤ life i)
    (hl : lag ≤ 1) (j : Nat) (hj : 1 ≤ j)
    (vanish : stage m (lag+(j-1)) (row m z len c j (j-1) n)) :
    ∀ i, i<n → c i j = 0 := by
  let t := inspectAt (lag+(j-1))
  have live : ∀ i, i<n → c i j ≠ 0 → life i = 0 ∨ t < life i := by
    intro i hi a
    obtain ⟨ok,par⟩ := support i j hi hj a
    exact survives j lag _ _ _ hj hl ok par (limits i hi)
  have lifted : ∀ i, i<n → c i j ≠ 0 → ∀ u, t ≤ u →
      stage m (sample (side i) u) (row m z len c j (j-1) n) := by
    intro i hi a u hu
    apply grows m vanish
    rw [(support i j hi hj a).2]
    apply Nat.le_trans (covers _)
    unfold sample
    change inspectAt (lag+(j-1)) ≤ u at hu
    split <;> omega
  have old : ∀ i, i<n → c i j ≠ 0 → ¬shifted i := by
    intro i hi a hs
    have hb := back i hi hs
    have h := live i hi a
    exact readRow m z len side life shifted c n lag j i (max t 1)
      ladd radd tests support hj hi a (by omega) (by intros; omega)
      (lifted i hi a _ (by omega))
  intro i hi
  exact Classical.byContradiction fun a =>
    readRow m z len side life shifted c n lag j i t ladd radd tests support
      hj hi a (live i hi a) (fun k hk ak hs => False.elim (old k hk ak hs))
      (lifted i hi a t (Nat.le_refl t))

theorem independent (c : Nat → Nat → K) (n lag d : Nat)
    (incoming : ∀ i, m.rel 0 (z i 1))
    (step : ∀ i t, 1 ≤ t → t < len i → m.rel (z i t) (z i (t+1)))
    (ladd : ∀ a : K, 0+a=a) (radd : ∀ a : K, a+0=a)
    (tests : probes m z len side life shifted n lag)
    (support : supported len side c n lag)
    (limits : ∀ i, i<n → life i ≠ 0 → len i ≤ 2*life i+(1-side i))
    (back : ∀ i, i<n → shifted i → life i = 0 ∨ 2 ≤ life i)
    (hl : lag ≤ 1)
    (loss : stage m lag (total m z len c n 0 d)) :
    ∀ i j, i<n → 1≤j → j≤d → c i j=0 := by
  induction d with
  | zero => omega
  | succ d ih =>
    have hv : stage m (lag+d) (total m z len c n d (d+1)) :=
      rewind m (fun k => total m z len c n k (d+1))
        (fun k => totalEdge m z len c n k (d+1)
          (fun i j => padEdge m z len incoming step i j k)) lag loss d
    rw [total, totalZero m z len c n d d (by omega), m.zeroAdd] at hv
    have hc := noColumn m z len side life shifted c n lag ladd radd tests
      support limits back hl (d+1) (by omega) (by simpa using hv)
    have hz : row m z len c (d+1) 0 n = 0 :=
      rowZero m z len c (d+1) 0 n (fun i hi => by rw [hc i hi, m.zeroSmul])
    rw [total, hz, m.addZero] at loss
    intro i j hi hj hle
    by_cases ht : j=d+1
    · simpa [ht] using hc i hi
    · exact ih loss i j hi hj (by omega)

/- A certified retained prefix fits before death. The special last
   source position is included precisely when the lengths are tight.
   Transport flips the starting parity and the A positions are exactly
   those counted by the formulas below. -/
theorem forwardFinite (ell h : Nat) (ok : h ≤ ell) :
    2*h+1 ≤ 2*ell+1 ∧ (2*h+1 > 2*ell ↔ h=ell) ∧
    (2*h+1+1)/2 = h+1 ∧ (2*h+1)/2 = h := by
  omega

theorem backwardFinite (ell h : Nat) (ok : ell ≤ h+1) :
    2*ell ≤ 2*h+2 ∧ (2*ell > 2*h+1 ↔ ell=h+1) ∧
    (2*ell)/2 = ell ∧ (2*ell+1)/2 = ell := by
  omega

end Peeling
#print axioms Peeling.stage
#print axioms Peeling.pad
#print axioms Peeling.padEdge
#print axioms Peeling.row
#print axioms Peeling.rowEdge
#print axioms Peeling.rowZero
#print axioms Peeling.total
#print axioms Peeling.totalEdge
#print axioms Peeling.rewind
#print axioms Peeling.totalZero
#print axioms Peeling.grows
#print axioms Peeling.sample
#print axioms Peeling.inspectAt
#print axioms Peeling.covers
#print axioms Peeling.survives
#print axioms Peeling.probes
#print axioms Peeling.supported
#print axioms Peeling.readRow
#print axioms Peeling.noColumn
#print axioms Peeling.independent
#print axioms Peeling.forwardFinite
#print axioms Peeling.backwardFinite

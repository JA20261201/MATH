import Std
/- Elementary chain model: prop:attain. State coordinates are numbered
   from zero. A coordinate parity indicates its side in the alternating
   diagram, with actual side obtained by interchanging the names if needed.
   The edge condition is exactly the shift on nonhead coordinates.
   For a persistent two-state chain, the terminal entry has no outgoing
   edge, so the corresponding input coefficient must be zero. -/
namespace Chain
variable {K : Type} [Zero K]

def parity (p : Nat) (x : Nat → K) : Prop :=
  ∀ i, i%2 ≠ p%2 → x i = 0

def edge (persistent : Bool) (n : Nat) (x y : Nat → K) : Prop :=
  (∀ i, i+1<n → y (i+1)=x i) ∧ (persistent = true → x (n-1)=0)

def stages (persistent : Bool) (n : Nat) : Nat → Nat → (Nat → K) → Prop
  | 0, _, x => ∀ i, i<n → x i=0
  | t+1,p,x => ∃ y, parity (p+1) y ∧ edge persistent n x y ∧
      stages persistent n t (p+1) y

def shift (x : Nat → K) : Nat → K
  | 0 => 0
  | i+1 => x i

theorem shiftParity {p : Nat} {x : Nat → K} (h : parity p x) :
    parity (p+1) (shift x) := by
  intro i hi
  cases i with
  | zero => rfl
  | succ i =>
    exact h i (by omega)

theorem shiftEdge (n : Nat) (x : Nat → K) :
    edge false n x (shift x) := by
  constructor
  · intros; rfl
  · simp

theorem finite (n t p : Nat) (x : Nat → K) (hx : parity p x) :
    stages false n t p x ↔ ∀ i, i+t<n → x i=0 := by
  induction t generalizing p x with
  | zero => simp [stages]
  | succ t ih =>
    constructor
    · intro h i hi
      obtain ⟨y,hy,he,hs⟩ := h
      have q := (ih (p+1) y hy).1 hs (i+1) (by omega)
      rw [he.1 i (by omega)] at q
      exact q
    · intro h
      refine ⟨shift x, shiftParity hx, shiftEdge n x, ?_⟩
      apply (ih (p+1) _ (shiftParity hx)).2
      intro i hi
      cases i with
      | zero => rfl
      | succ i => exact h i (by omega)

theorem persistentTwo (t p : Nat) (x : Nat → K) :
    stages true 2 t p x ↔ x 0=0 ∧ x 1=0 := by
  induction t generalizing p x with
  | zero =>
    constructor
    · intro h
      exact ⟨h 0 (by decide),h 1 (by decide)⟩
    · intro h i hi
      have : i=0 ∨ i=1 := by omega
      rcases this with rfl|rfl
      · exact h.1
      · exact h.2
  | succ t ih =>
    constructor
    · intro ⟨y,_,he,hs⟩
      have q := (ih (p+1) y).1 hs
      exact ⟨(he.1 0 (by decide)).symm.trans q.2, he.2 rfl⟩
    · intro h
      refine ⟨fun _ => 0, ?_, ?_, (ih (p+1) _).2 ⟨rfl,rfl⟩⟩
      · intro i hi; rfl
      · constructor
        · intro i hi
          have : i=0 := by omega
          subst i
          exact h.1.symm
        · intro _
          exact h.2

/- For prefix maps on finite chains, coordinate truncation preserves
   the shift equations when the target chain is no longer than source.
   Incoming edges and both terminal edges are included. -/
def trunc (n : Nat) (x : Nat → K) (i : Nat) : K :=
  if i<n then x i else 0

theorem truncParity (n p : Nat) {x : Nat → K} (h : parity p x) :
    parity p (trunc n x) := by
  intro i hp
  unfold trunc
  split
  · exact h i hp
  · rfl

theorem finitePrefix {n m : Nat} (h : m ≤ n) {x y : Nat → K}
    (e : edge false n x y) :
    edge false m (trunc m x) (trunc m y) := by
  constructor
  · intro i hi
    simp [trunc, hi, show i<m by omega, e.1 i (by omega)]
  · simp

/- An arbitrary map from the persistent two-state source into the
   first two target coordinates of a finite chain of size ≥2 works:
   the missing outgoing edge from the second source coordinate is
   precisely the condition needed for any extra target shift. -/
theorem persistentPrefix (n : Nat) {x y : Nat → K}
    (e : edge true 2 x y) :
    edge false n (trunc 2 x) (trunc 2 y) := by
  constructor
  · intro i hi
    by_cases h : i=0
    · subst i
      simpa [trunc] using e.1 0 (by decide)
    · by_cases h' : i=1
      · subst i
        simp [trunc, e.2 rfl]
      · simp [trunc, show ¬i<2 by omega, show ¬i+1<2 by omega]
  · simp

def head (c : K) (i : Nat) : K := if i=0 then c else 0

theorem headParity (c : K) : parity 0 (head c) := by
  intro i hi
  simp [head, show i≠0 by omega]

theorem finiteHead (n t : Nat) (c : K) :
    stages false n t 0 (head c) ↔ n ≤ t ∨ c=0 := by
  rw [finite n t 0 _ (headParity c)]
  constructor
  · intro h
    by_cases ht : n ≤ t
    · exact Or.inl ht
    · exact Or.inr (by simpa [head] using h 0 (by omega))
  · intro h i hi
    rcases h with h|h
    · omega
    · simp [head,h]

theorem persistentHead (t : Nat) (c : K) :
    stages true 2 t 0 (head c) ↔ c=0 := by
  rw [persistentTwo]
  simp [head]

/- These sampled lifetimes justify the alternating finite chain sizes. -/
theorem oddLife (ell t : Nat) (c : K) :
    stages false (2*ell) (2*t+1) 0 (head c) ↔ ell ≤ t ∨ c=0 := by
  rw [finiteHead]
  constructor <;> intro h <;> rcases h with h|h <;> (first | exact Or.inl (by omega) | exact Or.inr h)

theorem evenLife (h t : Nat) (c : K) :
    stages false (2*h+1) (2*t+2) 0 (head c) ↔ h ≤ t ∨ c=0 := by
  rw [finiteHead]
  constructor <;> intro h <;> rcases h with h|h <;> (first | exact Or.inl (by omega) | exact Or.inr h)

theorem oddExtended (ell t : Nat) (c : K) :
    stages false (2*ell+1) (2*t+1) 0 (head c) ↔ ell ≤ t ∨ c=0 := by
  rw [finiteHead]
  constructor <;> intro h <;> rcases h with h|h <;> (first | exact Or.inl (by omega) | exact Or.inr h)

theorem evenExtended (h t : Nat) (c : K) :
    stages false (2*h+2) (2*t+2) 0 (head c) ↔ h ≤ t ∨ c=0 := by
  rw [finiteHead]
  constructor <;> intro h <;> rcases h with h|h <;> (first | exact Or.inl (by omega) | exact Or.inr h)
end Chain
#print axioms Chain.parity
#print axioms Chain.edge
#print axioms Chain.stages
#print axioms Chain.shift
#print axioms Chain.shiftParity
#print axioms Chain.shiftEdge
#print axioms Chain.finite
#print axioms Chain.persistentTwo
#print axioms Chain.trunc
#print axioms Chain.truncParity
#print axioms Chain.finitePrefix
#print axioms Chain.persistentPrefix
#print axioms Chain.head
#print axioms Chain.headParity
#print axioms Chain.finiteHead
#print axioms Chain.persistentHead
#print axioms Chain.oddLife
#print axioms Chain.evenLife
#print axioms Chain.oddExtended
#print axioms Chain.evenExtended

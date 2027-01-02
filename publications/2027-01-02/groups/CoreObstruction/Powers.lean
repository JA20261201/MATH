import Std

/- Valuation intersection argument, including singular maps. A row is represented
   by its kernel predicate; linearity, single-row dimension loss, and the
   Smith-coordinate witnesses are inputs, not a construction of Smith form.
   The integer valuation is never queried at zero in a bound. -/
namespace Powers

variable {V : Type} (S : V → V)

def run (n : Nat) (x : V) : V :=
  match n with
  | 0 => x
  | k+1 => S (run k x)

theorem join (a b : Nat) (x : V) :
    run S (a+b) x = run S b (run S a x) := by
  induction b with
  | zero => rfl
  | succ b ih => rw [Nat.add_succ, run, ih, run]

theorem atZero [Zero V] (hz : S 0 = 0) (n : Nat) : run S n 0 = 0 := by
  induction n with
  | zero => rfl
  | succ n ih => rw [run, ih, hz]

def meet (L : List (V → Prop)) (x : V) : Prop := ∀ P ∈ L, P x

def stack (L : List (V → Prop)) (T j : Nat) : List (V → Prop) :=
  match j with
  | 0 => []
  | k+1 => stack L T k ++ L.map (fun P x => P (run S (k*T) x))

theorem cost (L : List (V → Prop)) (T j : Nat) :
    (stack S L T j).length = j * L.length := by
  induction j with
  | zero => simp [stack]
  | succ j ih => simp only [stack, List.length_append, List.length_map, ih, Nat.succ_mul]

theorem extend (L : List (V → Prop)) (T j : Nat) (x : V) :
    meet (stack S L T (j+1)) x ↔
    meet (stack S L T j) x ∧ meet L (run S (j*T) x) := by
  rw [stack]
  constructor
  · intro h
    exact ⟨fun P hp => h P (List.mem_append_left _ hp),
      fun P hp => h _ (List.mem_append_right _ (List.mem_map_of_mem hp))⟩
  · rintro ⟨a,b⟩ P hp
    rcases List.mem_append.mp hp with h|h
    · exact a P h
    · obtain ⟨Q,hQ,rfl⟩ := List.mem_map.mp h
      exact b Q hQ

variable (row : (V → Prop) → Prop) (dim : List (V → Prop) → Nat)

theorem pull (closed : ∀ P, row P → row (fun x => P (S x)))
    (P : V → Prop) (hp : row P) (n : Nat) :
    row (fun x => P (run S n x)) := by
  induction n generalizing P with
  | zero => exact hp
  | succ n ih => exact ih _ (closed P hp)

theorem valid (closed : ∀ P, row P → row (fun x => P (S x)))
    (L : List (V → Prop)) (hl : ∀ P ∈ L, row P) (T j : Nat) :
    ∀ P ∈ stack S L T j, row P := by
  induction j with
  | zero => simp [stack]
  | succ j ih =>
    intro P hp
    rw [stack, List.mem_append] at hp
    rcases hp with h|h
    · exact ih P h
    · obtain ⟨Q,hQ,rfl⟩ := List.mem_map.mp h
      exact pull S row closed Q (hl Q hQ) _

theorem cuts (cut : ∀ P L, row P → (∀ Q ∈ L, row Q) → dim L ≤ dim (P::L) + 1)
    (L : List (V → Prop)) (hl : ∀ P ∈ L, row P) :
    dim [] ≤ dim L + L.length := by
  induction L with
  | nil => simp
  | cons P L ih =>
    have h : ∀ Q ∈ L, row Q := fun Q hQ => hl Q (List.mem_cons_of_mem P hQ)
    have a := cut P L (hl P (by simp)) h
    have b := ih h
    rw [List.length_cons]
    omega

variable [Zero V] (w : V → Int) {T q j m h : Nat}

theorem upper (L : List (V → Prop))
    (good : ∀ x, x ≠ 0 → meet L x →
      run S T x ≠ 0 ∧ w (run S T x) ≤ w x + ↑(q-1 : Nat))
    (x : V) (hx : x ≠ 0) (ok : meet (stack S L T j) x) :
    run S (j*T) x ≠ 0 ∧ w (run S (j*T) x) ≤ w x + ↑(j*(q-1) : Nat) := by
  induction j with
  | zero => simpa [run] using hx
  | succ j ih =>
    obtain ⟨a,b⟩ := (extend S L T j x).mp ok
    obtain ⟨nz,le⟩ := ih a
    obtain ⟨nz',le'⟩ := good _ nz b
    rw [Nat.succ_mul, join, Nat.succ_mul, Int.natCast_add]
    exact ⟨nz', by omega⟩

theorem blocks (hz : S 0 = 0) (d : Nat) (c : Int) (L : List (V → Prop))
    (step : ∀ x, run S d x ≠ 0 → meet L x → w x + c ≤ w (run S d x))
    (k : Nat) (x : V) (out : run S (k*d) x ≠ 0) (ok : meet (stack S L d k) x) :
    w x + ↑k*c ≤ w (run S (k*d) x) := by
  induction k with
  | zero => simp [run]
  | succ k ih =>
    rw [Nat.succ_mul, join] at out ⊢
    obtain ⟨p,r⟩ := (extend S L d k x).mp ok
    have a := step _ out r
    have b := ih (fun z => out (by rw [z, atZero S hz])) p
    rw [Int.natCast_succ, Int.add_mul, Int.one_mul]
    omega

omit [Zero V] in
theorem empty (d k : Nat) : stack S [] d k = [] := by
  induction k with
  | zero => rfl
  | succ k ih => simp [stack, ih]

theorem lower (hz : S 0 = 0)
    (one : ∀ x, S x ≠ 0 → w x - ↑q ≤ w (S x))
    (E : List (V → Prop))
    (contract : ∀ x, run S m x ≠ 0 → meet E x → w x + 1 ≤ w (run S m x))
    (u v : Nat) (x : V) (out : run S (u*m+v) x ≠ 0) (ok : meet (stack S E m u) x) :
    w x + ↑u - ↑(q*v) ≤ w (run S (u*m+v) x) := by
  rw [join] at out ⊢
  have a := blocks S w hz m 1 E contract u x (fun z => out (by rw [z, atZero S hz])) ok
  have st : ∀ y, run S 1 y ≠ 0 → meet [] y → w y + (-↑q) ≤ w (run S 1 y) := by
    intro y hy _
    exact one y hy
  have b := blocks S w hz 1 (-↑q) [] st v (run S (u*m) x)
    (by simpa using out) (by simp [empty, meet])
  rw [Nat.mul_one, Int.mul_neg] at b
  rw [Int.mul_one] at a
  rw [Nat.mul_comm q, Int.natCast_mul]
  omega

omit [Zero V] in
theorem intersection (closed : ∀ P, row P → row (fun x => P (S x)))
    (cut : ∀ P L, row P → (∀ Q ∈ L, row Q) → dim L ≤ dim (P::L) + 1)
    (L E : List (V → Prop)) (hl : ∀ P ∈ L, row P) (he : ∀ P ∈ E, row P)
    (T j m u : Nat) :
    dim [] ≤ dim (stack S L T j ++ stack S E m u) + (j*L.length + u*E.length) := by
  rw [←cost S L T j, ←cost S E m u, ←List.length_append]
  apply cuts row dim cut
  intro P hp
  rcases List.mem_append.mp hp with a|a
  · exact valid S row closed L hl T j P a
  · exact valid S row closed E he m u P a

theorem obstruction (closed : ∀ P, row P → row (fun x => P (S x)))
    (cut : ∀ P L, row P → (∀ Q ∈ L, row Q) → dim L ≤ dim (P::L) + 1)
    (witness : ∀ L, (∀ Q ∈ L, row Q) → 0 < dim L → ∃ x, x ≠ 0 ∧ meet L x)
    (rank : dim [] = m)
    (L E : List (V → Prop)) (hl : ∀ P ∈ L, row P) (he : ∀ P ∈ E, row P)
    (hz : S 0 = 0)
    (one : ∀ x, S x ≠ 0 → w x - ↑q ≤ w (S x))
    (good : ∀ x, x ≠ 0 → meet L x →
      run S T x ≠ 0 ∧ w (run S T x) ≤ w x + ↑(q-1 : Nat))
    (contract : ∀ x, run S m x ≠ 0 → meet E x → w x + 1 ≤ w (run S m x))
    {u v : Nat} (div : j*T = u*m+v) (budget : j*L.length + u*E.length < m) :
    u ≤ q*v + j*(q-1) := by
  have a := intersection S row dim closed cut L E hl he T j m u
  have validRows : ∀ P ∈ stack S L T j ++ stack S E m u, row P := by
    intro P hp
    rcases List.mem_append.mp hp with p|p
    · exact valid S row closed L hl T j P p
    · exact valid S row closed E he m u P p
  obtain ⟨x,nz,hx⟩ := witness _ validRows (by omega)
  obtain ⟨nout,up⟩ := upper S w L good x nz
    (j := j) (fun P hp => hx P (List.mem_append_left _ hp))
  rw [div] at nout up
  have lo := lower S w hz one E contract u v x nout
    (fun P hp => hx P (List.mem_append_right _ hp))
  omega

theorem remainder {u v tau : Nat} (div : j*T = u*m+v)
    (gap : T = (q-1)*m + tau) (obs : u ≤ q*v + j*(q-1)) :
    j*tau ≤ (q*m+1)*v := by
  have b := Nat.mul_le_mul_right m obs
  rw [gap, Nat.mul_add, ← Nat.mul_assoc] at div
  rw [Nat.add_mul, Nat.mul_right_comm q v m] at b
  rw [Nat.add_mul, Nat.one_mul]
  omega

theorem effective {u v e c : Nat} (pos : 0 < m) (cover : T ≤ c*m)
    (div : j*T = u*m+v) (budget : j*(h + c*e) < m) :
    j*h + u*e < m := by
  have a := Nat.mul_le_mul_left j cover
  rw [div, ← Nat.mul_assoc] at a
  have b := Nat.le_of_mul_le_mul_right (show u*m ≤ j*c*m by omega) pos
  have d := Nat.mul_le_mul_right e b
  rw [Nat.mul_add, ← Nat.mul_assoc] at budget
  omega

theorem powers (closed : ∀ P, row P → row (fun x => P (S x)))
    (cut : ∀ P L, row P → (∀ Q ∈ L, row Q) → dim L ≤ dim (P::L) + 1)
    (witness : ∀ L, (∀ Q ∈ L, row Q) → 0 < dim L → ∃ x, x ≠ 0 ∧ meet L x)
    (rank : dim [] = m)
    (L E : List (V → Prop)) (hl : ∀ P ∈ L, row P) (he : ∀ P ∈ E, row P)
    (hz : S 0 = 0)
    (one : ∀ x, S x ≠ 0 → w x - ↑q ≤ w (S x))
    (good : ∀ x, x ≠ 0 → meet L x →
      run S T x ≠ 0 ∧ w (run S T x) ≤ w x + ↑(q-1 : Nat))
    (contract : ∀ x, run S m x ≠ 0 → meet E x → w x + 1 ≤ w (run S m x))
    {tau : Nat} (pos : 0 < m) (gap : T = (q-1)*m + tau)
    (budget : j*(L.length + ((T+m-1)/m)*E.length) < m) :
    j*tau ≤ (q*m+1)*(j*T%m) := by
  have div : j*T = j*T/m*m+j*T%m := (Nat.div_add_mod' _ _).symm
  have cover : T ≤ (T+m-1)/m*m := by
    have a := Nat.div_add_mod' (T+m-1) m
    have b := Nat.mod_lt (T+m-1) pos
    omega
  exact remainder div gap (obstruction S row dim w closed cut witness rank
    L E hl he hz one good contract div (effective pos cover div budget))

end Powers
#print axioms Powers.run
#print axioms Powers.join
#print axioms Powers.atZero
#print axioms Powers.meet
#print axioms Powers.stack
#print axioms Powers.cost
#print axioms Powers.extend
#print axioms Powers.pull
#print axioms Powers.valid
#print axioms Powers.cuts
#print axioms Powers.upper
#print axioms Powers.blocks
#print axioms Powers.empty
#print axioms Powers.lower
#print axioms Powers.intersection
#print axioms Powers.obstruction
#print axioms Powers.remainder
#print axioms Powers.effective
#print axioms Powers.powers

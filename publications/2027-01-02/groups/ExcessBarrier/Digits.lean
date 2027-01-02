import Std

/- Discrete rounding and assembly for the digit-pattern construction.
   All quantities are integers. The existence of infinitely many
   occurrences of a pattern, and the realization of each block by
   a module with its stated cost, are external inputs. -/
namespace Digits

def weight (p : Nat) : List Nat → Nat
  | [] => 0
  | i :: xs => p^i + weight p xs

def subtraction (xs : List Nat) : List Nat := xs.map fun _ => 1

theorem one_length (xs : List Nat) : (subtraction xs).length = xs.length := by simp [subtraction]

theorem one_sum (xs : List Nat) : (subtraction xs).sum = xs.length := by
  induction xs with
  | nil => rfl
  | cons i xs ih =>
    change 1 + (subtraction xs).sum = xs.length + 1
    omega

def Valid (p : Nat) : List Nat → List Nat → Prop
  | [], [] => True
  | i :: xs, c :: cs => (1 ≤ c ∧ c < p^i) ∧ Valid p xs cs
  | _, _ => False

theorem one_valid {p : Nat} {xs : List Nat}
    (h : ∀ i ∈ xs, 1 < p^i) :
    Valid p xs (subtraction xs) := by
  induction xs with
  | nil => trivial
  | cons i xs ih =>
    exact And.intro ⟨Nat.le_refl _, h i (by simp)⟩ (ih fun k hk => h k (by simp [hk]))

theorem choose_cuts {p j G : Nat} {xs : List Nat}
    (h : ∀ i ∈ xs, 1 < p^i) (least : xs.length + 1 ≤ G) (most : G < p^j) :
    ∃ cuts : List Nat, Valid p (j :: xs) cuts ∧ cuts.sum = G := by
  refine ⟨(G-xs.length) :: subtraction xs, And.intro ⟨by omega, by omega⟩
    (one_valid h), ?_⟩
  rw [List.sum_cons, one_sum]
  omega

def digitWeight (p : Nat) : Nat → (Nat → Nat) → Nat
  | 0, a => a 0
  | n+1, a => a (n+1) * p^(n+1) + digitWeight p n a

def expanded : (n : Nat) → (Nat → Nat) → List Nat
  | 0, a => List.replicate (a 0) 0
  | n+1, a => List.replicate (a (n+1)) (n+1) ++ expanded n a

theorem weight_append (p : Nat) (xs ys : List Nat) :
    weight p (xs ++ ys) = weight p xs + weight p ys := by
  induction xs with
  | nil => simp [weight]
  | cons i xs ih => simp [weight, ih, Nat.add_assoc]

theorem weight_replicate (p i n : Nat) :
    weight p (List.replicate n i) = n * p^i := by
  induction n with
  | zero => simp [weight]
  | succ n ih => simp [List.replicate_succ, weight, ih, Nat.succ_mul, Nat.add_comm]

theorem expanded_weight (p n : Nat) (a : Nat → Nat) :
    weight p (expanded n a) = digitWeight p n a := by
  induction n with
  | zero => simp [expanded, digitWeight, weight_replicate]
  | succ n ih => simp [expanded, digitWeight, weight_append, weight_replicate, ih]

theorem geometric {p : Nat} (a : Nat → Nat) (n : Nat)
    (h : ∀ i ≤ n, a i < p) :
    digitWeight p n a < p^(n+1) := by
  induction n with
  | zero => simpa [digitWeight] using h 0 (by omega)
  | succ n ih =>
    have hb := ih fun i hi => h i (by omega)
    have hpos := h (n+1) (by omega)
    have ha := Nat.mul_le_mul_right (p^(n+1)) (show a (n+1) + 1 ≤ p by omega)
    rw [Nat.add_mul, Nat.one_mul] at ha
    have hx : p^(n+1+1) = p * p^(n+1) := by rw [Nat.pow_succ, Nat.mul_comm]
    rw [digitWeight, hx]
    omega

theorem expanded_length (a : Nat → Nat) (n p : Nat) (h : ∀ i ≤ n, a i ≤ p) :
    (expanded n a).length ≤ p*(n+1) := by
  induction n with
  | zero => simpa [expanded] using h 0 (by omega)
  | succ n ih =>
    rw [expanded, List.length_append, List.length_replicate, Nat.mul_succ]
    have hb := ih fun i hi => h i (by omega)
    have hc := h (n+1) (by omega)
    omega

theorem expanded_contains_top {a : Nat → Nat} {j : Nat} (top : 0 < a j) :
    ∃ rest : List Nat, expanded j a = j :: rest := by
  cases j with
  | zero =>
    cases hh : a 0 with
    | zero => omega
    | succ m => exact ⟨List.replicate m 0, by simp [expanded, hh, List.replicate_succ]⟩
  | succ j =>
    cases hh : a (j+1) with
    | zero => omega
    | succ m =>
      exact ⟨List.replicate m (j+1) ++ expanded j a, by simp [expanded, hh, List.replicate_succ]⟩

theorem cost {p : Nat} (xs : List Nat) :
    (xs.map fun i => 2*p^i-3).sum ≤ 2*weight p xs := by
  induction xs with
  | nil => simp [weight]
  | cons i xs ih =>
    simp only [List.map_cons, List.sum_cons, weight, Nat.mul_add]
    omega

/- The digit sequence here is indexed by block denominator exponent
   rather than place value in the numerator. If the top digit is
   at the largest index j, its block can pay the rounding remainder.
   The generic assembly works with any such list of denominators,
   regardless of their other order. -/
theorem assembled {p j G : Nat} {xs : List Nat} (h : ∀ i ∈ xs, 1 < p^i)
    (lower : xs.length + 1 ≤ G) (upper : G < p^j)
    {C : Nat} (total : weight p (j :: xs) ≤ C) :
    ∃ cuts : List Nat, Valid p (j :: xs) cuts ∧ cuts.sum = G ∧
      ((j :: xs).map fun i => 2*p^i-3).sum ≤ 2*C := by
  obtain ⟨cuts, valid, cutSum⟩ := choose_cuts h lower upper
  have hc := cost (p := p) (j :: xs)
  exact ⟨cuts, valid, cutSum, by omega⟩

/- In upper rounding, with J=p^j, U=p^(j+D), the extra numerator
   comes from a nonzero fractional remainder. The first D+1
   following digits p-1 and the next digit at most p-2 confine
   that remainder between U-U/p^(D+1) and U-U/p^(D+2).
   Express these powers as U=C*S, S=p^2*B, C=p^D,
   then the two scales of the final gap are B and p*B. -/
theorem rounding {U tail B p A total : Nat}
    (lo : U ≤ tail + p*B) (hi : tail+B ≤ U)
    (eq : total = (A+1)*U) :
    B ≤ total-(A*U+tail) ∧ total-(A*U+tail) ≤ p*B := by
  rw [eq, Nat.succ_mul]
  omega

theorem top_geometric {p n : Nat} {a : Nat → Nat} {Q : Nat}
    (top : a (n+1) ≤ Q) (rest : ∀ i ≤ n, a i < p) :
    weight p (expanded (n+1) a) < (Q+1)*p^(n+1) := by
  rw [expanded_weight, digitWeight, Nat.add_mul, Nat.one_mul]
  have k := geometric a n rest
  have h := Nat.mul_le_mul_right (p^(n+1)) top
  omega

theorem unit_geometric {p : Nat} (hp : 2 ≤ p) (n : Nat) :
    digitWeight p n (fun _ => 1) ≤ 2*p^n-1 := by
  induction n with
  | zero => simp [digitWeight]
  | succ n ih =>
    have h := Nat.mul_le_mul_right (p^n) hp
    have he : p^(n+1) = p*p^n := by rw [Nat.pow_succ, Nat.mul_comm]
    rw [digitWeight, Nat.one_mul, he]
    have hpos := (Nat.pow_pos (show 0 < p by omega) : 0 < p^(n+1))
    rw [he] at hpos
    omega

theorem all_bounded {p Q : Nat} {a : Nat → Nat} (n : Nat) (h : ∀ i ≤ n, a i ≤ Q) :
    digitWeight p n a ≤ Q*digitWeight p n (fun _ => 1) := by
  induction n with
  | zero => simpa [digitWeight] using h 0 (by omega)
  | succ n ih =>
    rw [digitWeight, digitWeight, Nat.one_mul, Nat.mul_add]
    have h1 := ih fun i hi => h i (by omega)
    have h2 := Nat.mul_le_mul_right (p^(n+1)) (h (n+1) (by omega))
    omega

theorem denominator_cost {p Q n : Nat} {a : Nat → Nat}
    (hp : 2 ≤ p) (h : ∀ i ≤ n, a i ≤ Q) :
    weight p (expanded n a) ≤ 2*Q*p^n := by
  rw [expanded_weight]
  apply Nat.le_trans (all_bounded n h)
  have k := Nat.mul_le_mul_left Q (unit_geometric hp n)
  have h1 := Nat.mul_le_mul_left Q (show 2*p^n-1 ≤ 2*p^n by omega)
  have he : Q*(2*p^n) = 2*Q*p^n := by rw [← Nat.mul_assoc, Nat.mul_comm Q 2]
  rw [←he]
  exact Nat.le_trans k h1

end Digits

#print axioms Digits.weight
#print axioms Digits.subtraction
#print axioms Digits.one_length
#print axioms Digits.one_sum
#print axioms Digits.Valid
#print axioms Digits.one_valid
#print axioms Digits.choose_cuts
#print axioms Digits.digitWeight
#print axioms Digits.expanded
#print axioms Digits.weight_append
#print axioms Digits.weight_replicate
#print axioms Digits.expanded_weight
#print axioms Digits.geometric
#print axioms Digits.expanded_length
#print axioms Digits.expanded_contains_top
#print axioms Digits.cost
#print axioms Digits.assembled
#print axioms Digits.rounding
#print axioms Digits.top_geometric
#print axioms Digits.unit_geometric
#print axioms Digits.all_bounded
#print axioms Digits.denominator_cost

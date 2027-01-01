import Std

namespace Weights

theorem add_le_mul {a b : Nat} (ha : 2 ≤ a) (hb : 2 ≤ b) : a+b ≤ a*b := by
  have h : 2*(a-1) ≤ b*(a-1) := Nat.mul_le_mul_right (a-1) hb
  have he : b*(a-1)+b = b*a := by
    rw [← Nat.mul_succ]
    congr 1
    omega
  rw [Nat.mul_comm a b]
  omega

theorem sum_le_prod (xs : List Nat) (h : ∀ a ∈ xs, 2 ≤ a) : xs.sum ≤ xs.prod := by
  induction xs with
  | nil => simp
  | cons a xs ih =>
    have ha := h a (by simp)
    have hx : ∀ b ∈ xs, 2 ≤ b := fun b hb => h b (by simp [hb])
    cases xs with
    | nil => simp
    | cons b bs =>
      have hb := hx b (by simp)
      have hs : 2 ≤ (b::bs).sum := by simp; omega
      simp only [List.sum_cons, List.prod_cons] at *
      have h₁ := ih hx
      have h₂ := add_le_mul ha hs
      exact Nat.le_trans h₂ (Nat.mul_le_mul_left a h₁)

def mass (w : α → Nat) (xs : List α) : Nat := (xs.map w).sum

def product (w : α → Nat) (xs : List α) : Nat := (xs.map w).prod

theorem mass_cons (w : α → Nat) (a : α) (xs : List α) :
    mass w (a::xs) = w a + mass w xs := rfl

theorem mass_append (w : α → Nat) (xs ys : List α) :
    mass w (xs++ys) = mass w xs + mass w ys := by
  simp [mass, List.sum_append]

theorem mass_le_product (w : α → Nat) (xs : List α) (h : ∀ a ∈ xs, 2 ≤ w a) :
    mass w xs ≤ product w xs := by
  apply sum_le_prod
  intro b hb
  obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hb
  exact h a ha

-- A distinct list of indices covered by an arbitrary list may be charged once.
theorem mass_le_of_cover [DecidableEq α] (w : α → Nat) (xs ys : List α)
    (hd : xs.Nodup) (hc : ∀ a ∈ xs, a ∈ ys) : mass w xs ≤ mass w ys := by
  induction xs generalizing ys with
  | nil => simp [mass]
  | cons a xs ih =>
    rw [List.nodup_cons] at hd
    have ha := hc a (by simp)
    have hp := (List.perm_cons_erase ha).map w
    have hs : mass w ys = w a + mass w (ys.erase a) := by
      simpa [mass] using hp.sum_nat
    have hsub : ∀ b ∈ xs, b ∈ ys.erase a := by
      intro b hb
      have hne : b ≠ a := by
        intro he
        subst b
        exact hd.1 hb
      exact List.mem_erase_of_ne hne |>.mpr (hc b (by simp [hb]))
    rw [hs, mass_cons]
    exact Nat.add_le_add_left (ih _ hd.2 hsub) _

def totalCost (rows : List (List α × Nat)) : Nat := (rows.map Prod.snd).sum

def occurrenceList (rows : List (List α × Nat)) : List α := rows.flatMap Prod.fst

theorem mass_occurrences_le_cost (w : α → Nat) (rows : List (List α × Nat))
    (hw : ∀ a, 2 ≤ w a)
    (hc : ∀ row ∈ rows, product w row.1 ≤ row.2) :
    mass w (occurrenceList rows) ≤ totalCost rows := by
  induction rows with
  | nil => simp [mass, occurrenceList, totalCost]
  | cons row rows ih =>
    have hr := hc row (by simp)
    have hh : ∀ row ∈ rows, product w row.1 ≤ row.2 := fun r hr => hc r (by simp [hr])
    have hl := mass_le_product w row.1 (fun a _ => hw a)
    simp only [occurrenceList, List.flatMap_cons, mass_append, totalCost, List.map_cons, List.sum_cons]
    exact Nat.add_le_add (Nat.le_trans hl hr) (ih hh)

-- The exact lower bound: indexed weights allow equal weights but distinguish factors.
theorem cover_lower_bound (n : Nat) (w : Fin n → Nat)
    (rows : List (List (Fin n) × Nat)) (hw : ∀ i, 2 ≤ w i)
    (hc : ∀ row ∈ rows, product w row.1 ≤ row.2)
    (hcover : ∀ i, i ∈ occurrenceList rows) :
    mass w (List.finRange n) ≤ totalCost rows := by
  exact Nat.le_trans
    (mass_le_of_cover w _ _ (List.nodup_finRange n) (fun i _ => hcover i))
    (mass_occurrences_le_cost w rows hw hc)

def singletonRows (w : α → Nat) (xs : List α) : List (List α × Nat) :=
  xs.map (fun a => ([a], w a))

theorem singleton_cost (w : α → Nat) (xs : List α) :
    totalCost (singletonRows w xs) = mass w xs := by
  simp [totalCost, singletonRows, mass, List.map_map, Function.comp_def]

theorem singleton_covers (w : α → Nat) (xs : List α) :
    occurrenceList (singletonRows w xs) = xs := by
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    simp [singletonRows, occurrenceList] at *
    rw [ih]

theorem singleton_admissible (w : α → Nat) (xs : List α) :
    ∀ row ∈ singletonRows w xs, product w row.1 ≤ row.2 := by
  intro row hr
  obtain ⟨a, _, rfl⟩ := List.mem_map.mp hr
  simp [product]

-- Exact least cost, expressed without using an infimum or an optimizer.
theorem exact_cover_minimum (n : Nat) (w : Fin n → Nat) (hw : ∀ i, 2 ≤ w i) :
    (∀ rows : List (List (Fin n) × Nat),
      (∀ row ∈ rows, product w row.1 ≤ row.2) →
      (∀ i, i ∈ occurrenceList rows) →
      mass w (List.finRange n) ≤ totalCost rows) ∧
    (∃ rows : List (List (Fin n) × Nat),
      (∀ row ∈ rows, product w row.1 ≤ row.2) ∧
      (∀ i, i ∈ occurrenceList rows) ∧
      totalCost rows = mass w (List.finRange n)) := by
  refine ⟨fun rows hc hcover => cover_lower_bound n w rows hw hc hcover, ?_⟩
  refine ⟨singletonRows w (List.finRange n), singleton_admissible _ _, ?_, singleton_cost _ _⟩
  intro i
  rw [singleton_covers]
  exact List.mem_finRange i

theorem maximum_lower_bound (xs : List Nat) (m r : Nat) (hm : xs.max? = some m)
    (hr : ∀ a ∈ xs, a ≤ r) : m ≤ r :=
  hr m (List.max?_eq_some_iff.mp hm).1

theorem maximum_attains (xs : List Nat) (m : Nat) (hm : xs.max? = some m) :
    ∀ a ∈ xs, a ≤ m :=
  (List.max?_eq_some_iff.mp hm).2

theorem length_mul_le_sum (xs : List Nat) (N : Nat) (h : ∀ a ∈ xs, N ≤ a) :
    xs.length * N ≤ xs.sum := by
  induction xs with
  | nil => simp
  | cons a xs ih =>
    have ha := h a (by simp)
    have hx := ih (fun a ha => h a (by simp [ha]))
    simp only [List.length_cons, Nat.succ_mul, List.sum_cons]
    omega

-- Cross-multiplied gap: if at least 2k weights are in [N,2N),
-- then the sum is at least k times their maximum.
theorem dyadic_gap (xs : List Nat) (N k m : Nat)
    (hcount : 2*k ≤ xs.length) (hm : xs.max? = some m)
    (hlo : ∀ a ∈ xs, N ≤ a) (hhi : ∀ a ∈ xs, a < 2*N) :
    k*m ≤ xs.sum := by
  have hb := hhi m (List.max?_eq_some_iff.mp hm).1
  have h1 : k*m ≤ k*(2*N) := Nat.mul_le_mul_left k (Nat.le_of_lt hb)
  have h2 : 2*k*N ≤ xs.length*N := Nat.mul_le_mul_right N hcount
  have h3 := length_mul_le_sum xs N hlo
  calc
    k*m ≤ k*(2*N) := h1
    _ = 2*k*N := by ac_rfl
    _ ≤ xs.length*N := h2
    _ ≤ xs.sum := h3

-- External prime supply may be represented by any admissible list supply;
-- no arithmetic theorem about the distribution of primes is assumed proved.
theorem unbounded_ratio
    (supply : ∀ k : Nat, ∃ (xs : List Nat) (N m : Nat),
      2*k ≤ xs.length ∧ xs.max? = some m ∧ 2 ≤ N ∧
      (∀ a ∈ xs, N ≤ a) ∧ (∀ a ∈ xs, a < 2*N)) :
    ∀ k : Nat, ∃ (xs : List Nat) (m : Nat),
      0 < m ∧ xs.max? = some m ∧ k*m ≤ xs.sum := by
  intro k
  obtain ⟨xs, N, m, hc, hm, hn, hl, hh⟩ := supply k
  have hml := hl m (List.max?_eq_some_iff.mp hm).1
  exact ⟨xs, m, by omega, hm, dyadic_gap xs N k m hc hm hl hh⟩

-- Preserve the admissibility conditions of the prime supply.
theorem unbounded_ratio_admissible (Adm : List Nat → Prop)
    (supply : ∀ k : Nat, ∃ (xs : List Nat) (N m : Nat),
      Adm xs ∧ 2*k ≤ xs.length ∧ xs.max? = some m ∧ 2 ≤ N ∧
      (∀ a ∈ xs, N ≤ a) ∧ (∀ a ∈ xs, a < 2*N)) :
    ∀ k : Nat, ∃ (xs : List Nat) (m : Nat),
      Adm xs ∧ 0 < m ∧ xs.max? = some m ∧ k*m ≤ xs.sum := by
  intro k
  obtain ⟨xs, N, m, hadm, hc, hm, hn, hl, hh⟩ := supply k
  have hml := hl m (List.max?_eq_some_iff.mp hm).1
  exact ⟨xs, m, hadm, by omega, hm, dyadic_gap xs N k m hc hm hl hh⟩

def OddPrime (p : Nat) : Prop :=
  2 ≤ p ∧ p % 2 = 1 ∧ ∀ d : Nat, d ∣ p → d = 1 ∨ d = p

def DistinctOddPrimes (xs : List Nat) : Prop :=
  xs.Nodup ∧ ∀ p ∈ xs, OddPrime p

-- Number-theoretic prime supply is explicit, rather than an axiom.
theorem unbounded_prime_ratio
    (supply : ∀ k : Nat, ∃ (xs : List Nat) (N m : Nat),
      DistinctOddPrimes xs ∧ 2*k ≤ xs.length ∧ xs.max? = some m ∧ 2 ≤ N ∧
      (∀ a ∈ xs, N ≤ a) ∧ (∀ a ∈ xs, a < 2*N)) :
    ∀ k : Nat, ∃ (xs : List Nat) (m : Nat),
      DistinctOddPrimes xs ∧ 0 < m ∧ xs.max? = some m ∧ k*m ≤ xs.sum :=
  unbounded_ratio_admissible DistinctOddPrimes supply

#print axioms cover_lower_bound
#print axioms singleton_cost
#print axioms singleton_covers
#print axioms singleton_admissible
#print axioms exact_cover_minimum
#print axioms maximum_lower_bound
#print axioms maximum_attains
#print axioms dyadic_gap
#print axioms unbounded_ratio
#print axioms unbounded_ratio_admissible
#print axioms unbounded_prime_ratio

end Weights

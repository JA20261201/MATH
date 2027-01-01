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

namespace PrimeSupply
open Weights

def Prime (p : Nat) : Prop :=
  2 ≤ p ∧ ∀ d : Nat, d ∣ p → d = 1 ∨ d = p

theorem prime_dvd (n : Nat) (hn : 2 ≤ n) :
    ∃ p, Prime p ∧ p ∣ n := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    by_cases hp : Prime n
    · exact ⟨n, hp, Nat.dvd_refl n⟩
    · have h : ∃ d, d ∣ n ∧ d ≠ 1 ∧ d ≠ n := by
        apply Classical.byContradiction
        intro hno
        apply hp
        refine ⟨hn, ?_⟩
        intro d hd
        by_cases hd1 : d = 1
        · exact Or.inl hd1
        · right
          apply Classical.byContradiction
          intro hdn
          exact hno ⟨d, hd, hd1, hdn⟩
      obtain ⟨d, hd, hd1, hdn⟩ := h
      have hd0 : d ≠ 0 := by
        intro he
        subst d
        simp_all
      have hd2 : 2 ≤ d := by omega
      have hdlt : d < n := by
        have := Nat.le_of_dvd (by omega : 0 < n) hd
        omega
      obtain ⟨p, hp, hpd⟩ := ih d hdlt hd2
      exact ⟨p, hp, Nat.dvd_trans hpd hd⟩

theorem odd_of_prime_gt_two {p : Nat} (hp : Prime p) (h : 2 < p) :
    p % 2 = 1 := by
  have hd : ¬ 2 ∣ p := by
    intro ha
    rcases hp.2 2 ha with he | he <;> omega
  have hm : p % 2 ≠ 0 := fun he => hd (Nat.dvd_of_mod_eq_zero he)
  have hh := Nat.mod_lt p (by decide : 0 < 2)
  omega

noncomputable def intervalPrimes (h : Nat) : List Nat := by
  classical
  exact (List.range (2^(h+1))).filter (fun p => decide (Prime p ∧ 2^h ≤ p))

theorem mem_intervalPrimes (h p : Nat) :
    p ∈ intervalPrimes h ↔ Prime p ∧ 2^h ≤ p ∧ p < 2^(h+1) := by
  classical
  simp only [intervalPrimes, List.mem_filter, List.mem_range, decide_eq_true_eq]
  exact ⟨fun h => ⟨h.2.1, h.2.2, h.1⟩, fun h => ⟨h.2.2, h.1, h.2.1⟩⟩

theorem intervalPrimes_nodup (h : Nat) : (intervalPrimes h).Nodup := by
  classical
  unfold intervalPrimes
  exact List.Nodup.sublist List.filter_sublist List.nodup_range

-- Elementary cardinality counting: cover a distinct list by any list.
theorem length_le_cover (xs ys : List Nat) (hd : xs.Nodup)
    (hc : ∀ a ∈ xs, a ∈ ys) : xs.length ≤ ys.length := by
  have h := Weights.mass_le_of_cover (fun _ : Nat => 1) xs ys hd hc
  have hm : ∀ l : List Nat, mass (fun _ => 1) l = l.length := by
    intro l
    induction l with
    | nil => rfl
    | cons a l ih => rw [mass_cons, ih, List.length_cons]; omega
  rw [hm, hm] at h
  exact h

-- Enumerate squarefree products built from a finite list of allowed factors.
def cores : List Nat → List Nat
  | [] => [1]
  | a :: as => cores as ++ (cores as).map (a * ·)

theorem cores_length (xs : List Nat) : (cores xs).length = 2^xs.length := by
  induction xs with
  | nil => rfl
  | cons a as ih =>
    simp only [cores, List.length_append, List.length_map, List.length_cons, Nat.pow_succ, ih]
    omega

theorem prod_mem_cores (xs ys : List Nat) (hd : xs.Nodup)
    (hsub : ∀ a ∈ xs, a ∈ ys) : xs.prod ∈ cores ys := by
  induction ys generalizing xs with
  | nil =>
    cases xs with
    | nil => simp [cores]
    | cons a as => have h := hsub a (by simp); simp at h
  | cons a as ih =>
    by_cases ha : a ∈ xs
    · have hperm := List.perm_cons_erase ha
      have hpr := hperm.prod_nat
      have hnodup := List.Nodup.sublist (List.erase_sublist (a:=a)) hd
      have hsub' : ∀ b ∈ xs.erase a, b ∈ as := by
        intro b hb
        have hne : b ≠ a := by
          intro he
          subst b
          have hnd := (List.nodup_cons.mp ((hperm.nodup_iff).mp hd)).1
          exact hnd hb
        have h := hsub b (List.mem_of_mem_erase hb)
        simpa [hne] using h
      have h := ih (xs.erase a) hnodup hsub'
      apply List.mem_append_right
      exact List.mem_map.mpr ⟨(xs.erase a).prod, h, by simpa using hpr.symm⟩
    · have hs : ∀ b ∈ xs, b ∈ as := by
        intro b hb
        have hne : b ≠ a := by intro he; subst b; exact ha hb
        simpa [hne] using hsub b hb
      exact List.mem_append_left _ (ih xs hd hs)

-- Every integer whose prime divisors are below B is a square times
-- a product of distinct factors below B. No unique factorization is needed.
theorem smooth_decomp (B n : Nat) (hn : 0 < n)
    (hsmooth : ∀ p, Prime p → p ∣ n → p < B) :
    ∃ q : Nat, ∃ xs : List Nat,
      0 < q ∧ xs.Nodup ∧ (∀ a ∈ xs, 2 ≤ a ∧ a < B) ∧
      n = q*q*xs.prod := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    by_cases h1 : n = 1
    · subst n
      exact ⟨1, [], by decide, by simp, by simp, by simp⟩
    · obtain ⟨p, hp, hpdiv⟩ := prime_dvd n (by omega)
      have hpb := hsmooth p hp hpdiv
      obtain ⟨r, hr⟩ := hpdiv
      have hp2 := hp.1
      have hrp : 0 < r := by
        by_cases h : r = 0
        · simp [h] at hr; omega
        · omega
      have hlt : r < n := by
        have hh := Nat.mul_le_mul_right r hp2
        omega
      have hrdvd : r ∣ n := ⟨p, by rw [hr, Nat.mul_comm]⟩
      obtain ⟨q, xs, hq, hd, hb, he⟩ :=
        ih r hlt hrp (fun a hpa hda => hsmooth a hpa (Nat.dvd_trans hda hrdvd))
      by_cases hmem : p ∈ xs
      · have hperm := List.perm_cons_erase hmem
        have hprod : xs.prod = p * (xs.erase p).prod := by simpa using hperm.prod_nat
        refine ⟨p*q, xs.erase p, Nat.mul_pos (by omega) hq,
          List.Nodup.sublist List.erase_sublist hd,
          fun a ha => hb a (List.mem_of_mem_erase ha), ?_⟩
        rw [hr, he, hprod]
        ac_rfl
      · refine ⟨q, p::xs, hq, List.nodup_cons.mpr ⟨hmem, hd⟩, ?_, ?_⟩
        · intro a ha
          rcases List.mem_cons.mp ha with h | h
          · subst a; exact ⟨hp2, hpb⟩
          · exact hb a h
        · rw [hr, he, List.prod_cons]
          ac_rfl

def smoothList (B t : Nat) : List Nat :=
  (List.range (2^t)).flatMap
    (fun q => (cores (List.range B)).map (fun d => q*q*d))

theorem length_flatMap_bound (xs : List α) (f : α → List β) (M : Nat)
    (h : ∀ a ∈ xs, (f a).length ≤ M) :
    (xs.flatMap f).length ≤ xs.length * M := by
  induction xs with
  | nil => simp
  | cons a as ih =>
    have ha := h a (by simp)
    have hs := ih (fun b hb => h b (by simp [hb]))
    simp only [List.flatMap_cons, List.length_append, List.length_cons, Nat.succ_mul]
    omega

theorem smoothList_length (B t : Nat) :
    (smoothList B t).length ≤ 2^t * 2^B := by
  unfold smoothList
  have h := length_flatMap_bound (List.range (2^t))
    (fun q => (cores (List.range B)).map (fun d => q*q*d)) (2^B)
    (fun a _ => by simp [cores_length])
  simpa using h

theorem positive_prod (xs : List Nat) (h : ∀ a ∈ xs, 0 < a) : 0 < xs.prod := by
  induction xs with
  | nil => decide
  | cons a xs ih =>
    exact Nat.mul_pos (h a (by simp)) (ih (fun a ha => h a (by simp [ha])))

theorem smooth_mem (B t n : Nat) (hn : 0 < n) (hlt : n < 2^(2*t))
    (hs : ∀ p, Prime p → p ∣ n → p < B) : n ∈ smoothList B t := by
  obtain ⟨q, xs, hq, hd, hb, he⟩ := smooth_decomp B n hn hs
  have hp : 0 < xs.prod := positive_prod xs (fun a ha => by have := (hb a ha).1; omega)
  have hqn : q*q ≤ n := by
    rw [he]
    exact Nat.le_mul_of_pos_right _ hp
  have hqlt : q < 2^t := by
    apply Classical.byContradiction
    intro h
    have hle : 2^t ≤ q := by omega
    have hh := Nat.mul_le_mul hle hle
    rw [←Nat.pow_add] at hh
    have ht : t+t=2*t := by omega
    rw [ht] at hh
    omega
  have hdmem := prod_mem_cores xs (List.range B) hd
    (fun a ha => List.mem_range.mpr (hb a ha).2)
  apply List.mem_flatMap.mpr
  exact ⟨q, List.mem_range.mpr hqlt, List.mem_map.mpr ⟨xs.prod, hdmem, he.symm⟩⟩


-- A union-bound list, allowing repetitions, of multiples of primes in one block.
noncomputable def blockMultiples (h s : Nat) : List Nat :=
  (intervalPrimes h).flatMap (fun p =>
    (List.range (2^s)).map (fun a => (a+1)*p))

theorem blockMultiples_length (h s m : Nat) (hb : (intervalPrimes h).length ≤ m) :
    (blockMultiples h s).length ≤ m * 2^s := by
  have h := length_flatMap_bound (intervalPrimes h)
    (fun p => (List.range (2^s)).map (fun a => (a+1)*p)) (2^s) (by simp)
  exact Nat.le_trans h (Nat.mul_le_mul_right _ hb)

-- Up to 2^(h+s), the large prime divisors occur in the first s dyadic blocks.
noncomputable def badList : Nat → Nat → List Nat
  | _, 0 => []
  | h, s+1 => blockMultiples h (s+1) ++ badList (h+1) s

theorem badList_length (m H : Nat) (hbound : ∀ h, H ≤ h → (intervalPrimes h).length ≤ m)
    (h s : Nat) (hh : H ≤ h) : (badList h s).length ≤ m * 2^(s+1) := by
  induction s generalizing h with
  | zero => simp [badList]
  | succ s ih =>
    have h₁ := blockMultiples_length h (s+1) m (hbound h hh)
    have h₂ := ih (h+1) (by omega)
    simp only [badList, List.length_append]
    rw [Nat.pow_succ, ←Nat.mul_assoc, Nat.mul_two]
    omega

theorem blockMultiples_mem (h s n p : Nat) (hn : 0 < n)
    (hp : Prime p) (hph : 2^h ≤ p) (hpu : p < 2^(h+1))
    (hdiv : p ∣ n) (hnlt : n < 2^(h+s)) :
    n ∈ blockMultiples h s := by
  obtain ⟨q, hq⟩ := hdiv
  have hqpos : 0 < q := by
    by_cases h : q = 0
    · simp [h] at hq; omega
    · omega
  have hqlt : q < 2^s := by
    apply Classical.byContradiction
    intro h
    have hh := Nat.mul_le_mul hph (show 2^s ≤ q by omega)
    rw [← Nat.pow_add, ← hq] at hh
    omega
  have hpr := (mem_intervalPrimes h p).2 ⟨hp, hph, hpu⟩
  unfold blockMultiples
  apply List.mem_flatMap.mpr
  refine ⟨p, hpr, List.mem_map.mpr ⟨q-1, List.mem_range.mpr (by omega), ?_⟩⟩
  rw [show q-1+1=q by omega, Nat.mul_comm, ← hq]

theorem bad_mem (h s n p : Nat) (hn : 0 < n)
    (hp : Prime p) (hph : 2^h ≤ p) (hdiv : p ∣ n) (hnlt : n < 2^(h+s)) :
    n ∈ badList h s := by
  induction s generalizing h with
  | zero =>
    have hpn := Nat.le_of_dvd hn hdiv
    simp only [Nat.add_zero] at hnlt
    omega
  | succ s ih =>
    by_cases hpu : p < 2^(h+1)
    · have hmem := blockMultiples_mem h (s+1) n p hn hp hph hpu hdiv hnlt
      exact List.mem_append_left _ hmem
    · have he : h+1+s = h+(s+1) := by omega
      have hnext := ih (h+1) (show 2^(h+1) ≤ p by omega) (by rw [he]; exact hnlt)
      exact List.mem_append_right _ hnext


-- No constant upper bound for the number of primes in all sufficiently
-- late dyadic intervals. The proof uses only integer enumeration and
-- prime divisors, not Euler products, real analysis or the prime number theorem.
theorem interval_count_unbounded (H m : Nat) :
    ∃ h, H ≤ h ∧ m < (intervalPrimes h).length := by
  apply Classical.byContradiction
  intro hnone
  have hb : ∀ h, H ≤ h → (intervalPrimes h).length ≤ m := by
    intro h hh
    apply Classical.byContradiction
    intro hn
    exact hnone ⟨h, hh, by omega⟩
  let h := H+8*m+2
  let B := 2^h
  let t := B+h+3
  let s := 2*t-h
  let N := 2^(2*t)
  have hh : H ≤ h := by dsimp [h]; omega
  have hB : 8*m ≤ B := by
    have hx : h < B := Nat.lt_two_pow_self
    have he : 8*m ≤ h := by dsimp [h]; omega
    exact Nat.le_trans he (Nat.le_of_lt hx)
  have hs : h+s=2*t := by dsimp [s, t]; omega
  have ht : B+2 ≤ t := by dsimp [t]; omega
  have hN : B*2^s=N := by
    dsimp [B, N]
    rw [←Nat.pow_add, hs]
  have hb0 := badList_length m H hb h s hh
  have hb4 : 4*(badList h s).length ≤ N := by
    calc
      4*(badList h s).length ≤ 4*(m*2^(s+1)) := Nat.mul_le_mul_left _ hb0
      _ = (8*m)*2^s := by
        rw [Nat.pow_succ]
        calc
          4*(m*(2^s*2)) = (4*2)*m*2^s := by ac_rfl
          _ = _ := rfl
      _ ≤ B*2^s := Nat.mul_le_mul_right _ hB
      _ = N := hN
  have hg4 : 4*(smoothList B t).length ≤ N := by
    calc
      4*(smoothList B t).length ≤ 4*(2^t*2^B) :=
        Nat.mul_le_mul_left _ (smoothList_length B t)
      _ = 2^t*2^(B+2) := by
        have he : 2^(B+2) = 2^B*4 := by
          rw [Nat.pow_add]
        rw [he]
        ac_rfl
      _ ≤ 2^t*2^t := Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide : 0 < 2) ht)
      _ = N := by
        rw [←Nat.pow_add]
        dsimp [N]
        rw [show t+t=2*t by omega]
  -- Every n < N is either zero, has a prime divisor ≥ B, or is B-smooth.
  have hcover : ∀ n ∈ List.range N, n ∈ 0 :: (badList h s ++ smoothList B t) := by
    intro n hn
    have hlt := List.mem_range.mp hn
    by_cases hzero : n=0
    · subst n; simp
    · have hpos : 0 < n := by omega
      apply List.mem_cons.mpr
      right
      by_cases hp : ∃ p, Prime p ∧ p ∣ n ∧ B ≤ p
      · obtain ⟨p, hp, hdiv, hge⟩ := hp
        apply List.mem_append_left
        have hnlt : n < 2^(h+s) := by rw [hs]; exact hlt
        exact bad_mem h s n p hpos hp hge hdiv hnlt
      · apply List.mem_append_right
        exact smooth_mem B t n hpos hlt (fun p hp' hd => by
          apply Classical.byContradiction
          intro hnlt
          exact hp ⟨p, hp', hd, by omega⟩)
  have hcount := length_le_cover (List.range N) (0 :: (badList h s ++ smoothList B t))
    List.nodup_range hcover
  simp only [List.length_range, List.length_cons, List.length_append] at hcount
  have hN4 : 4 ≤ N := by
    dsimp [N]
    have h : 2 ≤ 2*t := by dsimp [t]; omega
    exact Nat.pow_le_pow_right (by decide : 0 < 2) h
  omega

-- Preserve the distinctness and odd-prime status of the actual witness list.
theorem unconditional_dyadic_supply :
    ∀ k : Nat, ∃ (xs : List Nat) (N m : Nat),
      DistinctOddPrimes xs ∧ 2*k ≤ xs.length ∧ xs.max? = some m ∧ 2 ≤ N ∧
      (∀ a ∈ xs, N ≤ a) ∧ (∀ a ∈ xs, a < 2*N) := by
  intro k
  obtain ⟨h, hh, hlen⟩ := interval_count_unbounded 2 (2*k)
  let xs := intervalPrimes h
  change 2*k < xs.length at hlen
  have hnonempty : xs ≠ [] := by
    intro he
    have hz : xs.length=0 := by rw [he]; rfl
    omega
  have hB : 4 ≤ 2^h := Nat.pow_le_pow_right (by decide : 0 < 2) hh
  refine ⟨xs, 2^h, xs.max hnonempty, ?_, by omega,
    List.max?_eq_some_max hnonempty, by omega, ?_, ?_⟩
  · refine ⟨intervalPrimes_nodup h, ?_⟩
    intro p hp
    obtain ⟨hprime, hlow, _⟩ := (mem_intervalPrimes h p).1 hp
    exact ⟨hprime.1, odd_of_prime_gt_two hprime (by omega), hprime.2⟩
  · intro a ha
    exact ((mem_intervalPrimes h a).1 ha).2.1
  · intro a ha
    have h := ((mem_intervalPrimes h a).1 ha).2.2
    rwa [Nat.pow_succ, Nat.mul_comm] at h

-- This is the unconditional version of the prime-ratio conclusion.
theorem unconditional_unbounded_prime_ratio :
    ∀ k : Nat, ∃ (xs : List Nat) (m : Nat),
      DistinctOddPrimes xs ∧ 0 < m ∧ xs.max? = some m ∧ k*m ≤ xs.sum :=
  Weights.unbounded_prime_ratio unconditional_dyadic_supply

#print axioms prime_dvd
#print axioms smooth_decomp
#print axioms prod_mem_cores
#print axioms smooth_mem
#print axioms badList_length
#print axioms bad_mem
#print axioms interval_count_unbounded
#print axioms unconditional_dyadic_supply
#print axioms unconditional_unbounded_prime_ratio

end PrimeSupply

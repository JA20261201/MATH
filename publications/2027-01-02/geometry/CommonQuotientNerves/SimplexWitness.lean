import Std

/-! Arithmetic sharpness witness in the zero-sum lattice on k+1
coordinates. The generators in family i exclude j=i. Strictly positive
integral combinations of every family cannot agree, but after deleting
any one family an explicit integral combination is common to all others.
No geometric realization is asserted here. -/
namespace SimplexWitness

def sumI : (n : Nat) → (Fin n → Int) → Int
  | 0, _ => 0
  | n+1, f => f 0 + sumI n (fun i => f i.succ)

theorem sumI_congr (n : Nat) (f g : Fin n → Int) (h : ∀ i, f i = g i) :
    sumI n f = sumI n g := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change f 0 + sumI n (fun i => f i.succ) = g 0 + sumI n (fun i => g i.succ)
    rw [h 0, ih _ _ (fun i => h i.succ)]

theorem sumI_add (n : Nat) (f g : Fin n → Int) :
    sumI n (fun i => f i + g i) = sumI n f + sumI n g := by
  induction n with
  | zero => simp [sumI]
  | succ n ih =>
    change f 0+g 0+sumI n (fun i => f i.succ+g i.succ) =
      f 0+sumI n (fun i => f i.succ)+(g 0+sumI n (fun i => g i.succ))
    rw [ih]
    omega

theorem sumI_mul (n : Nat) (a : Int) (f : Fin n → Int) :
    sumI n (fun i => a * f i) = a * sumI n f := by
  induction n with
  | zero => simp [sumI]
  | succ n ih =>
    change a*f 0+sumI n (fun i => a*f i.succ) = a*(f 0+sumI n (fun i => f i.succ))
    rw [ih,Int.mul_add]

theorem sumI_neg (n : Nat) (f : Fin n → Int) :
    sumI n (fun i => -f i) = -sumI n f := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change -f 0 + sumI n (fun i => -f i.succ) = -(f 0 + sumI n (fun i => f i.succ))
    rw [ih]
    omega

theorem sumI_sub (n : Nat) (f g : Fin n → Int) :
    sumI n (fun i => f i - g i) = sumI n f - sumI n g := by
  simp only [Int.sub_eq_add_neg, sumI_add, sumI_neg]

theorem sumI_const (n : Nat) (a : Int) : sumI n (fun _ => a) = (n : Int)*a := by
  induction n with
  | zero => simp [sumI]
  | succ n ih =>
    change a + sumI n (fun _ => a) = ((n+1 : Nat) : Int)*a
    rw [ih,Int.natCast_succ,Int.add_mul,Int.one_mul,Int.add_comm]

theorem sumI_delta (n : Nat) (l : Fin n) (a : Int) :
    sumI n (fun j => if j = l then a else 0) = a := by
  induction n with
  | zero => exact Fin.elim0 l
  | succ n ih =>
    refine Fin.cases ?_ (fun l => ?_) l
    · change (if (0 : Fin (n+1)) = 0 then a else 0) +
        sumI n (fun j => if j.succ = 0 then a else 0) = a
      simp only [ite_true, Fin.succ_ne_zero, ite_false, sumI_const, Int.mul_zero,Int.add_zero]
    · change (if (0 : Fin (n+1)) = l.succ then a else 0) +
        sumI n (fun j => if j.succ = l.succ then a else 0) = a
      simp only [Ne.symm (Fin.succ_ne_zero l), ite_false, Fin.succ_inj, Int.zero_add]
      exact ih l

theorem sumI_nonnegative (n : Nat) (f : Fin n → Int) (h : ∀ i, 0 ≤ f i) :
    0 ≤ sumI n f := by
  induction n with
  | zero => simp [sumI]
  | succ n ih =>
    change 0 ≤ f 0 + sumI n (fun i => f i.succ)
    exact Int.add_nonneg (h 0) (ih _ (fun i => h i.succ))

theorem sumI_member_le (n : Nat) (f : Fin n → Int) (h : ∀ i, 0 ≤ f i) (l : Fin n) :
    f l ≤ sumI n f := by
  induction n with
  | zero => exact Fin.elim0 l
  | succ n ih =>
    refine Fin.cases ?_ (fun l => ?_) l
    · change f 0 ≤ f 0 + sumI n (fun i => f i.succ)
      have hh := sumI_nonnegative n (fun i => f i.succ) (fun i => h i.succ)
      omega
    · change f l.succ ≤ f 0 + sumI n (fun i => f i.succ)
      have hh := ih (fun i => f i.succ) (fun i => h i.succ) l
      have h0 := h 0
      omega

theorem sumI_exclude (n : Nat) (f : Fin n → Int) (i : Fin n) :
    sumI n (fun j => if j = i then 0 else f j) = sumI n f - f i := by
  have h := sumI_congr n (fun j => if j = i then 0 else f j)
      (fun j => f j - if j = i then f i else 0) (by
        intro j
        by_cases hj : j=i
        · simp [hj]
        · simp [hj])
  rw [h,sumI_sub,sumI_delta]

def v (k : Nat) (j c : Fin (k+1)) : Int :=
  1 - (if c = j then ((k+1 : Nat) : Int) else 0)

theorem v_diagonal (k : Nat) (j : Fin (k+1)) : v k j j = -(k : Int) := by
  simp [v]
  omega

theorem v_off (k : Nat) {j c : Fin (k+1)} (h : c ≠ j) : v k j c = 1 := by
  simp [v,h]

theorem v_sum (k : Nat) (j : Fin (k+1)) :
    sumI (k+1) (v k j) = 0 := by
  unfold v
  rw [sumI_sub, sumI_const, sumI_delta]
  simp

theorem sum_v (k : Nat) (c : Fin (k+1)) :
    sumI (k+1) (fun j => v k j c) = 0 := by
  have h : ∀ j : Fin (k+1), v k j c = v k c j := by
    intro j
    simp [v,eq_comm]
  rw [sumI_congr _ _ _ h]
  exact v_sum k c

def g (k : Nat) (i j c : Fin (k+1)) : Int :=
  (2*(k : Int))*v k j c + v k i c

theorem g_sum (k : Nat) (i j : Fin (k+1)) :
    sumI (k+1) (g k i j) = 0 := by
  unfold g
  rw [sumI_add,sumI_mul,v_sum,v_sum]
  simp

theorem g_own_positive (k : Nat) (hk : 1 ≤ k)
    (i j : Fin (k+1)) (h : j ≠ i) : 0 < g k i j i := by
  rw [g,v_off k (Ne.symm h),v_diagonal]
  omega

theorem sum_other_g (k : Nat) (i c : Fin (k+1)) :
    sumI (k+1) (fun j => if j = i then 0 else g k i j c) = -(k : Int)*v k i c := by
  rw [sumI_exclude]
  unfold g
  rw [sumI_add,sumI_mul,sum_v,sumI_const]
  simp only [Int.mul_zero,Int.zero_add,Int.natCast_succ]
  -- (k+1)vi - (2k vi+vi) = -k vi
  rw [Int.add_mul, show 2*(k : Int) = (k : Int)+k by omega, Int.add_mul, Int.neg_mul]
  omega

/-- Coefficients are unrestricted at the excluded index, where the term
is always zero. All other coefficients must be strictly positive. -/
def positiveCoeffs (k : Nat) (i : Fin (k+1)) (a : Fin (k+1) → Int) : Prop :=
  ∀ j, j ≠ i → 0 < a j

def combo (k : Nat) (i : Fin (k+1)) (a : Fin (k+1) → Int) (c : Fin (k+1)) : Int :=
  sumI (k+1) (fun j => if j = i then 0 else a j * g k i j c)

-- Interchange two independent finite summations.
theorem sumI_swap (m n : Nat) (f : Fin m → Fin n → Int) :
    sumI m (fun i => sumI n (f i)) = sumI n (fun j => sumI m (fun i => f i j)) := by
  induction m with
  | zero =>
    change 0 = sumI n (fun _ => 0)
    rw [sumI_const,Int.mul_zero]
  | succ m ih =>
    change sumI n (f 0) + sumI m (fun i => sumI n (f i.succ)) =
      sumI n (fun j => f 0 j + sumI m (fun i => f i.succ j))
    rw [sumI_add,ih]

theorem combo_zero_sum (k : Nat) (i : Fin (k+1)) (a : Fin (k+1) → Int) :
    sumI (k+1) (combo k i a) = 0 := by
  unfold combo
  rw [sumI_swap]
  have h : ∀ j : Fin (k+1), sumI (k+1) (fun c => if j = i then 0 else a j*g k i j c) = 0 := by
    intro j
    by_cases hj : j=i
    · simp [hj,sumI_const]
    · simp only [ite_eq_right hj,sumI_mul,g_sum,Int.mul_zero]
  rw [sumI_congr _ _ (fun _ => 0) h,sumI_const,Int.mul_zero]

theorem distinct_coord (k : Nat) (hk : 1 ≤ k) (i : Fin (k+1)) :
    ∃ j : Fin (k+1), j ≠ i := by
  let a : Fin (k+1) := 0
  let b : Fin (k+1) := ⟨1,by omega⟩
  by_cases hi : a=i
  · refine ⟨b,?_⟩
    intro he
    have h := congrArg Fin.val (he.trans hi.symm)
    change 1 = 0 at h
    omega
  · exact ⟨a,hi⟩

theorem combo_own_positive (k : Nat) (hk : 1 ≤ k) (i : Fin (k+1))
    (a : Fin (k+1) → Int) (ha : positiveCoeffs k i a) :
    0 < combo k i a i := by
  have hn (j : Fin (k+1)) : 0 ≤ if j=i then 0 else a j*g k i j i := by
    by_cases hj : j=i
    · simp [hj]
    · simp only [ite_eq_right hj]
      exact Int.le_of_lt (Int.mul_pos (ha j hj) (g_own_positive k hk i j hj))
  obtain ⟨j,hj⟩ := distinct_coord k hk i
  have hp : 0 < if j=i then 0 else a j*g k i j i := by
    simp only [ite_eq_right hj]
    exact Int.mul_pos (ha j hj) (g_own_positive k hk i j hj)
  exact Int.lt_of_lt_of_le hp (sumI_member_le _ _ hn j)

-- If every entry of a nonempty vector is positive then so is its sum.
theorem sumI_positive (n : Nat) (f : Fin (n+1) → Int) (h : ∀ i, 0 < f i) :
    0 < sumI (n+1) f :=
  Int.lt_of_lt_of_le (h 0) (sumI_member_le _ _ (fun i => Int.le_of_lt (h i)) 0)

theorem no_global_witness (k : Nat) (hk : 1 ≤ k) :
    ¬ ∃ x : Fin (k+1) → Int, ∀ i, ∃ a : Fin (k+1) → Int,
      positiveCoeffs k i a ∧ ∀ c, combo k i a c = x c := by
  rintro ⟨x,hx⟩
  have hp : ∀ i, 0 < x i := by
    intro i
    obtain ⟨a,ha,he⟩ := hx i
    rw [← he i]
    exact combo_own_positive k hk i a ha
  obtain ⟨a,_,he⟩ := hx 0
  have hsum := sumI_congr (k+1) (combo k 0 a) x he
  rw [combo_zero_sum] at hsum
  have hpos := sumI_positive k x hp
  omega

def deleteCoeffs (k : Nat) (l : Fin (k+1)) (j : Fin (k+1)) : Int :=
  if j=l then (k+1 : Nat) else 1

def deleteWitness (k : Nat) (l c : Fin (k+1)) : Int :=
  (2*(k : Int)*(k : Int))*v k l c

theorem delete_coeff_positive (k : Nat) (i l : Fin (k+1)) :
    positiveCoeffs k i (deleteCoeffs k l) := by
  intro j _
  unfold deleteCoeffs
  split <;> omega

theorem delete_combo (k : Nat) (i l : Fin (k+1)) (h : l ≠ i) (c : Fin (k+1)) :
    combo k i (deleteCoeffs k l) c = deleteWitness k l c := by
  unfold combo
  have hsplit : ∀ j : Fin (k+1),
      (if j=i then 0 else deleteCoeffs k l j*g k i j c) =
      (if j=i then 0 else g k i j c) + (if j=l then (k : Int)*g k i l c else 0) := by
    intro j
    by_cases hj : j=i
    · subst j
      simp [Ne.symm h]
    · by_cases hl : j=l
      · subst j
        simp only [deleteCoeffs,ite_eq_right h,ite_true,Int.natCast_succ,Int.add_mul,Int.one_mul]
        omega
      · simp [hj,hl,deleteCoeffs]
  rw [sumI_congr _ _ _ hsplit,sumI_add,sum_other_g,sumI_delta]
  unfold deleteWitness g
  rw [Int.mul_add, Int.neg_mul]
  have hprod : (k : Int) * ((2*(k : Int))*v k l c) = (2*(k : Int)*(k : Int))*v k l c := by
    rw [← Int.mul_assoc, Int.mul_comm (k : Int) (2*(k : Int))]
  rw [hprod]
  omega

theorem deleted_family_witness (k : Nat) (l : Fin (k+1)) :
    ∃ x : Fin (k+1) → Int, ∀ i, i ≠ l →
      ∃ a : Fin (k+1) → Int, positiveCoeffs k i a ∧ ∀ c, combo k i a c = x c := by
  refine ⟨deleteWitness k l,?_⟩
  intro i hi
  exact ⟨deleteCoeffs k l, delete_coeff_positive k i l, delete_combo k i l (Ne.symm hi)⟩

theorem sharpness (k : Nat) (hk : 1 ≤ k) :
    (¬ ∃ x : Fin (k+1) → Int, ∀ i, ∃ a : Fin (k+1) → Int,
      positiveCoeffs k i a ∧ ∀ c, combo k i a c = x c) ∧
    (∀ l : Fin (k+1), ∃ x : Fin (k+1) → Int, ∀ i, i ≠ l →
      ∃ a : Fin (k+1) → Int, positiveCoeffs k i a ∧ ∀ c, combo k i a c = x c) :=
  ⟨no_global_witness k hk, deleted_family_witness k⟩

#print axioms v_sum
#print axioms g_sum
#print axioms g_own_positive
#print axioms sum_other_g
#print axioms combo_zero_sum
#print axioms combo_own_positive
#print axioms no_global_witness
#print axioms delete_combo
#print axioms sharpness

end SimplexWitness

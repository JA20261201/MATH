import Std

/- Monomial path arithmetic, including the extra column at index m.
   Index zero denotes the heavy edge. Exponents are untruncated until
   the two kernel tests. -/
namespace Contrast

variable {q k m i : Nat}

def next (m i : Nat) := if i = m then 1 else if i+1 = m then 0 else i+1

def low (q k : Nat) := q - (k - q + 1)

def high (q k m : Nat) := q+1+(m-1)*(k-q+1)

def wt (q k m i : Nat) := if i = m then 2 else if i = 0 then high q k m else low q k

def path (q k m i : Nat) : Nat → Nat × Nat
  | 0 => (i, 0)
  | n+1 =>
    let p := path q k m (next m i) n
    (p.1, wt q k m i + p.2)

theorem concat (q k m i a b : Nat) :
    path q k m i (a+b) =
      let u := path q k m i a
      let v := path q k m u.1 b
      (v.1, u.2 + v.2) := by
  induction a generalizing i with
  | zero => simp [path]
  | succ a ih =>
    rw [Nat.succ_add, path, ih]
    simp only [path, Nat.add_assoc]

theorem partial_turn (q k m : Nat) {i : Nat} (hi : 0 < i) (him : i ≤ m) :
    path q k m 0 i = (if i = m then 0 else i, high q k m + (i-1)*low q k) := by
  induction i with
  | zero => omega
  | succ i ih =>
    by_cases h : i = 0
    · subst i
      simp [path, next, wt, show 0 ≠ m by omega]
    · rw [concat, ih (by omega) (by omega)]
      simp [path, next, wt, show i ≠ m by omega, h,
        show (i+1)-1 = (i-1)+1 by omega, Nat.succ_mul, Nat.add_assoc]

theorem total (hm : 2 ≤ m) (hu : k ≤ 2*q-3) (hq : 4 ≤ q) (hk : q ≤ k) :
    high q k m + (m-1)*low q k = q*m+1 := by
  unfold high
  have h : k-q+1 + low q k = q := by unfold low; omega
  rw [Nat.add_assoc, ← Nat.mul_add, h, Nat.mul_comm (m-1) q,
    Nat.mul_sub, Nat.mul_one]
  have := Nat.mul_le_mul_left q (show 1 ≤ m by omega)
  omega

theorem turn (hm : 2 ≤ m) (hu : k ≤ 2*q-3) (hq : 4 ≤ q) (hk : q ≤ k)
    (hi : i < m) : path q k m i m = (i, q*m+1) := by
  have h0 := partial_turn q k m (i:=m) (by omega) (Nat.le_refl _)
  rw [ite_eq_left rfl, total hm hu hq hk] at h0
  by_cases e : i = 0
  · subst i; exact h0
  have h := partial_turn q k m (i:=i) (by omega) (by omega)
  rw [ite_eq_right (by omega)] at h
  have ea := concat q k m 0 i m
  rw [Nat.add_comm, concat q k m 0 m i, h0, h] at ea
  have ec := congrArg Prod.fst ea
  have ed := congrArg Prod.snd ea
  simp only [h] at ec ed
  exact Prod.ext ec.symm (by simp; omega)

theorem turns (hm : 2 ≤ m) (hu : k ≤ 2*q-3) (hq : 4 ≤ q) (hk : q ≤ k)
    (hi : i < m) (j : Nat) : path q k m i (j*m) = (i, j*(q*m+1)) := by
  induction j with
  | zero => simp [path]
  | succ j =>
    rename_i ih
    rw [Nat.succ_mul, concat, ih, Nat.succ_mul]
    simp only [turn hm hu hq hk hi]

theorem row (hm : 2 ≤ m) (hi : i ≤ m) : next m i < m := by
  unfold next; split <;> try split <;> omega
  omega

theorem collision (hm : 2 ≤ m) {j : Nat} (_hi : i ≤ m) (hj : j ≤ m) :
    next m i = next m j ↔ i = j ∨ (i = 0 ∧ j = m) ∨ (i = m ∧ j = 0) := by
  unfold next
  repeat' split
  all_goals omega

theorem penultimate (hm : 2 ≤ m) (hu : k ≤ 2*q-3) (hq : 4 ≤ q) (hk : q ≤ k)
    (hi : i ≤ m) :
    path q k m i (k*m+1) = (next m i, wt q k m i + k*(q*m+1)) := by
  rw [path, turns hm hu hq hk (row hm hi)]

theorem bounds (hm : 2 ≤ m) (hu : k ≤ 2*q-3) (hq : 4 ≤ q) (hk : q ≤ k) :
    2 ≤ low q k ∧ low q k + k = 2*q-1 ∧ q+1 ≤ high q k m ∧
    2*q < q*(k*m+2) ∧ k*(q*m+1) + 2*q = q*(k*m+2)+k := by
  unfold low high
  rw [Nat.mul_add k, Nat.mul_one, Nat.mul_left_comm k q m, Nat.mul_add q (k*m) 2]
  have hp := Nat.mul_pos (show 0 < q by omega)
    (Nat.mul_pos (show 0 < k by omega) (show 0 < m by omega))
  omega

theorem initial (hm : 2 ≤ m) (hu : k ≤ 2*q-3) (hq : 4 ≤ q) (hk : q ≤ k)
    (hi : i ≤ m) :
    2 ≤ wt q k m i ∧ (i ≠ 0 → wt q k m i < q*(k*m+2)) := by
  obtain ⟨_,_,_,_,_⟩ := bounds hm hu hq hk
  unfold wt
  split <;> try split <;> omega
  omega

theorem survives (hm : 2 ≤ m) (hu : k ≤ 2*q-3) (hq : 4 ≤ q) (hk : q ≤ k)
    (hi : i ≤ m) :
    (path q k m i (k*m+1)).2 < q*(k*m+2) ↔ i ≠ 0 := by
  rw [penultimate hm hu hq hk hi]
  obtain ⟨_,_,_,_,_⟩ := bounds hm hu hq hk
  simp only [wt]
  repeat' split
  all_goals omega

theorem final_power (hm : 2 ≤ m) (hu : k ≤ 2*q-3) (hq : 4 ≤ q) (hk : q ≤ k)
    (hi : i ≤ m) :
    q*(k*m+2) < (path q k m i (k*m+2)).2 := by
  rw [concat q k m i (k*m+1) 1, penultimate hm hu hq hk hi]
  simp only [path, Nat.add_zero]
  have hw := (initial hm hu hq hk (Nat.le_of_lt (row hm hi))).1
  obtain ⟨_,_,_,_,_⟩ := bounds hm hu hq hk
  by_cases hz : i = m
  · subst i
    simp only [wt, next, ite_true, show 1 ≠ m by omega,
      ite_false, Nat.one_ne_zero]
    omega
  have : low q k ≤ wt q k m i := by
    unfold wt
    rw [ite_eq_right hz]
    split <;> omega
  omega

/- The only collision of distinct columns is 0 versus m. Record the
   coefficients of input m with reversed sign so cancellation at row 1
   becomes equality of shifted coefficient sequences. No arithmetic
   structure on coefficients beyond a zero is then needed. -/
variable {V : Type} [Zero V]

def shift (a : Nat) (x : Nat → V) (j : Nat) := if a ≤ j then x (j-a) else 0

def reduced (m s : Nat) (w : Nat → Nat) (v : Nat → V) : Prop :=
  ∃ x : Nat → Nat → V, (∀ i, i ≤ m → x i 0 = v i) ∧
    (∀ i, 0 < i → i < m → ∀ j, j < s → shift (w i) (x i) j = 0) ∧
    (∀ j, j < s → shift (w 0) (x 0) j = shift (w m) (x m) j)

theorem pivot {s : Nat} {w : Nat → Nat} (hm : 2 ≤ m)
    (live : ∀ i, 0 < i → i ≤ m → w i < s)
    (heavy : w m < w 0) (v : Nat → V) :
    reduced m s w v ↔ ∀ i, 0 < i → i ≤ m → v i = 0 := by
  constructor
  · rintro ⟨x,hx,ho,hz⟩ i hi hi'
    rw [← hx i hi']
    by_cases h : i = m
    · subst i
      have t := hz (w m) (live m hi hi')
      simp [shift, Nat.not_le.mpr heavy] at t
      exact t.symm
    · have t := ho i hi (by omega) (w i) (live i hi hi')
      simpa [shift] using t
  · intro hv
    let x : Nat → Nat → V := fun i j =>
      if i = 0 ∧ j = 0 then v 0 else
      if i = m ∧ j = w 0 - w m then v 0 else 0
    refine ⟨x, ?_, ?_, ?_⟩
    · intro i hi
      by_cases h : i = 0
      · subst i; simp [x]
      · simp [x, h, hv i (by omega) hi, show 0 ≠ w 0 - w m by omega]
    · intro i hi hi' j _
      simp [shift, x, show i ≠ 0 by omega, show i ≠ m by omega]
    · intro j _
      simp [shift, x, show 0 ≠ m by omega, show m ≠ 0 by omega]
      repeat' split
      all_goals first | rfl | omega

theorem same_kernel (hm : 2 ≤ m) (hu : k ≤ 2*q-3) (hq : 4 ≤ q) (hk : q ≤ k)
    (v : Nat → V) :
    let s := q*(k*m+2)
    (reduced m s (wt q k m) v ↔ ∀ i, 0 < i → i ≤ m → v i = 0) ∧
    (reduced m s (fun i => (path q k m i (k*m+1)).2) v ↔
      ∀ i, 0 < i → i ≤ m → v i = 0) := by
  have strict : wt q k m m < wt q k m 0 := by
    have ht := (bounds hm hu hq hk).2.2.1
    simp [wt, show 0 ≠ m by omega]
    omega
  constructor
  · apply pivot hm _ strict
    exact fun i hi hi' => (initial hm hu hq hk hi').2 (by omega)
  · apply pivot hm
    · exact fun i hi hi' => (survives hm hu hq hk hi').mpr (by omega)
    · simp only [penultimate hm hu hq hk (Nat.le_refl m),
        penultimate hm hu hq hk (Nat.zero_le m)]
      omega

/- The rank lower input from saturation rules out rank m because
   m(q-1) < r-1. This last step is conditional on that obstruction. -/
theorem floor_density (hk : 4 ≤ k) (m : Nat) : (k*m+2)/k = m := by
  rw [Nat.add_comm, Nat.add_mul_div_left _ _ (by omega), Nat.div_eq_of_lt (by omega)]
  omega

theorem threshold (hq : 4 ≤ q) (hk : q ≤ k) (m : Nat) :
    m*(q-1) < k*m+2-1 := by
  have h := Nat.mul_le_mul_left m (show q-1 ≤ k by omega)
  rw [Nat.mul_comm m k] at h
  omega

theorem one_extra (hq : 4 ≤ q) (hk : q ≤ k) {c : Nat}
    (lower : m ≤ c) (upper : c ≤ m+1)
    (saturation : c = m → k*m+2-1 ≤ m*(q-1)) : c = m+1 := by
  have h := threshold hq hk m
  omega

theorem family (hq : 4 ≤ q) (j : Nat) :
    ∃ m, 2 ≤ m ∧ 2*(q^2)^(j+1) = (q+1)*m+2 := by
  have h : q^2 = (q+1)*(q-1)+1 := by
    rw [Nat.pow_two, Nat.add_mul, Nat.one_mul, Nat.mul_sub, Nat.mul_one]
    have := Nat.mul_le_mul_left q (show 1 ≤ q by omega)
    omega
  induction j with
  | zero =>
    refine ⟨2*(q-1), by omega, ?_⟩
    rw [Nat.pow_one, h, Nat.mul_add, Nat.mul_left_comm]
  | succ j ih =>
    obtain ⟨m,hm,he⟩ := ih
    refine ⟨m*q^2+2*(q-1), by omega, ?_⟩
    rw [Nat.pow_succ (q^2) (j+1), ← Nat.mul_assoc, he, Nat.add_mul,
      Nat.mul_assoc, Nat.mul_add (q+1), Nat.mul_left_comm (q+1) 2]
    have h2 : 2*q^2 = 2*((q+1)*(q-1))+2 := by rw [h, Nat.mul_add, Nat.mul_one]
    omega

theorem powers {e : Nat} (he : 2 ≤ e) (j : Nat) :
    ∃ m, 2 ≤ m ∧ 2^(2*e*(j+1)+1) = (2^e+1)*m+2 ∧
      2^e+1 ≤ 2*2^e-3 := by
  have hq : 4 ≤ 2^e := Nat.pow_le_pow_right (by decide : 0 < 2) he
  obtain ⟨m,hm,h⟩ := family hq j
  refine ⟨m,hm,?_,by omega⟩
  rw [Nat.pow_succ, Nat.mul_comm _ 2, Nat.mul_comm 2 e, Nat.pow_mul, Nat.pow_mul]
  exact h

end Contrast
#print axioms Contrast.next
#print axioms Contrast.low
#print axioms Contrast.high
#print axioms Contrast.wt
#print axioms Contrast.path
#print axioms Contrast.concat
#print axioms Contrast.partial_turn
#print axioms Contrast.total
#print axioms Contrast.turn
#print axioms Contrast.turns
#print axioms Contrast.row
#print axioms Contrast.collision
#print axioms Contrast.penultimate
#print axioms Contrast.bounds
#print axioms Contrast.initial
#print axioms Contrast.survives
#print axioms Contrast.final_power
#print axioms Contrast.shift
#print axioms Contrast.reduced
#print axioms Contrast.pivot
#print axioms Contrast.same_kernel
#print axioms Contrast.floor_density
#print axioms Contrast.threshold
#print axioms Contrast.one_extra
#print axioms Contrast.family
#print axioms Contrast.powers

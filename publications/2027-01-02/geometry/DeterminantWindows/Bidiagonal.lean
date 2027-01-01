import Std

/-! Determinantal realization of a binary homogeneous ideal power.
A completely general Laplace determinant is defined first. The specified
bidiagonal row matrix is then evaluated, using its vanishing minors and
the triangular determinant lemma. The input coefficients b_j may be
arbitrary ring elements; the ideal-membership consequence is separate.
No assertion about geometric globalization or generation of ideal powers
is made here. -/
namespace Bidiagonal

structure RingData (A : Type) where
  zero : A
  one : A
  add : A → A → A
  neg : A → A
  mul : A → A → A
  add_assoc : ∀ a b c, add (add a b) c = add a (add b c)
  add_comm : ∀ a b, add a b = add b a
  add_zero : ∀ a, add a zero = a
  neg_zero : neg zero = zero
  neg_neg : ∀ a, neg (neg a) = a
  mul_assoc : ∀ a b c, mul (mul a b) c = mul a (mul b c)
  mul_comm : ∀ a b, mul a b = mul b a
  mul_zero : ∀ a, mul a zero = zero
  mul_one : ∀ a, mul a one = a
  mul_add : ∀ a b c, mul a (add b c) = add (mul a b) (mul a c)
  mul_neg : ∀ a b, mul a (neg b) = neg (mul a b)

namespace RingData
variable {A : Type} (R : RingData A)
theorem zero_add (a : A) : R.add R.zero a = a := by rw [R.add_comm,R.add_zero]
theorem zero_mul (a : A) : R.mul R.zero a = R.zero := by rw [R.mul_comm,R.mul_zero]
theorem one_mul (a : A) : R.mul R.one a = a := by rw [R.mul_comm,R.mul_one]
theorem neg_mul (a b : A) : R.mul (R.neg a) b = R.neg (R.mul a b) := by
  rw [R.mul_comm,R.mul_neg,R.mul_comm a b]
theorem mul_swap (a b c : A) : R.mul a (R.mul b c) = R.mul b (R.mul a c) := by
  rw [← R.mul_assoc,R.mul_comm a b,R.mul_assoc]
def pow (x : A) : Nat → A
  | 0 => R.one
  | n+1 => R.mul x (pow x n)
def sign : Nat → A → A
  | 0, x => x
  | n+1, x => R.neg (sign n x)
theorem sign_neg (n : Nat) (a : A) : R.sign n (R.neg a) = R.neg (R.sign n a) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change R.neg (R.sign n (R.neg a)) = R.neg (R.neg (R.sign n a))
    rw [ih]
theorem sign_mul (n : Nat) (a b : A) :
    R.sign n (R.mul a b) = R.mul a (R.sign n b) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change R.neg (R.sign n (R.mul a b)) = R.mul a (R.neg (R.sign n b))
    rw [ih,R.mul_neg]
theorem sign_negative_power (n : Nat) (y : A) :
    R.sign n (R.pow (R.neg y) n) = R.pow y n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change R.neg (R.sign n (R.mul (R.neg y) (R.pow (R.neg y) n))) =
      R.mul y (R.pow y n)
    rw [R.neg_mul,R.sign_neg,R.neg_neg,R.sign_mul,ih]
end RingData

variable {A : Type} (R : RingData A)

/-- Alternating finite sum, beginning with the positive sign. -/
def altSum : Nat → (Nat → A) → A
  | 0, _ => R.zero
  | n+1, f => R.add (f 0) (R.neg (altSum n (fun i => f (i+1))))

def sum : Nat → (Nat → A) → A
  | 0, _ => R.zero
  | n+1, f => R.add (f 0) (sum n (fun i => f (i+1)))

theorem altSum_congr (n : Nat) (f g : Nat → A) (h : ∀ i < n, f i=g i) :
    altSum R n f = altSum R n g := by
  induction n generalizing f g with
  | zero => rfl
  | succ n ih =>
    change R.add (f 0) (R.neg (altSum R n (fun i => f (i+1)))) =
      R.add (g 0) (R.neg (altSum R n (fun i => g (i+1))))
    rw [h 0 (by omega),ih _ _ (fun i hi => h (i+1) (by omega))]

theorem altSum_zero (n : Nat) (f : Nat → A) (h : ∀ i < n, f i=R.zero) :
    altSum R n f = R.zero := by
  induction n generalizing f with
  | zero => rfl
  | succ n ih =>
    change R.add (f 0) (R.neg (altSum R n (fun i => f (i+1)))) = R.zero
    rw [h 0 (by omega),ih _ (fun i hi => h (i+1) (by omega)),R.neg_zero,R.add_zero]

theorem altSum_first (n : Nat) (f : Nat → A) (h : ∀ i, 0<i → i<n+1 → f i=R.zero) :
    altSum R (n+1) f = f 0 := by
  change R.add (f 0) (R.neg (altSum R n (fun i => f (i+1)))) = f 0
  rw [altSum_zero R n _ (fun i hi => h (i+1) (by omega) (by omega)),R.neg_zero,R.add_zero]

theorem altSum_last (n : Nat) (f : Nat → A) (h : ∀ i<n, f i=R.zero) :
    altSum R (n+1) f = R.sign n (f n) := by
  induction n generalizing f with
  | zero =>
    change R.add (f 0) (R.neg R.zero) = f 0
    rw [R.neg_zero,R.add_zero]
  | succ n ih =>
    change R.add (f 0) (R.neg (altSum R (n+1) (fun i => f (i+1)))) =
      R.neg (R.sign n (f (n+1)))
    rw [h 0 (by omega),ih _ (fun i hi => h (i+1) (by omega)),R.zero_add]

theorem altSum_ends (n : Nat) (f : Nat → A) (h : ∀ i, 0<i → i<n+1 → f i=R.zero) :
    altSum R (n+2) f = R.add (f 0) (R.sign (n+1) (f (n+1))) := by
  change R.add (f 0) (R.neg (altSum R (n+1) (fun i => f (i+1)))) = _
  rw [altSum_last R n _ (fun i hi => h (i+1) (by omega) (by omega))]
  rfl

theorem sum_congr (n : Nat) (f g : Nat → A) (h : ∀ i<n, f i=g i) :
    sum R n f = sum R n g := by
  induction n generalizing f g with
  | zero => rfl
  | succ n ih =>
    change R.add (f 0) (sum R n (fun i => f (i+1))) =
      R.add (g 0) (sum R n (fun i => g (i+1)))
    rw [h 0 (by omega),ih _ _ (fun i hi => h (i+1) (by omega))]

theorem sum_mul (n : Nat) (a : A) (f : Nat → A) :
    sum R n (fun i => R.mul a (f i)) = R.mul a (sum R n f) := by
  induction n generalizing f with
  | zero => change R.zero = R.mul a R.zero; rw [R.mul_zero]
  | succ n ih =>
    change R.add (R.mul a (f 0)) (sum R n (fun i => R.mul a (f (i+1)))) =
      R.mul a (R.add (f 0) (sum R n (fun i => f (i+1))))
    rw [ih,R.mul_add]

abbrev Matrix (A : Type) := Nat → Nat → A
def skip (i r : Nat) : Nat := if r < i then r else r+1

def minor (M : Matrix A) (i : Nat) : Matrix A :=
  fun r c => M (skip i r) (c+1)

theorem skip_lt (n i r : Nat) (hr : r<n) : skip i r < n+1 := by
  unfold skip
  split <;> omega

/-- General determinant by recursive Laplace expansion down column 0.
Only the first n rows/columns are used. -/
def det : Nat → Matrix A → A
  | 0, _ => R.one
  | n+1, M => altSum R (n+1) (fun i => R.mul (M i 0) (det n (minor M i)))

theorem det_congr (n : Nat) (M N : Matrix A)
    (h : ∀ r c, r<n → c<n → M r c=N r c) : det R n M=det R n N := by
  induction n generalizing M N with
  | zero => rfl
  | succ n ih =>
    change altSum R (n+1) (fun i => R.mul (M i 0) (det R n (minor M i))) =
      altSum R (n+1) (fun i => R.mul (N i 0) (det R n (minor N i)))
    apply altSum_congr
    intro i hi
    rw [h i 0 hi (by omega),ih _ _]
    intro r c hr hc
    exact h (skip i r) (c+1) (skip_lt n i r hr) (by omega)

theorem det_zero_row (n : Nat) (M : Matrix A) (r : Nat) (hr : r<n)
    (h : ∀ c<n, M r c=R.zero) : det R n M=R.zero := by
  induction n generalizing M r with
  | zero => omega
  | succ n ih =>
    change altSum R (n+1) (fun i => R.mul (M i 0) (det R n (minor M i))) = R.zero
    apply altSum_zero
    intro i hi
    by_cases he : i=r
    · subst i
      rw [h 0 (by omega),R.zero_mul]
    · have hminor : det R n (minor M i) = R.zero := by
        by_cases hb : r<i
        · apply ih (minor M i) r (by omega)
          intro c hc
          unfold minor skip
          rw [ite_eq_left hb]
          exact h (c+1) (by omega)
        · have hgt : i<r := by omega
          have hh : ¬ r-1<i := by omega
          apply ih (minor M i) (r-1) (by omega)
          intro c hc
          unfold minor skip
          rw [ite_eq_right hh]
          have he' : r-1+1=r := by omega
          rw [he']
          exact h (c+1) (by omega)
      rw [hminor,R.mul_zero]

theorem det_lower_const (n : Nat) (M : Matrix A) (d : A)
    (diag : ∀ r<n, M r r=d)
    (above : ∀ r c, r<c → c<n → M r c=R.zero) :
    det R n M=R.pow d n := by
  induction n generalizing M with
  | zero => rfl
  | succ n ih =>
    change altSum R (n+1) (fun i => R.mul (M i 0) (det R n (minor M i))) =
      R.mul d (R.pow d n)
    rw [altSum_first]
    · rw [diag 0 (by omega),ih (minor M 0)]
      · intro r hr
        unfold minor skip
        rw [ite_eq_right (show ¬ r<0 by omega)]
        exact diag (r+1) (by omega)
      · intro r c hrc hc
        unfold minor skip
        rw [ite_eq_right (show ¬ r<0 by omega)]
        exact above (r+1) (c+1) (by omega) (by omega)
    · intro i hip hin
      have hminor : det R n (minor M i)=R.zero := by
        apply det_zero_row R n (minor M i) 0 (by omega)
        intro c hc
        unfold minor skip
        rw [ite_eq_left hip]
        exact above 0 (c+1) (by omega) (by omega)
      rw [hminor,R.mul_zero]

/-- n bidiagonal rows [x,-y], then the row b; dimension n+1. -/
def chain (n : Nat) (x y : A) (b : Nat → A) : Matrix A :=
  fun r c => if r<n then
      if c=r then x else if c=r+1 then R.neg y else R.zero
    else b c

def target (n : Nat) (x y : A) (b : Nat → A) : A :=
  sum R (n+1) (fun j => R.mul (R.mul (b j) (R.pow x j)) (R.pow y (n-j)))

theorem target_succ (n : Nat) (x y : A) (b : Nat → A) :
    target R (n+1) x y b =
      R.add (R.mul x (target R n x y (fun j => b (j+1))))
        (R.mul (b 0) (R.pow y (n+1))) := by
  unfold target
  change R.add (R.mul (R.mul (b 0) R.one) (R.pow y (n+1)))
    (sum R (n+1) (fun j => R.mul (R.mul (b (j+1)) (R.pow x (j+1))) (R.pow y ((n+1)-(j+1))))) =
      R.add (R.mul x (sum R (n+1) (fun j => R.mul (R.mul (b (j+1)) (R.pow x j)) (R.pow y (n-j)))))
        (R.mul (b 0) (R.pow y (n+1)))
  rw [R.mul_one,R.add_comm (R.mul (b 0) (R.pow y (n+1))),← sum_mul]
  apply congrArg (fun a => R.add a (R.mul (b 0) (R.pow y (n+1))))
  apply sum_congr
  intro j _
  have hh : n+1-(j+1)=n-j := by omega
  rw [hh]
  change R.mul (R.mul (b (j+1)) (R.mul x (R.pow x j))) (R.pow y (n-j)) =
    R.mul x (R.mul (R.mul (b (j+1)) (R.pow x j)) (R.pow y (n-j)))
  rw [R.mul_swap (b (j+1)) x,R.mul_assoc x]

-- The two Laplace minors giving the terms are calculated from the
-- general determinant, not introduced as a recurrence for chain.
theorem minor_first_chain (n : Nat) (x y : A) (b : Nat → A) :
    det R (n+1) (minor (chain R (n+1) x y b) 0) =
      det R (n+1) (chain R n x y (fun j => b (j+1))) := by
  apply det_congr
  intro r c hr hc
  unfold minor skip chain
  rw [ite_eq_right (show ¬ r<0 by omega)]
  by_cases h : r<n
  · have h' : r+1<n+1 := by omega
    simp only [ite_eq_left h,ite_eq_left h',Nat.succ_inj]
  · have h' : ¬ r+1<n+1 := by omega
    simp only [ite_eq_right h,ite_eq_right h']

theorem minor_last_chain (n : Nat) (x y : A) (b : Nat → A) :
    det R (n+1) (minor (chain R (n+1) x y b) (n+1)) =
      R.pow (R.neg y) (n+1) := by
  apply det_lower_const
  · intro r hr
    unfold minor skip chain
    rw [ite_eq_left hr,ite_eq_left hr]
    simp only [ite_eq_right (show r+1≠r by omega),ite_true]
  · intro r c hrc hc
    have hr : r<n+1 := by omega
    unfold minor skip chain
    rw [ite_eq_left hr,ite_eq_left hr]
    rw [ite_eq_right (show c+1≠r by omega),ite_eq_right (show c+1≠r+1 by omega)]

theorem determinant_identity (n : Nat) (x y : A) (b : Nat → A) :
    det R (n+1) (chain R n x y b) = target R n x y b := by
  induction n generalizing b with
  | zero =>
    simp only [det,altSum,chain,ite_eq_right (show ¬ (0:Nat)<0 by omega),
      R.mul_one,R.neg_zero,R.add_zero,target,sum,RingData.pow,Nat.sub_self]
  | succ n ih =>
    change altSum R (n+2) (fun i => R.mul (chain R (n+1) x y b i 0)
      (det R (n+1) (minor (chain R (n+1) x y b) i))) = _
    rw [altSum_ends]
    · rw [minor_first_chain,minor_last_chain,ih,target_succ]
      have h0 : chain R (n+1) x y b 0 0=x := by
        simp [chain]
      have hn : chain R (n+1) x y b (n+1) 0=b 0 := by simp [chain]
      rw [h0,hn,R.sign_mul,R.sign_negative_power]
    · intro i hip hin
      have hi0 : chain R (n+1) x y b i 0=R.zero := by
        unfold chain
        rw [ite_eq_left hin,ite_eq_right (show (0:Nat)≠i by omega),
            ite_eq_right (show (0:Nat)≠i+1 by omega)]
      rw [hi0,R.zero_mul]

/-- All actual matrix entries lie in the specified ideal, using only
zero and negation closure in addition to the hypotheses on x,y,b_j. -/
theorem chain_entries (n : Nat) (x y : A) (b : Nat → A) (I : A → Prop)
    (hz : I R.zero) (hneg : ∀ a, I a → I (R.neg a))
    (hx : I x) (hy : I y) (hb : ∀ j<n+1, I (b j)) :
    ∀ r c, r<n+1 → c<n+1 → I (chain R n x y b r c) := by
  intro r c _ hc
  unfold chain
  split
  · split
    · exact hx
    · split
      · exact hneg y hy
      · exact hz
  · exact hb c hc

theorem ideal_determinant (n : Nat) (x y : A) (b : Nat → A) (I : A → Prop)
    (hz : I R.zero) (hneg : ∀ a, I a → I (R.neg a))
    (hx : I x) (hy : I y) (hb : ∀ j<n+1, I (b j)) :
    ∃ M : Matrix A, det R (n+1) M=target R n x y b ∧
      ∀ r c, r<n+1 → c<n+1 → I (M r c) :=
  ⟨chain R n x y b,determinant_identity R n x y b,
    chain_entries R n x y b I hz hneg hx hy hb⟩

/-- The same determinant on actual k-by-k matrices indexed by Fin k. -/
abbrev FinMatrix (A : Type) (k : Nat) := Fin k → Fin k → A

def extend {k : Nat} (M : FinMatrix A k) : Matrix A :=
  fun r c => if hr : r<k then if hc : c<k then M ⟨r,hr⟩ ⟨c,hc⟩ else R.zero else R.zero

def finiteDet {k : Nat} (M : FinMatrix A k) : A := det R k (extend R M)

theorem finite_det_restrict (k : Nat) (M : Matrix A) :
    finiteDet R (fun r c : Fin k => M r.val c.val) = det R k M := by
  unfold finiteDet
  apply det_congr
  intro r c hr hc
  simp [extend,hr,hc]

/-- With k≥1 and a supplied expression for a in the binary ideal power,
    the actual k-by-k matrix with entries in I has determinant a. -/
theorem ideal_finite_determinant (k : Nat) (hk : 1 ≤ k)
    (x y a : A) (b : Nat → A) (I : A → Prop)
    (hz : I R.zero) (hneg : ∀ z, I z → I (R.neg z))
    (hx : I x) (hy : I y) (hb : ∀ j<k, I (b j))
    (representation : a = sum R k (fun j =>
       R.mul (R.mul (b j) (R.pow x j)) (R.pow y (k-1-j)))) :
    ∃ M : FinMatrix A k, finiteDet R M=a ∧ ∀ r c, I (M r c) := by
  let n := k-1
  have he : n+1=k := by dsimp [n]; omega
  let M := chain R n x y b
  refine ⟨fun r c => M r.val c.val, ?_, ?_⟩
  · rw [finite_det_restrict,← he]
    change det R (n+1) (chain R n x y b) = a
    rw [determinant_identity,representation]
    unfold target
    rw [he]
  · intro r c
    apply chain_entries R n x y b I hz hneg hx hy
    · intro j hj
      rw [he] at hj
      exact hb j hj
    · rw [he]; exact r.isLt
    · rw [he]; exact c.isLt

#print axioms det_congr
#print axioms det_zero_row
#print axioms det_lower_const
#print axioms minor_first_chain
#print axioms minor_last_chain
#print axioms determinant_identity
#print axioms chain_entries
#print axioms ideal_determinant
#print axioms ideal_finite_determinant

end Bidiagonal

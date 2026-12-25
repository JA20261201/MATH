import Std
namespace Yeo.SingleSkewEdge
variable {ι : Type}
abbrev Mat (ι : Type) := ι → ι → Int
def tr (A : Mat ι) : Mat ι := fun i j => A j i
def skew (A : Mat ι) : Mat ι := fun i j => A i j - A j i
def total (xs : List ι) (f : ι → Int) : Int := match xs with
  | [] => 0
  | a :: as => f a + total as f
def mul (xs : List ι) (A B : Mat ι) : Mat ι :=
  fun i j => total xs (fun k => A i k * B k j)
theorem prod_diff (xs : List ι) (A : Mat ι) (i j : ι) :
    mul xs A (skew A) i j + mul xs (skew A) (tr A) i j =
    mul xs A A i j - mul xs (tr A) (tr A) i j := by
  induction xs with
  | nil => simp [mul, total]
  | cons a as ih =>
    simp only [mul, total, skew, tr] at ih ⊢
    grind
theorem identity (xs : List ι) (A : Mat ι) (T : Int)
    (h : ∀ i j, mul xs A A i j = T * A i j)
    (ht : ∀ i j, mul xs (tr A) (tr A) i j = T * tr A i j) (i j : ι) :
    mul xs A (skew A) i j + mul xs (skew A) (tr A) i j = T * skew A i j := by
  rw [prod_diff, h, ht]; simp [tr, skew, Int.mul_sub]
theorem total_zero (xs : List ι) (f : ι → Int) (h : ∀ i ∈ xs, f i = 0) :
    total xs f = 0 := by
  induction xs with
  | nil => rfl
  | cons a as ih =>
    simp only [total]
    rw [h a (by simp), ih (by intro i hi; exact h i (by simp [hi]))]
    rfl
theorem transpose_square (xs : List ι) (A : Mat ι) (i j : ι) :
    mul xs (tr A) (tr A) i j = mul xs A A j i := by
  induction xs with
  | nil => rfl
  | cons a as ih =>
    simp only [mul, tr, total] at ih ⊢
    grind
/-- Finite matrix multiplication is taken over the explicitly enumerated
basis i :: j :: rest (hcover and nodup make this the ordinary product). -/
theorem reducing {A : Mat ι} {T e : Int} {i j : ι} {rest : List ι}
    (_hcover : ∀ k : ι, k ∈ i :: j :: rest)
    (hnodup : (i :: j :: rest).Nodup)
    (he : e ≠ 0) (hedge : skew A i j = e)
    (hoff : ∀ k l, k ≠ i → k ≠ j → skew A k l = 0)
    (hsq : ∀ k l, mul (i :: j :: rest) A A k l = T * A k l)
    (k : ι) (hki : k ≠ i) (hkj : k ≠ j) :
    A k i = 0 ∧ A k j = 0 ∧ A i k = 0 ∧ A j k = 0 := by
  have hrs : ∀ a ∈ rest, a ≠ i ∧ a ≠ j := by
    intro a ha
    simp only [List.nodup_cons] at hnodup
    constructor
    · intro h; subst a; exact hnodup.1 (by simp [ha])
    · intro h; subst a; exact hnodup.2.1 ha
  have ht : ∀ a b, mul (i :: j :: rest) (tr A) (tr A) a b = T * tr A a b :=
    fun a b => (transpose_square _ _ _ _).trans (hsq b a)
  have hz (a : ι) : mul (i :: j :: rest) (skew A) (tr A) k a = 0 :=
    total_zero _ _ (by intro x _; simp [hoff k x hki hkj])
  have hb (a : ι) : mul (i :: j :: rest) A (skew A) k a = 0 := by
    have h := identity _ A T hsq ht k a
    simpa [hz, hoff k a hki hkj] using h
  have hr (a : ι) : total rest (fun x => A k x * skew A x a) = 0 :=
    total_zero _ _ (by intro x hx; simp [hoff x a (hrs x hx).1 (hrs x hx).2])
  have hd (a : ι) : skew A a a = 0 := by simp [skew]
  have hrji : skew A j i = -e := by simp [skew] at hedge ⊢; omega
  have hi := hb j
  have hj := hb i
  simp only [mul, total, hr, hd, hedge, hrji, Int.mul_zero, Int.zero_add, Int.add_zero] at hi hj
  have h1 : A k i = 0 := (Int.mul_eq_zero.mp hi).resolve_right he
  have h2 : A k j = 0 := (Int.mul_eq_zero.mp hj).resolve_right (by omega)
  have s1 := hoff k i hki hkj
  have s2 := hoff k j hki hkj
  simp only [skew] at s1 s2
  exact ⟨h1,h2, by omega, by omega⟩
#print axioms reducing
#print axioms identity
end Yeo.SingleSkewEdge

import Std

/-!
A scoped integer arithmetic subcertificate for the Q8 obstruction and
three-lift dimension packing. This is not a formalization of group algebras,
secant varieties, or the entire theorem. The concrete matrix operations
are ordinary signed Laplace expansion, cofactor transpose (adjugate), and
finite matrix multiplication. All closed computations use the Lean kernel.
-/

namespace GroupLiftCertificates

abbrev Mat (n : Nat) := Fin n → Fin n → Int

def skipIdx {n : Nat} (r : Fin (n+1)) (i : Fin n) : Fin (n+1) :=
  ⟨if i.val < r.val then i.val else i.val+1, by
    split <;> omega⟩

def minor {n : Nat} (A : Mat (n+1)) (i j : Fin (n+1)) : Mat n :=
  fun x y => A (skipIdx i x) (skipIdx j y)

def sign (n : Nat) : Int := if n % 2 = 0 then 1 else -1

-- Zero entries contribute zero in the Laplace expansion. The shortcut is
-- only computational, so a permutation-sparse 7×7 determinant stays tiny.
def determinant : (n : Nat) → Mat n → Int
  | 0, _ => 1
  | n+1, A =>
      (List.finRange (n+1)).foldl
        (fun acc j => if A 0 j = 0 then acc
          else acc + sign j.val * A 0 j * determinant n (minor A 0 j)) 0

/-- Each individual recursive term is precisely the ordinary signed
    Laplace summand, including the zero entries. -/
theorem laplace_accumulator {n : Nat} (A : Mat (n+1))
    (j : Fin (n+1)) (acc : Int) :
    (if A 0 j = 0 then acc
     else acc + sign j.val * A 0 j * determinant n (minor A 0 j)) =
        acc + sign j.val * A 0 j * determinant n (minor A 0 j) := by
  by_cases h : A 0 j = 0 <;> simp [h]

def adjugate {n : Nat} (A : Mat (n+1)) : Mat (n+1) :=
  fun i j => sign (i.val+j.val) * determinant n (minor A j i)

def mul {n : Nat} (A B : Mat n) : Mat n :=
  fun i j => (List.finRange n).foldl (fun s k => s + A i k * B k j) 0

def unit {n : Nat} (r c : Fin n) : Mat n :=
  fun i j => if i = r ∧ j = c then 1 else 0

def neg {n : Nat} (A : Mat n) : Mat n := fun i j => -A i j
def zero {n : Nat} : Mat n := fun _ _ => 0

def H0 : Mat 7 := fun i j =>
  if (i.val = j.val ∧ i.val < 4) ∨
      (i.val = 4 ∧ j.val = 6) ∨ (i.val = 6 ∧ j.val = 4) then 1 else 0

def HA : Mat 7 := unit 6 5
def HB : Mat 7 := unit 5 6

set_option maxRecDepth 8192
set_option maxHeartbeats 300000
theorem H0_det_zero : determinant 7 H0 = 0 := by decide

theorem H0_nonzero_six_minor :
    determinant 6 (minor H0 5 5) = -1 := by decide

theorem adjugate_H0 : ∀ i j : Fin 7, adjugate H0 i j = neg (unit 5 5) i j := by
  decide

theorem forward_product : ∀ i j : Fin 7,
    mul (mul HA (adjugate H0)) HB i j = neg (unit 6 6) i j := by
  have h : adjugate H0 = neg (unit 5 5) := by
    funext i j
    exact adjugate_H0 i j
  rw [h]
  decide

theorem reverse_product : ∀ i j : Fin 7,
    mul (mul HB (adjugate H0)) HA i j = zero i j := by
  have h : adjugate H0 = neg (unit 5 5) := by
    funext i j
    exact adjugate_H0 i j
  rw [h]
  decide

theorem cleared_strassen_entry :
    mul (mul HA (adjugate H0)) HB 6 6 -
    mul (mul HB (adjugate H0)) HA 6 6 = -1 := by
  rw [forward_product 6 6, reverse_product 6 6]
  decide

theorem singular_strassen_violation :
    mul (mul HA (adjugate H0)) HB ≠ mul (mul HB (adjugate H0)) HA := by
  intro h
  have hz := congrFun (congrFun h (6 : Fin 7)) (6 : Fin 7)
  have hd := cleared_strassen_entry
  omega

-- Exact scalar checks for the sufficient, not minimum, precision threshold.
theorem fixed_M_envelope : 181^2 < (8^3*8^2 : Nat) ∧
    (8^3*8^2 : Nat) ≤ 182^2 := by decide
theorem coefficient_bound_check :
    2 * (8*7*6*5*4*3*2*1) * 182^8 =
      (97078179396827815280640 : Nat) := by decide
theorem dyadic_cutoff :
    2^76 ≤ (97078179396827815280640 : Nat) ∧
    (97078179396827815280640 : Nat) < 2^77 ∧
    (9^8 : Nat) < 97078179396827815280640 := by decide

-- The dimension hypotheses below are those obtained from the three rational
-- lift spaces in the written proof; these statements prove the entire remaining
-- natural-number elimination for arbitrary dimensions, not those hypotheses.

theorem four_loss (n k w1 w2 w3 u : Nat)
    (hn : n = w1+w2+w3+u)
    (h1 : k ≤ w1) (h2 : k ≤ w2) (h3 : k ≤ w3)
    (h4 : 2*k ≤ w1+u) (h5 : 2*k ≤ w2+u) (h6 : 2*k ≤ w3+u) :
    4*k ≤ n := by
  have hsum := Nat.add_le_add (Nat.add_le_add h1 h2) h3
  have hdouble := Nat.add_le_add (Nat.add_le_add h4 h5) h6
  omega

theorem strict_energy_loss (n k w1 w2 w3 u : Nat)
    (hn : n = w1+w2+w3+u)
    (h1 : k+1 ≤ w1) (h2 : k+1 ≤ w2) (h3 : k+1 ≤ w3)
    (h4 : 2*k ≤ w1+u) (h5 : 2*k ≤ w2+u) (h6 : 2*k ≤ w3+u) :
    4*k+2 ≤ n := by
  have hsum := Nat.add_le_add (Nat.add_le_add h1 h2) h3
  have hdouble := Nat.add_le_add (Nat.add_le_add h4 h5) h6
  omega

theorem equality_dimensions (n k w1 w2 w3 u : Nat)
    (hn : n = w1+w2+w3+u)
    (h1 : k ≤ w1) (h2 : k ≤ w2) (h3 : k ≤ w3)
    (h4 : 2*k ≤ w1+u) (h5 : 2*k ≤ w2+u) (h6 : 2*k ≤ w3+u)
    (he : n = 4*k) :
    w1=k ∧ w2=k ∧ w3=k ∧ u=k := by omega

/-- The residual bin widths omit the two largest components; p and q indicate
    the actual assignments of those two components to bins 0,1,2,3 (3=unused).
    The conclusion bounds the residual sum for every such assignment. -/
def assigned (a b p q i : Nat) : Nat :=
  (if p=i then a else 0)+(if q=i then b else 0)

theorem top_two_capacity (a b p q x1 x2 x3 u k : Nat)
    (hp : p ≤ 3) (hq : q ≤ 3)
    (h1 : k ≤ x1+assigned a b p q 0)
    (h2 : k ≤ x2+assigned a b p q 1)
    (h3 : k ≤ x3+assigned a b p q 2)
    (h4 : 2*k ≤ x1+assigned a b p q 0+u+assigned a b p q 3)
    (h5 : 2*k ≤ x2+assigned a b p q 1+u+assigned a b p q 3)
    (h6 : 2*k ≤ x3+assigned a b p q 2+u+assigned a b p q 3) :
    2*k ≤ x1+x2+x3+u := by
  have hp' : p=0 ∨ p=1 ∨ p=2 ∨ p=3 := by omega
  have hq' : q=0 ∨ q=1 ∨ q=2 ∨ q=3 := by omega
  rcases hp' with rfl|rfl|rfl|rfl <;>
    rcases hq' with rfl|rfl|rfl|rfl <;>
    simp [assigned] at h1 h2 h3 h4 h5 h6 <;> omega

/-- For Q8, the quaternion factor is assigned at most once; q = 0 means
    unoccupied. Every slot without that factor needs ≥2 scalar factors.
    Only four scalar factors exist. -/
theorem quaternion_support_assignment (q s1 s2 s3 : Nat)
    (hq : q ≤ 3) (hs : s1+s2+s3 ≤ 4)
    (h1 : q ≠ 1 → 2 ≤ s1)
    (h2 : q ≠ 2 → 2 ≤ s2)
    (h3 : q ≠ 3 → 2 ≤ s3) :
    (q=1 ∧ s1=0 ∧ s2=2 ∧ s3=2) ∨
    (q=2 ∧ s1=2 ∧ s2=0 ∧ s3=2) ∨
    (q=3 ∧ s1=2 ∧ s2=2 ∧ s3=0) := by
  have hor : q=0 ∨ q=1 ∨ q=2 ∨ q=3 := by omega
  rcases hor with rfl|rfl|rfl|rfl <;> simp_all <;> omega


/-- The elementary integer coefficient step used in the written modular
    transfer, with an arbitrary positive composite or prime-power modulus. -/
theorem bounded_multiple_zero (Q c : Int) (hQ : 0 < Q)
    (hlo : -Q < c) (hhi : c < Q) (hd : Q ∣ c) : c = 0 := by
  obtain ⟨a, ha⟩ := hd
  have hor : a < 0 ∨ a=0 ∨ 0 < a := by omega
  rcases hor with hn|hz|hp
  · have hh : Q*a ≤ Q*(-1) :=
      Int.mul_le_mul_of_nonneg_left (by omega) (by omega)
    rw [Int.mul_neg, Int.mul_one] at hh
    omega
  · rw [ha, hz, Int.mul_zero]
  · have hh : Q*1 ≤ Q*a :=
      Int.mul_le_mul_of_nonneg_left (by omega) (by omega)
    rw [Int.mul_one] at hh
    omega

#print axioms bounded_multiple_zero
#print axioms laplace_accumulator
#print axioms H0_det_zero
#print axioms H0_nonzero_six_minor
#print axioms adjugate_H0
#print axioms forward_product
#print axioms reverse_product
#print axioms cleared_strassen_entry
#print axioms singular_strassen_violation
#print axioms fixed_M_envelope
#print axioms coefficient_bound_check
#print axioms dyadic_cutoff
#print axioms four_loss
#print axioms strict_energy_loss
#print axioms equality_dimensions
#print axioms top_two_capacity
#print axioms quaternion_support_assignment

end GroupLiftCertificates

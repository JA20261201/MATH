import Std

/- Integer bounds for reciprocal batches. U is any integral error scale.
   A ceiling and the two batch bounds are given without division.
   The input batch sizes and costs are hypotheses, not constructed here. -/
namespace DenseGreedy

variable {r U x y l m a n : Nat}

theorem reciprocal (hl : 0 < l) (hceil : r ≤ l*x) (hround : l*x < r+x)
    (hlo : r ≤ l*(m+8*U)) (hhi : l*m ≤ r) :
    m ≤ x ∧ r*(x-m) ≤ x*x + r*(8*U) := by
  have hm := Nat.le_of_mul_le_mul_left (Nat.le_trans hhi hceil) hl
  refine ⟨hm, ?_⟩
  have ht : l*(x-m-8*U) ≤ x := by
    rw [Nat.mul_sub, Nat.mul_sub]
    rw [Nat.mul_add] at hlo
    omega
  have hz : r*(x-m-8*U) ≤ x*x := by
    calc
      _ ≤ l*x*(x-m-8*U) := Nat.mul_le_mul_right _ hceil
      _ = x*(l*(x-m-8*U)) := by ac_rfl
      _ ≤ _ := Nat.mul_le_mul_left _ ht
  rw [Nat.mul_sub] at hz
  omega

theorem large (hb : r*y ≤ x*x + r*(8*U)) (ht : r*(8*U) ≤ x*x) :
    r*y ≤ 2*x*x := by
  rw [Nat.mul_assoc]
  omega

theorem small (hr : 0 < r) (hb : r*y ≤ x*x + r*(8*U)) (ht : x*x ≤ r*(8*U)) :
    y ≤ 16*U := by
  apply Nat.le_of_mul_le_mul_left _ hr
  rw [← Nat.mul_assoc, Nat.mul_comm r 16, Nat.mul_assoc]
  rw [← Nat.mul_assoc r 8, Nat.mul_comm r 8, Nat.mul_assoc] at hb ht
  omega

def scale (k : Nat) := 2^(2^k)

theorem scale_next (k : Nat) : scale (k+1) = scale k * scale k := by
  unfold scale
  rw [Nat.pow_succ 2 k, Nat.mul_two, Nat.pow_add]

theorem contraction (hr : 0 < r) (ha : a*(2*x) ≤ r) (hy : r*y ≤ 2*x*x) :
    a*a*(2*y) ≤ r := by
  apply Nat.le_of_mul_le_mul_left _ hr
  calc
    r*(a*a*(2*y)) = a*a*2*(r*y) := by ac_rfl
    _ ≤ a*a*2*(2*x*x) := Nat.mul_le_mul_left _ hy
    _ = a*(2*x)*(a*(2*x)) := by ac_rfl
    _ ≤ r*r := Nat.mul_le_mul ha ha

variable {xs cost : Nat → Nat}

theorem descent (hr : 0 < r) (h0 : 4*xs 0 ≤ r)
    (hs : ∀ i, i < n → r*xs (i+1) ≤ xs i*xs i + r*(8*U))
    (ht : ∀ i, i < n → r*(8*U) ≤ xs i*xs i) :
    scale n * (2*xs n) ≤ r := by
  induction n with
  | zero =>
    change 2*(2*xs 0) ≤ r
    omega
  | succ k ih =>
    rw [scale_next]
    exact contraction hr (ih (fun i hi => hs i (by omega)) (fun i hi => ht i (by omega)))
      (large (hs k (by omega)) (ht k (by omega)))

theorem length_bound (hr : 0 < r) (h0 : 4*xs 0 ≤ r)
    (hs : ∀ i, i < n → r*xs (i+1) ≤ xs i*xs i + r*(8*U))
    (ht : ∀ i, i < n → r*(8*U) ≤ xs i*xs i) (hx : 0 < xs n) :
    2^(2^n) ≤ r := by
  have h := descent hr h0 hs ht
  exact Nat.le_trans (Nat.le_mul_of_pos_right _ (by omega : 0 < 2*xs n)) h

def total (f : Nat → Nat) : Nat → Nat
  | 0 => 0
  | k+1 => total f k + f k

theorem overhead (hc : ∀ i, i < n → cost i + xs (i+1) ≤ xs i + 8*U) :
    total cost n + xs n ≤ xs 0 + n*(8*U) := by
  induction n with
  | zero => simp [total]
  | succ k ih =>
    have h := ih (fun i hi => hc i (by omega))
    have hk := hc k (by omega)
    rw [total, Nat.succ_mul]
    omega

end DenseGreedy

#print axioms DenseGreedy.reciprocal
#print axioms DenseGreedy.large
#print axioms DenseGreedy.small
#print axioms DenseGreedy.scale
#print axioms DenseGreedy.scale_next
#print axioms DenseGreedy.contraction
#print axioms DenseGreedy.descent
#print axioms DenseGreedy.length_bound
#print axioms DenseGreedy.total
#print axioms DenseGreedy.overhead

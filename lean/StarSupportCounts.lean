import Std

/-!
Counting part of the bipartite support estimate. The graph inequality,
threshold trace count, exceptional-star classification and eigenspace
bound are *inputs*. No Perron or matrix theorem is being formalized here.
All comparisons are written additively so natural subtraction never truncates.
-/
namespace StarSupportCounts

/-- In one connected bipartite component, `k + 1` is the spectral threshold. -/
theorem component (v e s k : Nat) (edge : 1 ≤ e) (connected : v ≤ e + 1)
    (traceBound : (k + 1) * s ≤ e) : v + k * s ≤ 2 * e := by
  rw [Nat.add_mul, Nat.one_mul] at traceBound
  by_cases hs : s = 0
  · subst s; simp; omega
  · omega

/-- Away from the exact star case, either the edge or trace inequality is strict. -/
theorem badComponent (v e s k : Nat) (connected : v ≤ e + 1)
    (traceBound : (k + 1) * s ≤ e)
    (notExtremal : v ≤ e ∨ (k + 1) * s < e) :
    v + k * s + s ≤ 2 * e := by
  rw [Nat.add_mul, Nat.one_mul] at traceBound notExtremal
  omega

structure Piece where
  vertices : Nat
  energy : Nat
  good : Nat
  bad : Nat

def Piece.high (a : Piece) := a.good + a.bad

/-- These assumptions are supplied by support and spectral arguments. -/
structure Valid (k : Nat) (a : Piece) : Prop where
  nonempty : 1 ≤ a.energy
  connected : a.vertices ≤ a.energy + 1
  traceBound : (k+1) * a.high ≤ a.energy
  classify : a.bad = 0 ∨
    (a.good = 0 ∧ (a.vertices ≤ a.energy ∨ (k+1)*a.high < a.energy))

def total (f : Piece → Nat) : List Piece → Nat
  | [] => 0
  | a :: as => f a + total f as

theorem piece_bound (k : Nat) (a : Piece) (cert : Valid k a) :
    a.vertices + k * a.high + a.bad ≤ 2 * a.energy := by
  rcases cert.classify with noBad | ⟨noGood, strict⟩
  · rw [noBad, Nat.add_zero]
    exact component _ _ _ _ cert.nonempty cert.connected cert.traceBound
  · have h := badComponent _ _ _ _ cert.connected cert.traceBound strict
    have he : a.high = a.bad := by simp [Piece.high, noGood]
    omega

theorem sum_bound (k : Nat) (xs : List Piece) (cert : ∀ a ∈ xs, Valid k a) :
    total Piece.vertices xs + k * total Piece.high xs + total Piece.bad xs ≤
      2 * total Piece.energy xs := by
  induction xs with
  | nil => simp [total]
  | cons a as ih =>
    have h₁ := piece_bound k a (cert a (by simp))
    have h₂ := ih (by intro b hb; exact cert b (by simp [hb]))
    simp only [total, Nat.mul_add]
    omega

theorem total_high (xs : List Piece) : total Piece.high xs =
    total Piece.good xs + total Piece.bad xs := by
  induction xs with
  | nil => rfl
  | cons a as ih => simp only [total, Piece.high, ih]; omega

/-- If each viable coefficient component uses at least two star indices,
the geometric null dimension has the supplied half-star bound. -/
theorem square_from_half_star (k v e s b g : Nat) (threshold : 1 ≤ k)
    (sub : g ≤ s) (halfStar : 2*g ≤ s+b) (support : v+k*s+b ≤ 2*e) :
    v + (k+1)*g ≤ 2*e := by
  obtain ⟨t, ht⟩ := Nat.exists_eq_add_of_le threshold
  subst k
  have h := Nat.mul_le_mul_left t sub
  simp only [Nat.add_mul, Nat.one_mul]
  simp only [Nat.add_mul, Nat.one_mul] at support
  omega

theorem square_sum (k g : Nat) (xs : List Piece) (threshold : 1 ≤ k)
    (cert : ∀ a ∈ xs, Valid k a)
    (sub : g ≤ total Piece.high xs)
    (starConstraint : 2*g ≤ total Piece.good xs + 2*total Piece.bad xs) :
    total Piece.vertices xs + (k+1)*g ≤ 2*total Piece.energy xs := by
  apply square_from_half_star k _ _ _ _ g threshold sub _ (sum_bound k xs cert)
  have he := total_high xs
  omega

/-- Conditional aggregate inequality from the cross-multiplied trace bound. -/
theorem square_from_trace (k c t v e s b g : Nat)
    (hc : 0 < c) (sub : g ≤ s) (mult : t ≤ k*c)
    (traceBound : c*g ≤ t*(s-g)+c*b)
    (support : v+k*s+b ≤ 2*e) : v+(k+1)*g ≤ 2*e := by
  have hu := Nat.mul_le_mul_right (s-g) mult
  have h1 : c*g ≤ c*(k*(s-g)+b) := by
    calc
      c*g ≤ t*(s-g)+c*b := traceBound
      _ ≤ (k*c)*(s-g)+c*b := Nat.add_le_add_right hu _
      _ = c*(k*(s-g)+b) := by simp [Nat.mul_add, Nat.mul_left_comm, Nat.mul_assoc]
  have h2 : g ≤ k*(s-g)+b := Nat.le_of_mul_le_mul_left h1 hc
  have hx : k*(s-g)+k*g = k*s := by rw [←Nat.mul_add, Nat.sub_add_cancel sub]
  rw [Nat.add_mul, Nat.one_mul]
  omega

/-- The sharper labelled-star excess term, conditional on the same spectral input. -/
theorem square_excess (k v e s b g : Nat) (threshold : 1 ≤ k)
    (sub : g ≤ s) (halfStar : 2*g ≤ s+b) (support : v+k*s+b ≤ 2*e) :
    v+(k+1)*g+(k-1)*(s-g) ≤ 2*e := by
  obtain ⟨t, ht⟩ := Nat.exists_eq_add_of_le threshold
  subst k
  have hx : t*(s-g)+t*g = t*s := by rw [←Nat.mul_add, Nat.sub_add_cancel sub]
  simp only [Nat.add_mul, Nat.one_mul] at support ⊢
  have hs : 1+t-1=t := by omega
  rw [hs]
  omega

end StarSupportCounts

#print axioms StarSupportCounts.component
#print axioms StarSupportCounts.badComponent
#print axioms StarSupportCounts.piece_bound
#print axioms StarSupportCounts.sum_bound
#print axioms StarSupportCounts.total_high
#print axioms StarSupportCounts.square_from_half_star
#print axioms StarSupportCounts.square_sum

#print axioms StarSupportCounts.square_from_trace
#print axioms StarSupportCounts.square_excess

import Std

/- Determinant obstruction for pure pairs with zero first reduction.
   The indices enter through Data. The lattice-to-index implications
   and the realizations by actual modules are separate mathematical inputs.
   r is the first order and s = q*r. The rank is m+h.
   The valuations of det L, det P, det C are d, pval, c. -/
namespace Price

structure Data (r q m h g d pval c : Nat) : Prop where
  order : 3 ≤ r
  ratio : 2 ≤ q
  positive : 0 < g
  count : g ≤ m
  product : d = pval + c
  outer : (r - 2) * d + pval ≤ m * (q*r - r)
  inner : m * (q*r - r) + g ≤ (r - 1) * d + pval
  generators : g ≤ pval + h
  full : h = 0 → c = 0

variable {r q m h g d pval c : Nat}

theorem volume (r q m : Nat) :
    m * (q*r - r) = r * ((q-1)*m) := by
  rw [← Nat.sub_one_mul, Nat.mul_comm m, Nat.mul_comm (q - 1), Nat.mul_assoc]

theorem index_balance (r d : Nat) (hr : 3 ≤ r) :
    (r-2)*d + d = (r-1)*d ∧ (r-1)*d + d = r*d := by
  constructor
  · rw [← Nat.succ_mul, show (r-2).succ = r-1 by omega]
  · rw [← Nat.succ_mul, show (r-1).succ = r by omega]

theorem strict (a : Data r q m h g d pval c) :
    (q-1)*m < d := by
  have hi := a.inner
  rw [volume] at hi
  have H := (index_balance r d a.order).2
  have hp := a.product
  have hg := a.positive
  exact Nat.lt_of_mul_lt_mul_left (show r*((q-1)*m) < r*d by omega)

theorem shifted (a : Data r q m h g d pval c) :
    (r-2)*(d-(q-1)*m) + pval ≤ 2*((q-1)*m) := by
  have lo := a.outer
  rw [volume] at lo
  obtain ⟨h₁,h₂⟩ := index_balance r ((q-1)*m) a.order
  have hk := Nat.mul_le_mul_left (r-2) (Nat.le_of_lt (strict a))
  rw [Nat.mul_sub]
  omega

theorem rank_bound (a : Data r q m h g d pval c) :
    r-2 + pval ≤ 2*((q-1)*m) := by
  have hl := strict a
  have h0 := Nat.le_mul_of_pos_right (r-2) (show 0 < d-(q-1)*m by omega)
  have hb := shifted a
  omega

theorem refined (a : Data r q m h g d pval c) :
    (r-2)*(d-(q-1)*m) + g ≤ 2*((q-1)*m) + h := by
  have hg := a.generators
  have hb := shifted a
  omega

theorem full_bound (a : Data r q m h g d pval c) (hz : h=0) :
    r-1 ≤ (q-1)*m := by
  have hb := rank_bound a
  have hd := a.product
  have he := strict a
  have hc := a.full hz
  have hr := a.order
  omega

theorem dichotomy (a : Data r q m h g d pval c) :
    (h=0 ∧ r-1 ≤ (q-1)*m) ∨ (0<h ∧ r-2 + g ≤ 2*((q-1)*m) + h) := by
  by_cases hz : h=0
  · exact Or.inl ⟨hz, full_bound a hz⟩
  · have hb := rank_bound a
    have hg := a.generators
    exact Or.inr ⟨by omega, by omega⟩

/-- Multiplicity bound, including h = 0. -/
theorem multiplicity (a : Data r q m h g d pval c) (hs : q<r) :
    r-2 + g + (2*(q-1)-1) ≤ 2*((q-1)*(m+h)) := by
  have hq := a.ratio
  rcases dichotomy a with ⟨hz,hb⟩ | ⟨hp,hb⟩
  · rw [hz, Nat.add_zero]
    have hm : 2 ≤ m := by
      by_cases hlt : m ≤ 1
      case neg => omega
      have hsmall := Nat.mul_le_mul_left (q-1) (show m ≤ 1 by omega)
      rw [Nat.mul_one] at hsmall
      omega
    have ge := Nat.mul_le_mul_left ((q-1)-1) hm
    rw [Nat.sub_mul (q-1) 1 m, Nat.one_mul] at ge
    have base := Nat.le_mul_of_pos_left m (show 0 < q-1 by omega)
    have hg := a.count
    rw [Nat.mul_two] at ge
    omega
  · have hh := Nat.le_mul_of_pos_right (2*(q-1)-1) hp
    rw [Nat.sub_mul, Nat.one_mul, Nat.mul_assoc] at hh
    have base := Nat.le_mul_of_pos_left h (show 0 < q-1 by omega)
    rw [Nat.mul_add (q-1)]
    omega

theorem binary (a : Data r 2 m h g d pval c) :
    r-1 + g ≤ 2*(m+h) := by
  have hr := a.order
  have hmul := multiplicity a (by omega)
  simp only [show 2-1=1 by decide, Nat.one_mul, Nat.mul_one] at hmul
  omega

/-- Integer ceiling formula for the lower bound. -/
def priceBound (r q : Nat) : Nat := (r-3)/(2*(q-1)) + 2

theorem lower_price (a : Data r q m h g d pval c) (hs : q<r) :
    priceBound r q ≤ m+h := by
  have hb := multiplicity a hs
  have hg := a.positive
  have hr := a.order
  have hq := a.ratio
  have hl : 0 < m+h := by have hc := a.count; omega
  have lt : (r-3)/(2*(q-1)) < m+h-1 := by
    rw [Nat.div_lt_iff_lt_mul (by omega), Nat.mul_comm, Nat.mul_sub, Nat.mul_one,
        Nat.mul_assoc 2]
    omega
  unfold priceBound
  omega

/-- At the minimal core rank the outer lattice inclusion is equality.
    In particular no generator loss can be absorbed by P. -/
theorem rigidity (a : Data r q m h g d pval c) (he : 2*((q-1)*m)=r-2) :
    pval = 0 ∧ d = (q-1)*m+1 ∧ g ≤ h ∧
    (r-2)*d = m*(q*r-r) ∧ (r-1)*d = m*(q*r-r) + d := by
  have hp := rank_bound a
  have hg := a.generators
  have hd := strict a
  have hr := a.order
  have hu := shifted a
  have heq : d = (q-1)*m+1 := by
    have hl : 0 < r-2 := by omega
    have hle : (r-2)*(d-(q-1)*m) ≤ (r-2)*1 := by rw [Nat.mul_one]; omega
    have hd' := Nat.le_of_mul_le_mul_left hle hl
    omega
  have ident := (index_balance r d hr).1
  have h1 : (r-2)*d = m*(q*r-r) := by
    rw [volume, heq, Nat.mul_add, Nat.mul_one]
    obtain ⟨i,j⟩ := index_balance r ((q-1)*m) hr
    omega
  exact ⟨by omega, heq, by omega, h1, by omega⟩

theorem critical_price {u : Nat} (a : Data r q m h g d pval c)
    (hu : 2*((q-1)*u)=r-2) :
    u+1 ≤ m+h ∧ (m+h = u+1 → g=1 ∧ m=u ∧ h=1 ∧ pval=0) := by
  have hr := a.order
  have hq := a.ratio
  have hb := rank_bound a
  have qpos : 0 < q-1 := by omega
  have hm : u ≤ m := Nat.le_of_mul_le_mul_left (show (q-1)*u ≤ (q-1)*m by omega) qpos
  have hg := a.positive
  by_cases he : m=u
  · subst m
    obtain ⟨hp,_,hgh,_,_⟩ := rigidity a hu
    omega
  · have nonzero : m+h ≠ u+1 := by
      intro eq
      have hf := full_bound a (by omega)
      rw [show m=u+1 by omega, Nat.mul_add, Nat.mul_one] at hf
      have up : 0 < u := by
        cases u with
        | zero => simp at hu; omega
        | succ => omega
      have hle := Nat.le_mul_of_pos_right (q-1) up
      omega
    omega

/-- Numerical data behind the cyclic realization at every critical multiplicity
    1 ≤ g ≤ m. The existence of the module is not inferred from Data. -/
theorem critical_data (hr : 3 ≤ r) (hq : 2 ≤ q)
    (hg : 0 < g) (hm : g ≤ m) (he : 2*((q-1)*m) = r-2) :
    Data r q m g g ((q-1)*m+1) 0 ((q-1)*m+1) := by
  have hl := Nat.le_mul_of_pos_left m (show 0 < q-1 by omega)
  obtain ⟨i,j⟩ := index_balance r ((q-1)*m) hr
  refine ⟨hr, hq, hg, hm, by omega, ?_, ?_, by omega, by omega⟩
  · rw [volume, Nat.mul_add, Nat.mul_one]
    omega
  · rw [volume, Nat.mul_add, Nat.mul_one]
    omega

/-- Numerical optimum of the relaxation, for a single pair at a critical order. -/
theorem optimal_data {u : Nat} (hr : 3 ≤ r) (hq : 2 ≤ q)
    (hu : 2*((q-1)*u) = r-2) (f : Nat) :
    (∃ m h d pval c : Nat, m+h = f ∧ Data r q m h 1 d pval c) ↔ u+1 ≤ f := by
  constructor
  · rintro ⟨_,_,_,_,_,rfl,hh⟩
    exact (critical_price hh hu).1
  · intro hf
    have up : 1 ≤ u := by
      cases u with
      | zero => simp at hu; omega
      | succ => omega
    have x := critical_data hr hq (by decide : 0 < 1) up hu
    refine ⟨u,f-u,(q-1)*u+1,0,(q-1)*u+1,by omega, ?_⟩
    exact {x with generators := by omega, full := by omega}

theorem saturation_threshold {u : Nat} (hr : 3 ≤ r) (hq : 2 ≤ q)
    (hu : 2*((q-1)*u) = r-2) (z : Nat) :
    r-1 ≤ (q-1)*z ↔ 2*u+1 ≤ z := by
  have hp : 0 < q-1 := by omega
  have h : (q-1)*(2*u) = r-2 := by rw [Nat.mul_left_comm, hu]
  rw [Nat.succ_le_iff, ← Nat.mul_lt_mul_left hp, h]
  omega

/-- Compare a joint realization at the first saturation size 2u+1 with
    separate realizations of any given single-pair price m+h. -/
theorem savings {u : Nat} (a : Data r q m h 1 d pval c)
    (hu : 2*((q-1)*u) = r-2) :
    (2*u+1) + (2*u+1)*u ≤ (2*u+1)*(m+h) := by
  have b := Nat.mul_le_mul_left (2*u+1) (critical_price a hu).1
  rw [Nat.mul_add, Nat.mul_one] at b
  omega

end Price

#print axioms Price.volume
#print axioms Price.index_balance
#print axioms Price.strict
#print axioms Price.shifted
#print axioms Price.rank_bound
#print axioms Price.refined
#print axioms Price.full_bound
#print axioms Price.dichotomy
#print axioms Price.multiplicity
#print axioms Price.binary
#print axioms Price.priceBound
#print axioms Price.lower_price
#print axioms Price.rigidity
#print axioms Price.critical_price
#print axioms Price.critical_data
#print axioms Price.optimal_data
#print axioms Price.saturation_threshold
#print axioms Price.savings

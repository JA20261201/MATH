import Std

/-!
A filtered Cayley-Hamilton estimate. In the application S is the
coefficient ring and M a matrix module. Membership at level e means
entrywise divisibility by t^e, so zero belongs at every level.
The polynomial identity, scaling law and nilpotence input on the
auxiliary lattice are supplied, not a formal construction of that lattice.
-/
namespace Growth

def total {M : Type} [Zero M] [Add M] (a : Nat → M) : Nat → M
  | 0 => 0
  | n+1 => total a n + a (n+1)

structure Filter (S M : Type) [Zero M] [Add M] where
  scalar : Nat → S → Prop
  level : Nat → M → Prop
  scale : Nat → S → S
  act : S → M → M
  scaled : ∀ j e c, scalar e c → scalar (j+e) (scale j c)
  product : ∀ i j c x, scalar i c → level j x → level (i+j) (act c x)
  add : ∀ e x y, level e x → level e y → level e (x+y)
  zero : ∀ e, level e 0
  integral : ∀ x, level 0 x
  weaken : ∀ i j x, i ≤ j → level j x → level i x

variable {S M : Type} [Zero M] [Add M] (F : Filter S M)

theorem sum_level {e : Nat} (a : Nat → M) (n : Nat)
    (h : ∀ i, 0 < i → i ≤ n → F.level e (a i)) :
    F.level e (total a n) := by
  induction n with
  | zero => exact F.zero e
  | succ n ih =>
    exact F.add e _ _ (ih (fun i hi le => h i hi (by omega))) (h _ (by omega) (by omega))

/-- Signed recurrence coefficients indexed by the drop in power.
    base i corresponds to the degree f-i coefficient after rescaling,
    with the sign chosen so all terms are on the right. -/
structure Recurrence (f q : Nat) (powers : Nat → M) where
  base : Nat → S
  coeff : Nat → S
  reduced : ∀ i, 0 < i → i ≤ f → F.scalar 1 (base i)
  scaling : ∀ i, 0 < i → i ≤ f → coeff i = F.scale (q*i) (base i)
  relation : ∀ j, f ≤ j →
    powers j = total (fun i => F.act (coeff i) (powers (j-i))) f

def bound (q f j : Nat) : Nat := q*(j+1-f) + j/f

variable {q f j r : Nat}

theorem initial (hj : j < f) : bound q f j = 0 := by
  rw [bound, Nat.div_eq_of_lt hj, show j+1-f = 0 by omega, Nat.mul_zero]

theorem step (hf : 0 < f) {i : Nat} (hi : i ≤ f) :
    bound q f j ≤ (q*i+1) + bound q f (j-i) := by
  have div : j/f ≤ (j-i)/f+1 := by
    rw [← Nat.add_div_right _ hf]
    exact Nat.div_le_div_right (by omega)
  have mul := Nat.mul_le_mul_left q
    (show j+1-f ≤ i + (j-i+1-f) by omega)
  rw [Nat.mul_add] at mul
  unfold bound
  omega

variable {F} {powers : Nat → M}

theorem coefficient (R : Recurrence F f q powers) {i : Nat} (hi : 0 < i) (le : i ≤ f) :
    F.scalar (q*i+1) (R.coeff i) := by
  rw [R.scaling i hi le]
  exact F.scaled _ _ _ (R.reduced i hi le)

theorem growth (R : Recurrence F f q powers) (hf : 0 < f) (j : Nat) :
    F.level (bound q f j) (powers j) := by
  induction j using Nat.strongRecOn with
  | ind j ih =>
    by_cases hj : j < f
    · rw [initial hj]
      exact F.integral _
    · rw [R.relation j (by omega)]
      apply sum_level
      intro i hi le
      exact F.weaken _ _ _ (step hf le)
        (F.product _ _ _ _ (coefficient R hi le) (ih (j-i) (by omega)))

theorem threshold (hf : 0 < f) (hr : 0 < r) (h : q*f*f < r) :
    q*r ≤ bound q f (r-1) := by
  have div : q*f ≤ (r-1)/f := (Nat.le_div_iff_mul_le hf).mpr (by omega)
  unfold bound
  rw [Nat.sub_add_cancel hr, Nat.mul_sub]
  omega

theorem vanish (R : Recurrence F f q powers) (hf : 0 < f) (hr : 0 < r)
    (h : q*f*f < r) : F.level (q*r) (powers (r-1)) :=
  F.weaken _ _ _ (threshold hf hr h) (growth R hf _)

theorem barrier (R : Recurrence F f q powers) (hf : 0 < f) (hr : 0 < r)
    (hne : ¬ F.level (q*r) (powers (r-1))) : r ≤ q*f*f :=
  Nat.le_of_not_lt (fun h => hne (vanish R hf hr h))

theorem ambient (R : Recurrence F f q powers) (hf : 0 < f) (hr : 0 < r)
    (hne : ¬ F.level (q*r) (powers (r-1))) {a : Nat} (ha : f ≤ a) :
    r ≤ q*a*a :=
  Nat.le_trans (barrier R hf hr hne) (Nat.mul_le_mul (Nat.mul_le_mul_left q ha) ha)

end Growth

#print axioms Growth.total
#print axioms Growth.sum_level
#print axioms Growth.bound
#print axioms Growth.initial
#print axioms Growth.step
#print axioms Growth.coefficient
#print axioms Growth.growth
#print axioms Growth.threshold
#print axioms Growth.vanish
#print axioms Growth.barrier
#print axioms Growth.ambient

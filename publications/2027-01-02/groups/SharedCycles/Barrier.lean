import Std

/- Zero-based Smith weights. An edge i -> j records a nonzero entry
   of the reduced operator in column i, row j. Generation is stated
   only for coordinate subspaces; the lattice interpretation and
   the row valuation estimate are inputs, not formalized here. -/
namespace Barrier

variable {l q r f g : Nat} {a : Nat → Nat} {edge : Nat → Nat → Prop}

def Generated (l : Nat) (a : Nat → Nat) (edge : Nat → Nat → Prop) : Prop :=
  ∀ P : Nat → Prop, (∀ i, i < l → a i = 0 → P i) →
    (∀ i j, i < l → j < l → P i → edge i j → P j) →
    ∀ i, i < l → P i

def Sorted (l : Nat) (a : Nat → Nat) : Prop :=
  ∀ i j, i ≤ j → j < l → a i ≤ a j

def Step (l q : Nat) (a : Nat → Nat) (edge : Nat → Nat → Prop) : Prop :=
  ∀ i j, i < l → j < l → edge i j → a j ≤ a i + q

theorem first (gen : Generated l a edge) (ord : Sorted l a) (hl : 0 < l) :
    a 0 = 0 := by
  apply gen (fun _ => a 0 = 0) _ _ 0 hl
  · intro i hi hz
    have := ord 0 i (Nat.zero_le i) hi
    omega
  · intro _ _ _ _ h _
    exact h

theorem gap (gen : Generated l a edge) (ord : Sorted l a) (step : Step l q a edge)
    {k : Nat} (hk : k+1 < l) : a (k+1) ≤ a k + q := by
  apply Classical.byContradiction
  intro h
  have low : k+1 ≤ k := by
    apply gen (fun i => i ≤ k) _ _ (k+1) hk
    · intro i hi hz
      by_cases e : i ≤ k
      · exact e
      have := ord (k+1) i (by omega) hi
      omega
    · intro i j hi hj e hij
      by_cases t : j ≤ k
      · exact t
      have := step i j hi hj hij
      have := ord i k e (by omega)
      have := ord (k+1) j (by omega) hj
      omega
  omega

theorem weight (gen : Generated l a edge) (ord : Sorted l a) (step : Step l q a edge)
    {i : Nat} (hi : i < l) : a i ≤ q*i := by
  induction i with
  | zero => rw [first gen ord hi, Nat.mul_zero]; exact Nat.le_refl _
  | succ i ih =>
    rw [Nat.mul_succ]
    exact Nat.le_trans (gap gen ord step hi) (Nat.add_le_add_right (ih (by omega)) q)

def count (live : Nat → Bool) : Nat → Nat
  | 0 => 0
  | n+1 => count live n + if live n then 1 else 0

theorem prefix_bound {live : Nat → Bool} {k n : Nat}
    (h : ∀ i, i < k → live i = false) : count live n ≤ n-k := by
  induction n with
  | zero => simp [count]
  | succ n ih =>
    rw [count]
    by_cases e : n < k
    · rw [h n e]; simp; omega
    split <;> omega

theorem lower (gen : Generated l a edge) (ord : Sorted l a) (step : Step l q a edge)
    (hlf : l ≤ f) (hg : 0 < g) (live : Nat → Bool) (v : Nat → Nat)
    (dim : g ≤ count live l)
    (rows : ∀ i, i < l → live i = true →
      q*(r-1) + (r-1)/l ≤ v i + a i ∧ v i < q*r) :
    r ≤ q*f*(f-g+1) := by
  by_cases hr : r = 0
  · omega
  have hgl : g ≤ l := by
    have := prefix_bound (live := live) (k := 0) (n := l) (by intros; omega)
    omega
  have hl : 0 < l := by omega
  have hb : (r-1)/l < q*(l-g+1) := by
    apply Classical.byContradiction
    intro bad
    have h : ∀ i, i < l-g+1 → live i = false := by
      intro i hi
      cases he : live i with
      | false => rfl
      | true =>
        obtain ⟨h1,h2⟩ := rows i (by omega) he
        have h3 := weight gen ord step (i := i) (by omega)
        have h4 := Nat.mul_le_mul_left q (show i+1 ≤ l-g+1 by omega)
        rw [Nat.mul_succ] at h4
        have h5 : q*r = q*(r-1)+q := by
          rw [← Nat.mul_succ, show (r-1).succ = r by omega]
        omega
    have := prefix_bound (n := l) h
    omega
  have h := (Nat.div_lt_iff_lt_mul hl).mp hb
  rw [Nat.mul_assoc, Nat.mul_comm (l-g+1), ← Nat.mul_assoc] at h
  exact Nat.le_trans (by omega : r ≤ q*l*(l-g+1))
    (Nat.mul_le_mul (Nat.mul_le_mul_left q hlf) (by omega))

end Barrier

#print axioms Barrier.Generated
#print axioms Barrier.Sorted
#print axioms Barrier.Step
#print axioms Barrier.first
#print axioms Barrier.gap
#print axioms Barrier.weight
#print axioms Barrier.count
#print axioms Barrier.prefix_bound
#print axioms Barrier.lower

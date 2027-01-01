import Std

/-!
# Periodic common columns fill a consecutive coordinate gap

Given a d-dimensional target, suppose the first and second column
blocks span all vectors supported on the first a and last b coordinates,
respectively. When c ≥ d-a-b (truncated natural subtraction), c common
columns suffice: row i has a single 1 in the column of color i mod c.

This proves the actual spanning assertion over abstract scalar
operations (in particular any field). The common columns are constant
0/1 columns. The assertions about the first/second blocks spanning
their specified coordinate subspaces are inputs, not their construction
from geometric rank profiles.
-/
namespace GapFill

structure ScalarData (K : Type) where
  zero : K
  one : K
  add : K → K → K
  neg : K → K
  mul : K → K → K
  add_assoc : ∀ a b c, add (add a b) c = add a (add b c)
  add_comm : ∀ a b, add a b = add b a
  zero_add : ∀ a, add zero a = a
  add_zero : ∀ a, add a zero = a
  add_neg : ∀ a, add a (neg a) = zero
  mul_zero : ∀ a, mul a zero = zero
  mul_one : ∀ a, mul a one = a

def sumOver {K I : Type} (A : ScalarData K) : List I → (I → K) → K
  | [], _ => A.zero
  | i :: xs, f => A.add (f i) (sumOver A xs f)

theorem sumOver_zero {K I : Type} (A : ScalarData K)
    (xs : List I) (f : I → K) (hz : ∀ i, i ∈ xs → f i = A.zero) :
    sumOver A xs f = A.zero := by
  induction xs with
  | nil => rfl
  | cons i xs ih =>
    have hi : f i = A.zero := hz i (by simp)
    have ht : ∀ j, j ∈ xs → f j = A.zero := by
      intro j hj
      exact hz j (List.mem_cons_of_mem i hj)
    change A.add (f i) (sumOver A xs f) = A.zero
    rw [hi, ih ht, A.zero_add]

theorem sumOver_single {K I : Type} (A : ScalarData K)
    (xs : List I) (f : I → K) (j : I)
    (hm : j ∈ xs) (hn : xs.Nodup)
    (hz : ∀ i, i ≠ j → f i = A.zero) :
    sumOver A xs f = f j := by
  induction xs with
  | nil => simp at hm
  | cons i xs ih =>
    have hn' := List.nodup_cons.mp hn
    by_cases hij : i = j
    · subst i
      have htail : sumOver A xs f = A.zero := by
        apply sumOver_zero
        intro k hk
        apply hz
        intro he
        subst k
        exact hn'.1 hk
      change A.add (f j) (sumOver A xs f) = f j
      rw [htail, A.add_zero]
    · have hm' : j ∈ xs := by
        rcases List.mem_cons.mp hm with he | he
        · exact False.elim (hij he.symm)
        · exact he
      change A.add (f i) (sumOver A xs f) = f j
      rw [hz i hij, ih hm' hn'.2, A.zero_add]

abbrev Matrix (K : Type) (d c : Nat) := Fin c → Fin d → K

def coloringMatrix {K : Type} (A : ScalarData K) (d c : Nat) : Matrix K d c :=
  fun j i => if i.val % c = j.val then A.one else A.zero

/-- Ordinary finite sum of scalar multiples of the matrix columns. -/
def linearCombo {K : Type} (A : ScalarData K) {d c : Nat}
    (M : Matrix K d c) (coeff : Fin c → K) : Fin d → K :=
  fun i => sumOver A (List.finRange c) (fun j => A.mul (coeff j) (M j i))

theorem empty_combo {K : Type} (A : ScalarData K) {d : Nat}
    (M : Matrix K d 0) (coeff : Fin 0 → K) (i : Fin d) :
    linearCombo A M coeff i = A.zero := rfl

/-- If distinct natural numbers have the same remainder, their distance
is at least the modulus. Derive this from quotient/remainder identities. -/
theorem same_remainder_distance (c x y : Nat) (hxy : x < y)
    (hm : x % c = y % c) : x + c ≤ y := by
  have hx := Nat.mod_add_div x c
  have hy := Nat.mod_add_div y c
  have hdiv : x / c ≤ y / c := Nat.div_le_div_right (Nat.le_of_lt hxy)
  have hneq : x / c ≠ y / c := by
    intro he
    rw [hm, he] at hx
    omega
  have hstep : x / c + 1 ≤ y / c := by omega
  have hmul := Nat.mul_le_mul_left c hstep
  rw [Nat.mul_add, Nat.mul_one] at hmul
  omega

def InGap {d : Nat} (a b : Nat) (i : Fin d) : Prop :=
  a ≤ i.val ∧ i.val < d - b

/-- Distinct rows in a consecutive gap of length at most c have
different colors, including the vacuous zero-length case. -/
theorem gap_color_injective {d a b c : Nat} (hc : d - a - b ≤ c)
    {i j : Fin d} (hi : InGap a b i) (hj : InGap a b j)
    (hm : i.val % c = j.val % c) : i = j := by
  apply Fin.ext
  unfold InGap at hi hj
  by_cases hlt : i.val < j.val
  · have hdist := same_remainder_distance c i.val j.val hlt hm
    omega
  · by_cases hgt : j.val < i.val
    · have hdist := same_remainder_distance c j.val i.val hgt hm.symm
      omega
    · omega

/-- At each row a linear combination of the coloring columns evaluates
to exactly the coefficient of its color (when c > 0). -/
theorem coloring_combo_at {K : Type} (A : ScalarData K)
    {d c : Nat} (hc : 0 < c) (coeff : Fin c → K) (i : Fin d) :
    linearCombo A (coloringMatrix A d c) coeff i =
      coeff ⟨i.val % c, Nat.mod_lt _ hc⟩ := by
  let j : Fin c := ⟨i.val % c, Nat.mod_lt _ hc⟩
  unfold linearCombo
  rw [sumOver_single A (List.finRange c) _ j (List.mem_finRange j)
    (List.nodup_finRange c)]
  · have he : i.val % c = j.val := rfl
    change A.mul (coeff j)
      (if i.val % c = j.val then A.one else A.zero) = coeff j
    rw [ite_eq_left he, A.mul_one]
  · intro k hk
    have he : i.val % c ≠ k.val := by
      intro h
      apply hk
      apply Fin.ext
      exact h.symm
    change A.mul (coeff k)
      (if i.val % c = k.val then A.one else A.zero) = A.zero
    rw [ite_eq_right he, A.mul_zero]

/-- Assign a value to a color using any gap row of that color; choose zero
if the color is unused. Injectivity on the gap makes the choice correct. -/
noncomputable def gapCoefficients {K : Type} (A : ScalarData K)
    {d c : Nat} (a b : Nat) (v : Fin d → K) : Fin c → K := by
  classical
  exact fun j =>
    if h : ∃ i : Fin d, InGap a b i ∧ i.val % c = j.val
    then v (Classical.choose h) else A.zero

theorem gap_coefficient_correct {K : Type} (A : ScalarData K)
    {d a b c : Nat} (hc : d - a - b ≤ c) (hcpos : 0 < c)
    (v : Fin d → K) (i : Fin d) (hi : InGap a b i) :
    gapCoefficients A (c := c) a b v ⟨i.val % c, Nat.mod_lt _ hcpos⟩ = v i := by
  classical
  let j : Fin c := ⟨i.val % c, Nat.mod_lt _ hcpos⟩
  have hex : ∃ k : Fin d, InGap a b k ∧ k.val % c = j.val :=
    ⟨i, hi, rfl⟩
  have hchosen := Classical.choose_spec hex
  have heq : Classical.choose hex = i :=
    gap_color_injective hc hchosen.1 hi hchosen.2
  unfold gapCoefficients
  change (if h : ∃ k : Fin d, InGap a b k ∧ k.val % c = j.val
    then v (Classical.choose h) else A.zero) = v i
  rw [dite_eq_left hex, heq]

/-- The common-column combination agrees with the requested vector on
every gap row. When c=0, the capacity assumption implies no gap rows. -/
theorem coloring_fills_gap {K : Type} (A : ScalarData K)
    {d a b c : Nat} (hc : d - a - b ≤ c)
    (v : Fin d → K) (i : Fin d) (hi : InGap a b i) :
    linearCombo A (coloringMatrix A d c) (gapCoefficients A a b v) i = v i := by
  have hcpos : 0 < c := by
    unfold InGap at hi
    omega
  rw [coloring_combo_at A hcpos]
  exact gap_coefficient_correct A hc hcpos v i hi

def Front {K : Type} (A : ScalarData K) {d : Nat} (a : Nat) (v : Fin d → K) : Prop :=
  ∀ i, a ≤ i.val → v i = A.zero

def Back {K : Type} (A : ScalarData K) {d : Nat} (b : Nat) (v : Fin d → K) : Prop :=
  ∀ i, i.val < d - b → v i = A.zero

theorem residual_add {K : Type} (A : ScalarData K) (a w : K) :
    A.add (A.add a (A.neg w)) w = a := by
  rw [A.add_assoc, A.add_comm (A.neg w) w, A.add_neg, A.add_zero]

/-- The colored columns complement the front and back coordinate
subspaces. This is an explicit linear-combination construction, not
just a row-rank necessary condition. -/
theorem gap_fill {K : Type} (A : ScalarData K)
    (d a b c : Nat) (hc : d - a - b ≤ c) (v : Fin d → K) :
    ∃ (coeff : Fin c → K) (front back : Fin d → K),
      Front A a front ∧ Back A b back ∧
      ∀ i, A.add (A.add (front i) (back i))
        (linearCombo A (coloringMatrix A d c) coeff i) = v i := by
  let coeff := gapCoefficients A (c := c) a b v
  let w := linearCombo A (coloringMatrix A d c) coeff
  let r : Fin d → K := fun i => A.add (v i) (A.neg (w i))
  let front : Fin d → K := fun i => if i.val < a then r i else A.zero
  let back : Fin d → K := fun i =>
    if i.val < a then A.zero else if d - b ≤ i.val then r i else A.zero
  refine ⟨coeff, front, back, ?_, ?_, ?_⟩
  · intro i hi
    simp [front, Nat.not_lt.mpr hi]
  · intro i hi
    by_cases hf : i.val < a
    · simp only [back, ite_eq_left hf]
    · simp only [back, ite_eq_right hf, ite_eq_right (Nat.not_le.mpr hi)]
  · intro i
    change A.add (A.add (front i) (back i)) (w i) = v i
    by_cases hf : i.val < a
    · simp only [front, back, ite_eq_left hf, A.add_zero]
      exact residual_add A (v i) (w i)
    · by_cases hb : d - b ≤ i.val
      · simp only [front, back, ite_eq_right hf, ite_eq_left hb, A.zero_add]
        exact residual_add A (v i) (w i)
      · have hgap : InGap a b i := ⟨Nat.le_of_not_gt hf, Nat.lt_of_not_ge hb⟩
        have hw : w i = v i := coloring_fills_gap A hc v i hgap
        simp only [front, back, ite_eq_right hf, ite_eq_right hb, A.zero_add]
        exact hw

/-- Use the actual spanning witnesses of the first and second blocks.
The three column blocks together span every target vector. -/
theorem blocks_span_with_coloring {K : Type} (A : ScalarData K)
    {d a b c hx hy : Nat} (hc : d - a - b ≤ c)
    (X : Matrix K d hx) (Y : Matrix K d hy)
    (spanX : ∀ w : Fin d → K, Front A a w → ∃ alpha, linearCombo A X alpha = w)
    (spanY : ∀ w : Fin d → K, Back A b w → ∃ beta, linearCombo A Y beta = w)
    (v : Fin d → K) :
    ∃ (alpha : Fin hx → K) (beta : Fin hy → K) (gamma : Fin c → K),
      ∀ i, A.add (A.add (linearCombo A X alpha i) (linearCombo A Y beta i))
        (linearCombo A (coloringMatrix A d c) gamma i) = v i := by
  obtain ⟨gamma, front, back, hf, hb, hfill⟩ := gap_fill A d a b c hc v
  obtain ⟨alpha, ha⟩ := spanX front hf
  obtain ⟨beta, hbeta⟩ := spanY back hb
  refine ⟨alpha, beta, gamma, ?_⟩
  intro i
  rw [ha, hbeta]
  exact hfill i

/-- In particular, when there is no gap, zero common columns suffice. -/
theorem no_gap_no_common {K : Type} (A : ScalarData K)
    {d a b hx hy : Nat} (hcover : d ≤ a + b)
    (X : Matrix K d hx) (Y : Matrix K d hy)
    (spanX : ∀ w : Fin d → K, Front A a w → ∃ alpha, linearCombo A X alpha = w)
    (spanY : ∀ w : Fin d → K, Back A b w → ∃ beta, linearCombo A Y beta = w)
    (v : Fin d → K) :
    ∃ (alpha : Fin hx → K) (beta : Fin hy → K),
      ∀ i, A.add (linearCombo A X alpha i) (linearCombo A Y beta i) = v i := by
  have hc : d - a - b ≤ 0 := by omega
  obtain ⟨alpha, beta, gamma, hfill⟩ :=
    blocks_span_with_coloring A hc X Y spanX spanY v
  refine ⟨alpha, beta, ?_⟩
  intro i
  have h := hfill i
  rw [empty_combo, A.add_zero] at h
  exact h

#print axioms sumOver_single
#print axioms empty_combo
#print axioms same_remainder_distance
#print axioms gap_color_injective
#print axioms coloring_combo_at
#print axioms gap_coefficient_correct
#print axioms coloring_fills_gap
#print axioms gap_fill
#print axioms blocks_span_with_coloring
#print axioms no_gap_no_common

end GapFill

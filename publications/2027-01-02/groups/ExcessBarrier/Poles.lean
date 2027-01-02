import Std

/- A filtration proof over a coefficient type F. For a Laurent field,
   V.ge x n means valuation at least n (true for zero at every n).
   Inputs include the Smith expansions of adjugate coefficients, the
   resolvent recurrence, generators in Smith coordinates, and the
   scalar change-of-lattice identity for a minor. -/
namespace Poles

structure Filtration (F : Type) [Zero F] [Add F] [Mul F] where
  ge : F → Int → Prop
  zero : ∀ n, ge 0 n
  weak : ∀ {x i j}, ge x i → j ≤ i → ge x j
  add : ∀ {x y i}, ge x i → ge y i → ge (x + y) i
  mul : ∀ {x y i j}, ge x i → ge y j → ge (x * y) (i + j)

variable {F : Type} [Zero F] [Add F] [Mul F] (V : Filtration F)

theorem sum_ge {A : Type} (xs : List A) (f : A → F) (n : Int)
    (h : ∀ a ∈ xs, V.ge (f a) n) : V.ge (xs.map f).sum n := by
  induction xs with
  | nil => exact V.zero n
  | cons x xs ih =>
    simp only [List.map_cons, List.sum_cons]
    exact V.add (h x (by simp)) (ih fun a ha => h a (by simp [ha]))

/- The spectrum lists the finite Smith exponents, with repetitions.
   Each nonvanishing term selects positions without replacement. -/
def mass : List Int → Int
  | [] => 0
  | x :: xs => max 0 (-x) + mass xs

theorem mass_ge (xs : List Int) : 0 ≤ mass xs := by
  induction xs with
  | nil => exact Int.le_refl _
  | cons x xs ih => rw [mass]; omega

theorem selection {xs ys : List Int} (h : ys.Sublist xs) :
    -(mass xs) ≤ ys.sum := by
  induction h with
  | slnil => simp [mass]
  | cons x _ ih => rw [mass]; omega
  | cons_cons x _ ih => rw [mass, List.sum_cons]; omega

def term (c : F) (xs : List (F × Int)) : F :=
  xs.foldr (fun u y => u.1 * y) c

theorem term_ge {c : F} (hc : V.ge c 0) (xs : List (F × Int))
    (h : ∀ u ∈ xs, V.ge u.1 u.2) :
    V.ge (term c xs) (xs.map Prod.snd).sum := by
  induction xs with
  | nil => exact hc
  | cons u xs ih =>
    simp only [List.map_cons, List.sum_cons]
    exact V.mul (h u (by simp)) (ih fun a ha => h a (by simp [ha]))

/- A term consists of an integral coefficient (including signs)
   times Smith factors taken from increasing index positions. -/
def Expansion (deg : Nat → Prop) (s : List Int) (x : F) : Prop :=
  ∃ terms : List (F × List (F × Int)),
    x = (terms.map fun a => term a.1 a.2).sum ∧
    ∀ a ∈ terms, deg a.2.length ∧ V.ge a.1 0 ∧ (a.2.map Prod.snd).Sublist s ∧
      ∀ u ∈ a.2, V.ge u.1 u.2

theorem adj_bound {s : List Int} {x : F}
    (h : Expansion V (fun _ => True) s x) : V.ge x (-(mass s)) := by
  obtain ⟨terms, rfl, he⟩ := h
  apply sum_ge
  intro a ha
  obtain ⟨_, hc, hs, hu⟩ := he a ha
  exact V.weak (term_ge V hc a.2 hu) (selection hs)

/- For a determinant denominator with constant term one, d i is
   the negative of its coefficient at i+1. The same statement
   applies entrywise to each matrix power sequence p. -/
def Resolvent (s : List Int) (p : Nat → F) : Prop :=
  ∃ a d : Nat → F, (∀ n, Expansion V (fun _ => True) s (a n)) ∧ (∀ i, V.ge (d i) 0) ∧
    ∀ n, p n = a n + ((List.range n).map fun i => d i * p (n-1-i)).sum

theorem all_powers {s : List Int} {p : Nat → F}
    (h : Resolvent V s p) (n : Nat) : V.ge (p n) (-(mass s)) := by
  obtain ⟨a, d, ha, hd, recn⟩ := h
  induction n using Nat.strongRecOn with
  | ind n ih =>
    rw [recn n]
    apply V.add (adj_bound V (ha n))
    apply sum_ge
    intro i hi
    have := List.mem_range.mp hi
    exact V.weak (V.mul (hd i) (ih (n-1-i) (by omega))) (by omega)

/- In a Smith basis, a coordinate with weight w has an element
   of valuation exactly -w in the generated lattice. Only the
   strict upper bound on that valuation is needed. -/
def Generated (s : List Int) (w : Int) : Prop :=
  ∃ terms : List (F × (Nat → F) × Nat),
    (∀ a ∈ terms, V.ge a.1 0 ∧ Resolvent V s a.2.1) ∧
    ¬ V.ge (terms.map fun a => a.1 * a.2.1 a.2.2).sum (1-w)

theorem weight_le {s : List Int} {w : Int}
    (h : Generated V s w) : w ≤ mass s := by
  obtain ⟨terms, he, bad⟩ := h
  apply Classical.byContradiction
  intro hw
  apply bad
  apply sum_ge
  intro a ha
  obtain ⟨hc, hp⟩ := he a ha
  exact V.weak (V.mul hc (all_powers V hp a.2.2)) (by omega)

theorem omitted {B : Int} {ws xs : List Int}
    (h : xs.Sublist ws) (hw : ∀ w ∈ ws, 0 ≤ w ∧ w ≤ B) :
    xs.sum ≤ ws.sum ∧ ws.sum ≤ xs.sum + (↑ws.length - ↑xs.length) * B := by
  induction h with
  | slnil => simp
  | @cons ys zs w hs ih =>
    have ha := hw w (by simp)
    have hb := ih fun u hu => hw u (by simp [hu])
    simp only [List.length_cons, List.sum_cons, Int.natCast_succ]
    rw [show (↑zs.length : Int) + 1 - ↑ys.length = (↑zs.length - ↑ys.length) + 1
       by omega, Int.add_mul, Int.one_mul]
    omega
  | cons_cons w _ ih =>
    have hb := ih fun u hu => hw u (by simp [hu])
    simp only [List.length_cons, List.sum_cons, Int.natCast_succ, Int.add_sub_add_right]
    omega

theorem complement {B : Int} {ws rows cols : List Int} {h g : Nat}
    (hr : rows.Sublist ws) (hc : cols.Sublist ws)
    (hw : ∀ w ∈ ws, 0 ≤ w ∧ w ≤ B)
    (hl : ws.length = g+h) (hrg : rows.length = g) (hcg : cols.length = g) :
    -(↑h * B) ≤ cols.sum - rows.sum ∧ cols.sum - rows.sum ≤ ↑h * B := by
  have a := omitted hr hw
  have b := omitted hc hw
  rw [show (↑ws.length : Int) - ↑rows.length = ↑h by omega] at a
  rw [show (↑ws.length : Int) - ↑cols.length = ↑h by omega] at b
  omega

theorem sharp {B : Int} {ws rows cols : List Int} {h g : Nat}
    (hr : rows.Sublist ws) (hc : cols.Sublist ws)
    (hw : ∀ w ∈ ws, 0 ≤ w ∧ w ≤ B)
    (hl : ws.length = g+h) (hrg : rows.length = g) (hcg : cols.length = g) :
    -(↑(min g h) * B) ≤ cols.sum - rows.sum := by
  by_cases hgh : h ≤ g
  · rw [Nat.min_eq_right hgh]
    exact (complement hr hc hw hl hrg hcg).1
  rw [Nat.min_eq_left (by omega : g ≤ h)]
  have a := omitted (List.nil_sublist rows) (fun w hm => hw w (hr.subset hm))
  have b := omitted (List.nil_sublist cols) (fun w hm => hw w (hc.subset hm))
  simp only [List.sum_nil, List.length_nil, Int.natCast_zero, Int.sub_zero,
    Int.zero_add, hrg, hcg] at a b
  omega

/-- A minor in the original basis is the minor in the stable basis
    multiplied by a scalar with exponent column sum minus row sum. -/
theorem transfer {s ws rows cols : List Int} {h g : Nat}
    (gen : ∀ w ∈ ws, 0 ≤ w ∧ Generated V s w)
    (hr : rows.Sublist ws) (hc : cols.Sublist ws)
    (hl : ws.length = g+h) (hrg : rows.length = g) (hcg : cols.length = g)
    {c x : F} {n : Int} (scale : V.ge c (cols.sum - rows.sum)) (stable : V.ge x n) :
    V.ge (c * x) (n - ↑(min g h) * mass s) := by
  have hw : ∀ w ∈ ws, 0 ≤ w ∧ w ≤ mass s :=
    fun w hm => ⟨(gen w hm).1, weight_le V (gen w hm).2⟩
  have bound := sharp hr hc hw hl hrg hcg
  exact V.weak (V.mul scale stable) (by omega)

/- For T^m on the stable lattice let d be its finite Smith exponents.
   Each is at least b. Counting entries equal to b gives the rank
   modulo t after dividing by t^b. -/
def low (b : Int) : List Int → Nat
  | [] => 0
  | x :: xs => if x = b then low b xs + 1 else low b xs

theorem low_mono {d xs : List Int} (b : Int) (sub : xs.Sublist d) :
    low b xs ≤ low b d := by
  induction sub with
  | slnil => exact Nat.le_refl _
  | cons x _ ih => rw [low]; split <;> omega
  | cons_cons x _ ih => rw [low, low]; split <;> omega

theorem factors {b : Int} {xs : List Int} (base : ∀ u ∈ xs, b ≤ u) :
    b * ↑xs.length ≤ xs.sum ∧
    b * ↑xs.length + ↑xs.length - ↑(low b xs) ≤ xs.sum := by
  induction xs with
  | nil => simp [low]
  | cons x xs ih =>
    have hb := base x (by simp)
    have ht := ih fun u hu => base u (by simp [hu])
    rw [List.length_cons, Int.natCast_succ, Int.mul_add, Int.mul_one,
        List.sum_cons, low]
    split <;> omega

theorem stable_ge {d : List Int} {g h j : Nat} {b : Int} {x : F}
    (base : ∀ u ∈ d, b ≤ u) (rank : low b d + j ≤ g+h)
    (expan : Expansion V (fun n => n = g) d x) :
    V.ge x (b * ↑g + ↑(j-h)) := by
  obtain ⟨terms, rfl, he⟩ := expan
  apply sum_ge
  intro a ha
  obtain ⟨hg, hc, hs, hu⟩ := he a ha
  have hv := factors (xs := a.2.map Prod.snd) (fun u hm => base u (hs.subset hm))
  have hlow := low_mono b hs
  rw [List.length_map, hg] at hv
  exact V.weak (term_ge V hc a.2 hu) (by omega)

theorem minor_bound {s ws rows cols d : List Int} {h g b j : Nat}
    (gen : ∀ w ∈ ws, 0 ≤ w ∧ Generated V s w)
    (hr : rows.Sublist ws) (hc : cols.Sublist ws)
    (hl : ws.length = g+h) (hrg : rows.length = g) (hcg : cols.length = g)
    {c x : F} (scale : V.ge c (cols.sum - rows.sum))
    (base : ∀ u ∈ d, ↑b ≤ u) (rank : low ↑b d + j ≤ g+h)
    (expan : Expansion V (fun n => n = g) d x) :
    V.ge (c * x) (↑b * ↑g + ↑(j-h) - ↑(min g h) * mass s) ∧
    V.ge (c * x) (↑(b * (g+h) + j) - (↑b + 1 + mass s) * ↑h) := by
  have first := transfer V gen hr hc hl hrg hcg scale (stable_ge V base rank expan)
  refine ⟨first, V.weak first ?_⟩
  have loss := Int.mul_le_mul_of_nonneg_right
    (show (↑(min g h) : Int) ≤ ↑h by omega) (mass_ge s)
  simp only [Int.natCast_add, Int.natCast_mul, Int.mul_add, Int.add_mul,
    Int.one_mul, Int.mul_comm (mass s) (↑h)]
  omega

end Poles

#print axioms Poles.sum_ge
#print axioms Poles.mass
#print axioms Poles.mass_ge
#print axioms Poles.selection
#print axioms Poles.term
#print axioms Poles.term_ge
#print axioms Poles.Expansion
#print axioms Poles.adj_bound
#print axioms Poles.Resolvent
#print axioms Poles.all_powers
#print axioms Poles.Generated
#print axioms Poles.weight_le
#print axioms Poles.omitted
#print axioms Poles.complement
#print axioms Poles.sharp
#print axioms Poles.transfer
#print axioms Poles.low
#print axioms Poles.low_mono
#print axioms Poles.factors
#print axioms Poles.stable_ge
#print axioms Poles.minor_bound

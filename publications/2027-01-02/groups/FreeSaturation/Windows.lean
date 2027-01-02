import Std

/-!
Positive periodic words with two simultaneous window constraints.
The argument treats arbitrary positive periods and lengths, without
any divisibility or coprimality assumptions. Windows may wrap many times.
-/

namespace CyclicWindows

def window (w : Nat → Nat) (i : Nat) : Nat → Nat
  | 0 => 0
  | j + 1 => window w i j + w (i + j)

theorem join (w : Nat → Nat) (i m n : Nat) :
    window w i (m + n) = window w i m + window w (i + m) n := by
  induction n with
  | zero => simp [window]
  | succ n ih =>
    change window w i (m+n) + w (i+(m+n)) =
      window w i m + (window w (i+m) n + w (i+m+n))
    rw [ih, Nat.add_assoc, Nat.add_assoc i]

theorem full (w : Nat → Nat) {f d : Nat}
    (period : ∀ i, w (i + f) = w i) (total : window w 0 f = d) :
    ∀ i, window w i f = d := by
  intro i
  induction i with
  | zero => exact total
  | succ i ih =>
    have h := join w i 1 f
    rw [Nat.add_comm 1 f] at h
    simp only [window, ih, period, Nat.add_zero, Nat.zero_add] at h
    omega

theorem tileLower (w : Nat → Nat) {n m : Nat} (h : ∀ i, m ≤ window w i n) (j : Nat) :
    j * m ≤ window w 0 (j * n) := by
  induction j with
  | zero => simp [window]
  | succ j ih =>
    rw [Nat.succ_mul, Nat.succ_mul, join]
    exact Nat.add_le_add ih (h _)

theorem tileUpper (w : Nat → Nat) {n m : Nat} (h : ∀ i, window w i n ≤ m) (j : Nat) :
    window w 0 (j * n) ≤ j * m := by
  induction j with
  | zero => simp [window]
  | succ j ih =>
    rw [Nat.succ_mul, Nat.succ_mul, join]
    exact Nat.add_le_add ih (h _)


def weight (f d i : Nat) := (i+1)*d/f - i*d/f

theorem weightPeriod {f : Nat} (hf : 0 < f) (d i : Nat) :
    weight f d (i+f) = weight f d i := by
  unfold weight
  rw [Nat.add_right_comm i f 1, Nat.add_mul (i+1), Nat.add_mul i f,
      Nat.add_mul_div_left _ _ hf, Nat.add_mul_div_left _ _ hf]
  omega

theorem telescope (f d i m : Nat) :
    i*d/f + window (weight f d) i m = (i+m)*d/f := by
  induction m with
  | zero => simp [window]
  | succ m ih =>
    rw [window, ← Nat.add_assoc, ih, weight, ← Nat.add_assoc i m 1]
    exact Nat.add_sub_of_le (Nat.div_le_div_right (Nat.mul_le_mul_right d (Nat.le_succ _)))

theorem weightTotal {f : Nat} (hf : 0 < f) (d : Nat) :
    window (weight f d) 0 f = d := by
  have e := telescope f d 0 f
  have t := Nat.add_mul_div_left 0 d hf
  simp only [Nat.zero_add, Nat.zero_mul, Nat.zero_div] at e t
  exact e.trans t

theorem lower {f d m u : Nat} (hf : 0 < f) (h : f*u ≤ m*d) (i : Nat) :
    u ≤ window (weight f d) i m := by
  have b : (i*d + f*u)/f ≤ (i*d + m*d)/f :=
    Nat.div_le_div_right (Nat.add_le_add_left h _)
  rw [Nat.add_mul_div_left _ _ hf, ← Nat.add_mul, ← telescope] at b
  exact Nat.le_of_add_le_add_left b

theorem upper {f d m u : Nat} (hf : 0 < f) (h : m*d ≤ f*u) (i : Nat) :
    window (weight f d) i m ≤ u := by
  have b : (i*d + m*d)/f ≤ (i*d + f*u)/f :=
    Nat.div_le_div_right (Nat.add_le_add_left h _)
  rw [Nat.add_mul_div_left _ _ hf, ← Nat.add_mul, ← telescope] at b
  exact Nat.le_of_add_le_add_left b


-- In fact every letter is at least two: remove the initial letter of a long window.
theorem letterBound {r s : Nat} (hr : 0 < r) (hs : 0 < s) (w : Nat → Nat)
    (lo : ∀ i, s+1 ≤ window w i r) (hi : ∀ i, window w i (r-1) ≤ s-1) (i : Nat) :
    2 ≤ w i := by
  have e := join w i 1 (r-1)
  rw [show 1 + (r-1) = r by omega] at e
  simp only [window, Nat.zero_add, Nat.add_zero] at e
  have l := lo i
  have h := hi (i+1)
  omega

def feasible (f d r s : Nat) (w : Nat → Nat) : Prop :=
  (∀ i, 0 < w i) ∧ (∀ i, w (i + f) = w i) ∧ window w 0 f = d ∧
  (∀ i, s+1 ≤ window w i r) ∧ (∀ i, window w i (r-1) ≤ s-1)

theorem necessary {f d r s : Nat} {w : Nat → Nat} (hw : feasible f d r s w) :
    f*(s+1) ≤ r*d ∧ (r-1)*d ≤ f*(s-1) := by
  obtain ⟨_, period, total, lo, hi⟩ := hw
  have eq := full w period total
  constructor
  · have bound := tileLower w lo f
    rw [Nat.mul_comm f r] at bound
    exact Nat.le_trans bound (tileUpper w (fun i => Nat.le_of_eq (eq i)) r)
  · have bound := tileUpper w hi f
    rw [Nat.mul_comm f (r-1)] at bound
    exact Nat.le_trans (tileLower w (fun i => Nat.le_of_eq (eq i).symm) (r-1)) bound

theorem sufficient {f d r s : Nat} (hf : 0 < f) (hr : 0 < r) (hs : 0 < s)
    (low : f*(s+1) ≤ r*d) (high : (r-1)*d ≤ f*(s-1)) :
    feasible f d r s (weight f d) := by
  have pos := letterBound hr hs _ (lower hf low) (upper hf high)
  exact ⟨fun i => Nat.lt_of_lt_of_le (by decide) (pos i),
         weightPeriod hf d, weightTotal hf d, lower hf low, upper hf high⟩

theorem criterion {f : Nat} (d : Nat) {r s : Nat} (hf : 0 < f) (hr : 0 < r) (hs : 0 < s) :
    (∃ w, feasible f d r s w) ↔ f*(s+1) ≤ r*d ∧ (r-1)*d ≤ f*(s-1) := by
  constructor
  · rintro ⟨w, hw⟩
    exact necessary hw
  · rintro ⟨lo, hi⟩
    exact ⟨weight f d, sufficient hf hr hs lo hi⟩

end CyclicWindows
#print axioms CyclicWindows.window
#print axioms CyclicWindows.join
#print axioms CyclicWindows.full
#print axioms CyclicWindows.tileLower
#print axioms CyclicWindows.tileUpper
#print axioms CyclicWindows.weight
#print axioms CyclicWindows.weightPeriod
#print axioms CyclicWindows.telescope
#print axioms CyclicWindows.weightTotal
#print axioms CyclicWindows.lower
#print axioms CyclicWindows.upper
#print axioms CyclicWindows.letterBound
#print axioms CyclicWindows.feasible
#print axioms CyclicWindows.necessary
#print axioms CyclicWindows.sufficient
#print axioms CyclicWindows.criterion

import Std

/- Arithmetic of saturation.  No field hypotheses are needed for this part.
   The input is the determinant interval, not its interpretation on modules. -/
namespace Gaps

def Fits (r s f : Nat) : Prop :=
  ∃ d : Nat, f * (s + 1) ≤ r * d ∧ (r - 1) * d ≤ f * (s - 1)

def Generated (n f : Nat) : Prop :=
  ∃ a b : Nat, f = n * a + (n + 1) * b

def Primitive (r s f : Nat) : Prop :=
  0 < f ∧ Fits r s f ∧ ∀ a b : Nat, 0 < a → 0 < b → Fits r s a → Fits r s b → f ≠ a + b

theorem normalize {r s f : Nat} (hs : 0 < s) :
    Fits r s f ↔ ∃ d : Nat, f * s + f ≤ r * d ∧ (r - 1) * d + f ≤ f * s := by
  have h : f ≤ f * s := Nat.le_mul_of_pos_right f hs
  unfold Fits
  simp only [Nat.mul_add, Nat.mul_one, Nat.mul_sub]
  exact exists_congr fun _ => and_congr_right fun _ => by omega

theorem closed_add {r s f g : Nat} (hf : Fits r s f) (hg : Fits r s g) :
    Fits r s (f + g) := by
  obtain ⟨d, hd, hd'⟩ := hf
  obtain ⟨e, he, he'⟩ := hg
  refine ⟨d + e, ?_, ?_⟩
  · rw [Nat.add_mul, Nat.mul_add r]
    omega
  · rw [Nat.add_mul, Nat.mul_add]
    omega

theorem zero (r s : Nat) : Fits r s 0 := by
  exact ⟨0, by simp, by simp⟩

theorem small {r s f : Nat} (hr : 2 ≤ r) (hs : 0 < s) (hle : s ≤ r)
    (hf : 0 < f) : ¬ Fits r s f := by
  intro h
  obtain ⟨d, lo, hi⟩ := (normalize hs).mp h
  rw [Nat.sub_mul, Nat.one_mul] at hi
  have hrd : d ≤ r * d := Nat.le_mul_of_pos_left d (by omega)
  have h2 : 2 * f ≤ d := by omega
  have hsr := Nat.mul_le_mul_left f hle
  have bound := Nat.mul_le_mul_left (r - 1) h2
  rw [Nat.sub_mul, Nat.one_mul, Nat.sub_mul, Nat.one_mul,
    Nat.mul_left_comm r 2] at bound
  rw [Nat.mul_comm f r] at hsr
  have lower := Nat.mul_le_mul_right f hr
  omega

theorem shift {r k f g : Nat} (hr : 0 < r) (hk : 0 < k) :
    (f * (k * r) + f ≤ r * (k * f + g) ∧
      (r - 1) * (k * f + g) + f ≤ f * (k * r)) ↔
    (f ≤ r * g ∧ (r - 1) * g ≤ (k - 1) * f) := by
  have id : f * (k * r) = r * (k * f) := by
    rw [Nat.mul_comm f, Nat.mul_comm k r, Nat.mul_assoc]
  have hrk := Nat.le_mul_of_pos_left (k * f) hr
  have hkf := Nat.le_mul_of_pos_left f hk
  rw [id, Nat.mul_add r, Nat.mul_add (r - 1),
    Nat.sub_mul r 1 (k * f), Nat.one_mul, Nat.sub_mul k 1, Nat.one_mul]
  omega

theorem windows {r k f : Nat} (hr : 0 < r) (hk : 0 < k) :
    Fits r (k * r) f ↔ ∃ g : Nat, f ≤ r * g ∧ (r - 1) * g ≤ (k - 1) * f := by
  rw [normalize (Nat.mul_pos hk hr)]
  constructor
  · rintro ⟨d, lo, hi⟩
    have id : f * (k * r) = r * (k * f) := by
      rw [Nat.mul_comm f, Nat.mul_comm k r, Nat.mul_assoc]
    have hd : k * f ≤ d := Nat.le_of_mul_le_mul_left (by omega) hr
    refine ⟨d - k * f, (shift hr hk).mp ?_⟩
    rw [Nat.add_sub_of_le hd]
    exact ⟨lo, hi⟩
  · rintro ⟨g, h⟩
    exact ⟨k * f + g, (shift hr hk).mpr h⟩

theorem threshold_necessary {r k f : Nat} (hr : 0 < r) (hk : 0 < k)
    (hf : 0 < f) (h : Fits r (k * r) f) : r - 1 ≤ (k - 1) * f := by
  obtain ⟨g, lo, hi⟩ := (windows hr hk).mp h
  have hg : g > 0 := by
    cases g with
    | zero => simp at lo; omega
    | succ => omega
  exact Nat.le_trans (Nat.le_mul_of_pos_right _ hg) hi

theorem first_window {r k f : Nat} (hr : 0 < r) (hk : 0 < k)
    (hf : f ≤ r) (h : r - 1 ≤ (k - 1) * f) : Fits r (k * r) f :=
  (windows hr hk).mpr ⟨1, by simpa using hf, by simpa using h⟩

/-- Exact threshold for k at least three. Beyond the first window,
    use one plus the quotient of f by r. -/
theorem ordinary {r k f : Nat} (hr : 0 < r) (hk : 3 ≤ k) (hf : 0 < f) :
    Fits r (k * r) f ↔ r - 1 ≤ (k - 1) * f := by
  have hp : 0 < k := by omega
  refine ⟨threshold_necessary hr hp hf, fun h => ?_⟩
  by_cases le : f ≤ r
  · exact first_window hr hp le h
  refine (windows hr hp).mpr ⟨f / r + 1, ?_, ?_⟩
  · have eq := Nat.div_add_mod f r
    have lt := Nat.mod_lt f hr
    rw [Nat.mul_add, Nat.mul_one]
    omega
  · have bound := Nat.mul_le_mul_right (f / r + 1) (Nat.sub_le r 1)
    have low := Nat.mul_le_mul_right f (show 2 ≤ k - 1 by omega)
    have q := Nat.mul_div_le f r
    rw [Nat.mul_add r, Nat.mul_one] at bound
    omega

def first (r k : Nat) : Nat := (r - 2) / (k - 1) + 1

theorem first_iff {r k f : Nat} (hr : 2 ≤ r) (hk : 2 ≤ k) :
    first r k ≤ f ↔ r - 1 ≤ (k - 1) * f := by
  unfold first
  rw [Nat.succ_le_iff, Nat.div_lt_iff_lt_mul (by omega), Nat.mul_comm f]
  omega

theorem least {r k : Nat} (hr : 2 ≤ r) (hk : 2 ≤ k) :
    0 < first r k ∧ Fits r (k * r) (first r k) ∧
      ∀ f : Nat, 0 < f → Fits r (k * r) f → first r k ≤ f := by
  have hr' : 0 < r := by omega
  have hk' : 0 < k := by omega
  have h : r - 1 ≤ (k - 1) * first r k := (first_iff hr hk).mp (Nat.le_refl _)
  have le : first r k ≤ r :=
    (first_iff hr hk).mpr (Nat.le_trans (Nat.sub_le _ _) (Nat.le_mul_of_pos_left r (by omega)))
  exact ⟨Nat.succ_pos _, first_window hr' hk' le h,
    fun _ hf H => (first_iff hr hk).mpr (threshold_necessary hr' hk' hf H)⟩

theorem primitive_ordinary {r k f : Nat} (hr : 2 ≤ r) (hk : 3 ≤ k) :
    Primitive r (k * r) f ↔ first r k ≤ f ∧ f < 2 * first r k := by
  obtain ⟨pos, yes, low⟩ := least hr (show 2 ≤ k by omega)
  have above : ∀ x, first r k ≤ x → Fits r (k * r) x := by
    intro x h
    exact (ordinary (by omega) hk (by omega)).mpr ((first_iff hr (by omega)).mp h)
  constructor
  · rintro ⟨hf, H, P⟩
    refine ⟨low _ hf H, ?_⟩
    by_cases h : f < 2 * first r k
    · exact h
    · exact False.elim (P _ (f - first r k) pos (by omega) yes (above _ (by omega)) (by omega))
  · rintro ⟨lo, hi⟩
    refine ⟨by omega, above _ lo, ?_⟩
    intro a b ha hb A B
    have na := low a ha A
    have nb := low b hb B
    omega

theorem large {r k f : Nat} (hr : 0 < r) (hk : r ≤ k) :
    Fits r (k * r) f := by
  refine (windows hr (by omega)).mpr ⟨f, Nat.le_mul_of_pos_left f hr, ?_⟩
  exact Nat.mul_le_mul_right f (by omega)

theorem combinations {n f : Nat} :
    Generated n f ↔ ∃ g : Nat, f ≤ (n + 1) * g ∧ n * g ≤ f := by
  constructor
  · rintro ⟨a, b, rfl⟩
    refine ⟨a + b, ?_, ?_⟩
    · rw [Nat.mul_add, Nat.add_mul n 1 a, Nat.one_mul]
      omega
    · rw [Nat.mul_add, Nat.add_mul n 1 b, Nat.one_mul]
      omega
  · rintro ⟨g, hi, lo⟩
    rw [Nat.add_mul, Nat.one_mul] at hi
    refine ⟨g - (f - n * g), f - n * g, ?_⟩
    rw [Nat.add_mul, Nat.one_mul, ← Nat.add_assoc, ← Nat.mul_add,
      Nat.sub_add_cancel (show f - n * g ≤ g by omega)]
    omega

theorem binary {r f : Nat} (hr : 1 ≤ r) :
    Fits r (2 * r) f ↔ Generated (r - 1) f := by
  rw [windows hr (by decide), combinations, Nat.sub_add_cancel hr]
  simp only [Nat.reduceSub, Nat.one_mul]

/-- The g-th interval starts at ng. The last possible start is at
    g = f / n; this interval contains f exactly when the remainder fits. -/
theorem residue {n f : Nat} (hn : 0 < n) :
    Generated n f ↔ f % n ≤ f / n := by
  rw [combinations]
  have sum := Nat.div_add_mod f n
  constructor
  · rintro ⟨g, lo, hi⟩
    have hq : g ≤ f / n := (Nat.le_div_iff_mul_le hn).mpr (by rw [Nat.mul_comm]; exact hi)
    have h := Nat.mul_le_mul_left (n + 1) hq
    rw [Nat.add_mul n 1 (f / n), Nat.one_mul] at h
    omega
  · intro h
    refine ⟨f / n, ?_, Nat.mul_div_le f n⟩
    rw [Nat.add_mul, Nat.one_mul]
    omega

theorem binary_gap {r f : Nat} (hr : 2 ≤ r) :
    ¬ Fits r (2 * r) f ↔ f / (r - 1) < f % (r - 1) := by
  rw [binary (by omega), residue (by omega), Nat.not_le]

theorem conductor {n f : Nat} (hn : 0 < n) (hf : n * (n - 1) ≤ f) :
    Generated n f := by
  have low : n - 1 ≤ f / n :=
    (Nat.le_div_iff_mul_le hn).mpr (by rw [Nat.mul_comm]; exact hf)
  have lt := Nat.mod_lt f hn
  exact (residue hn).mpr (by omega)

theorem last_gap {n : Nat} (hn : 2 ≤ n) :
    ¬ Generated n (n * (n - 1) - 1) := by
  let f := n * (n - 1) - 1
  have hi : 0 < n * (n - 1) := Nat.mul_pos (by omega) (by omega)
  have id : n * (n - 1) = n * (n - 2) + n := by
    have e : n - 1 = (n - 2) + 1 := by omega
    rw [e, Nat.mul_add, Nat.mul_one]
  have q : f / n = n - 2 := by
    apply Nat.div_eq_of_lt_le
    · rw [Nat.mul_comm]
      unfold f
      omega
    · rw [Nat.mul_comm, Nat.mul_add, Nat.mul_one]
      unfold f
      omega
  have sum := Nat.div_add_mod f n
  rw [q] at sum
  intro h
  have rem : f % n ≤ f / n := (residue (by omega)).mp h
  rw [q] at rem
  unfold f at *
  omega

theorem binary_conductor {r : Nat} (hr : 3 ≤ r) :
    (¬ Fits r (2 * r) ((r - 1) * (r - 2) - 1)) ∧
    (∀ f : Nat, (r - 1) * (r - 2) ≤ f → Fits r (2 * r) f) := by
  have eq : r - 2 = r - 1 - 1 := by omega
  rw [eq, binary (by omega)]
  exact ⟨last_gap (by omega),
    fun _ hf => (binary (by omega)).mpr (conductor (by omega) hf)⟩

theorem binary_primitive {r f : Nat} (hr : 3 ≤ r) :
    Primitive r (2 * r) f ↔ f = r - 1 ∨ f = r := by
  have base : 0 < r := by omega
  have low : ∀ x, 0 < x → Fits r (2 * r) x → r - 1 ≤ x := by
    intro x hx H
    have bound := threshold_necessary base (by decide) hx H
    simpa using bound
  have one : ∀ x, r - 1 ≤ x → x ≤ r → Fits r (2 * r) x := by
    intro x hx h
    exact first_window base (by decide) h (by simpa using hx)
  constructor
  · rintro ⟨hf, yes, prim⟩
    obtain ⟨g, hi, lo⟩ := (windows base (by decide)).mp yes
    have h : (r - 1) * g ≤ f := by simpa using lo
    cases g with
    | zero => simp at hi; omega
    | succ g =>
      rw [Nat.mul_succ] at hi h
      by_cases le : f ≤ r
      · have bound := low f hf yes
        omega
      have split : ∃ x, (r - 1 ≤ x ∧ x ≤ r) ∧
          (f - x ≤ r * g ∧ (r - 1) * g ≤ f - x) := by
        by_cases last : f = r * g + r
        · have sub := Nat.mul_le_mul_right g (Nat.sub_le r 1)
          exact ⟨r, by omega⟩
        · exact ⟨r - 1, by omega⟩
      obtain ⟨x, ⟨xlo, xhi⟩, left, right⟩ := split
      have rest : Fits r (2 * r) (f - x) :=
        (windows base (by decide)).mpr ⟨g, left, by simpa using right⟩
      exact False.elim (prim x (f - x) (by omega) (by omega)
        (one x xlo xhi) rest (by omega))
  · intro h
    refine ⟨by omega, one f (by omega) (by omega), ?_⟩
    intro a b ha hb A B
    have na := low a ha A
    have nb := low b hb B
    omega

end Gaps

#print axioms Gaps.Fits
#print axioms Gaps.Generated
#print axioms Gaps.Primitive
#print axioms Gaps.normalize
#print axioms Gaps.closed_add
#print axioms Gaps.zero
#print axioms Gaps.small
#print axioms Gaps.shift
#print axioms Gaps.windows
#print axioms Gaps.threshold_necessary
#print axioms Gaps.first_window
#print axioms Gaps.ordinary
#print axioms Gaps.first
#print axioms Gaps.first_iff
#print axioms Gaps.least
#print axioms Gaps.primitive_ordinary
#print axioms Gaps.large
#print axioms Gaps.combinations
#print axioms Gaps.binary
#print axioms Gaps.residue
#print axioms Gaps.binary_gap
#print axioms Gaps.conductor
#print axioms Gaps.last_gap
#print axioms Gaps.binary_conductor
#print axioms Gaps.binary_primitive

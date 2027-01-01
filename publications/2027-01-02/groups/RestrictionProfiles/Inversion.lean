import Std

/-!
Numerical inversion of the restriction profiles.
All differences are signed integers. The summand formulas are the
mathematical input; the decomposition and formulas for the individual
modules are outside this certificate.
-/

namespace Inversion

def total (f : Nat → Int) : List Nat → Int
  | [] => 0
  | l::ls => f l + total f ls

-- The inward second difference, positive on the regular summands.
def diff (f : Nat → Int) (e : Nat) : Int :=
  2*f e - f (e-1) - f (e+1)

def kink (w e t : Nat) : Int :=
  max 0 ((e : Int)*w - t)

def cap (w e l : Nat) : Int := (w : Int)*min (e : Int) (l : Int)

def rt (n l : Nat) : Nat := 2*n+1-l
def lt (n l : Nat) : Nat := 2*n+1+l

def defect (n w : Nat) (right left regular : List Nat) (e : Nat) : Int :=
  total (fun l => kink w e (rt n l)) right +
  total (fun l => kink w e (lt n l)) left +
  total (fun l => cap w e l) regular

def multiplicity (L : Nat) : List Nat → Nat
  | [] => 0
  | l::ls => (if l = L then 1 else 0) + multiplicity L ls

theorem diff_add (f g : Nat → Int) (e : Nat) :
    diff (fun i => f i + g i) e = diff f e + diff g e := by
  simp only [diff]
  omega

theorem diff_total (f : Nat → Nat → Int) (ls : List Nat) (e : Nat) :
    diff (fun i => total (f i) ls) e =
      total (fun l => diff (fun i => f i l) e) ls := by
  induction ls with
  | nil => simp [total, diff]
  | cons l ls ih =>
    show diff (fun i => f i l + total (f i) ls) e =
      diff (fun i => f i l) e + total (fun l => diff (fun i => f i l) e) ls
    rw [diff_add, ih]

theorem total_congr {f g : Nat → Int} {ls : List Nat} (h : ∀ l ∈ ls, f l = g l) :
    total f ls = total g ls := by
  induction ls with
  | nil => rfl
  | cons l ls ih =>
    simp only [total, h l (List.mem_cons_self ..), ih (fun j hj => h j (List.mem_cons_of_mem l hj))]

theorem total_zero (ls : List Nat) :
    total (fun _ => 0) ls = 0 := by
  induction ls with
  | nil => rfl
  | cons l ls ih => simp [total, ih]

theorem total_count (w : Int) (L : Nat) (ls : List Nat) :
    total (fun l => if l = L then w else 0) ls = w * multiplicity L ls := by
  induction ls with
  | nil => simp [total, multiplicity]
  | cons l ls ih =>
    simp only [total, multiplicity, Int.natCast_add, Int.mul_add, ih]
    split <;> simp

theorem cap_diff (w e l : Nat) (h : 0 < e) :
    diff (fun i => cap w i l) e = if l = e then (w:Int) else 0 := by
  have hp : ((e-1 : Nat) : Int) = (e:Int)-1 := by omega
  have hs : ((e+1 : Nat) : Int) = (e:Int)+1 := by omega
  simp only [diff, cap]
  rw [hp, hs]
  by_cases hlt : l < e
  · rw [Int.min_eq_right (by omega), Int.min_eq_right (by omega), Int.min_eq_right (by omega)]
    simp [Nat.ne_of_lt hlt]
    omega
  by_cases hgt : e < l
  · rw [Int.min_eq_left (by omega), Int.min_eq_left (by omega), Int.min_eq_left (by omega)]
    simp [Nat.ne_of_gt hgt, Int.mul_sub, Int.mul_add]
    omega
  have he : l = e := by omega
  subst l
  simp [Int.min_self, Int.min_eq_left (show (e:Int)-1 ≤ e by omega),
    Int.min_eq_right (show (e:Int) ≤ (e:Int)+1 by omega), Int.mul_sub]
  omega

theorem kink_one_diff (e t : Nat) (h : 0 < e) :
    diff (fun i => kink 1 i t) e = if t = e then -1 else 0 := by
  have hp : ((e-1 : Nat) : Int) = (e:Int)-1 := by omega
  have hs : ((e+1 : Nat) : Int) = (e:Int)+1 := by omega
  simp only [diff, kink]
  rw [hp, hs]
  simp only [Int.natCast_one, Int.mul_one]
  by_cases hlt : t < e
  · rw [Int.max_eq_right (by omega), Int.max_eq_right (by omega), Int.max_eq_right (by omega)]
    simp [Nat.ne_of_lt hlt]
    omega
  by_cases hgt : e < t
  · rw [Int.max_eq_left (by omega), Int.max_eq_left (by omega), Int.max_eq_left (by omega)]
    simp [Nat.ne_of_gt hgt]
  have he : t = e := by omega
  subst t
  rw [Int.max_eq_right (by omega), Int.max_eq_left (by omega), Int.max_eq_right (by omega)]
  simp
  omega

theorem kink_early (w e t : Nat) (h : (e+1)*w ≤ t) :
    diff (fun i => kink w i t) e = 0 := by
  have h0 := Nat.mul_le_mul_right w (show e ≤ e+1 by omega)
  have hm := Nat.mul_le_mul_right w (show e-1 ≤ e+1 by omega)
  have h1 : (e:Int)*w ≤ t := by
    exact_mod_cast Nat.le_trans h0 h
  have h2 : ((e-1:Nat):Int)*w ≤ t := by
    exact_mod_cast Nat.le_trans hm h
  have h3 : ((e+1:Nat):Int)*w ≤ t := by exact_mod_cast h
  simp only [diff, kink]
  rw [Int.max_eq_left (by omega), Int.max_eq_left (by omega), Int.max_eq_left (by omega)]
  simp

/-- Decompose the measured second difference over the individual blocks. -/
theorem defect_diff (n w : Nat) (right left regular : List Nat) (e : Nat) :
    diff (defect n w right left regular) e =
      total (fun l => diff (fun i => kink w i (rt n l)) e) right +
      total (fun l => diff (fun i => kink w i (lt n l)) e) left +
      total (fun l => diff (fun i => cap w i l) e) regular := by
  change diff (fun i => total (fun l => kink w i (rt n l)) right + total (fun l => kink w i (lt n l)) left + total (fun l => cap w i l) regular) e = _
  rw [diff_add, diff_add, diff_total, diff_total, diff_total]

/-- For a degree-w regular probe at index L with 2*w*L ≤ n, the
adjacent test orders all lie strictly before the first singular kink. -/
theorem early_bound (n w L : Nat) (hL : 0 < L) (h : 2*w*L ≤ n) :
    (L+1)*w ≤ n := by
  have h1 := Nat.mul_le_mul_right w (show 1 ≤ L by omega)
  have h2 : 2*w*L = 2*(L*w) := by
    rw [Nat.mul_assoc, Nat.mul_comm w L]
  simp only [Nat.one_mul] at h1
  rw [h2] at h
  rw [Nat.add_mul, Nat.one_mul]
  omega

theorem right_early (n w L l : Nat) (hL : 0<L) (h : 2*w*L ≤ n) (hl : 2*l+1 ≤ n) :
    diff (fun i => kink w i (rt n l)) L = 0 := by
  apply kink_early
  have he := early_bound n w L hL h
  unfold rt
  omega

theorem left_early (n w L l : Nat) (hL : 0<L) (h : 2*w*L ≤ n) :
    diff (fun i => kink w i (lt n l)) L = 0 := by
  apply kink_early
  have he := early_bound n w L hL h
  unfold lt
  omega

theorem invert_regular (n w L : Nat) (right left regular : List Nat)
    (hL : 0<L) (h : 2*w*L ≤ n) (hr : ∀ l ∈ right, 2*l+1 ≤ n) :
    diff (defect n w right left regular) L = (w:Int)*multiplicity L regular := by
  rw [defect_diff]
  have hright : total (fun l => diff (fun i => kink w i (rt n l)) L) right = 0 :=
    (total_congr (fun l hl => right_early n w L l hL h (hr l hl))).trans (total_zero _)
  have hleft : total (fun l => diff (fun i => kink w i (lt n l)) L) left = 0 :=
    (total_congr (fun l _ => left_early n w L l hL h)).trans (total_zero _)
  have hreg : total (fun l => diff (fun i => cap w i l) L) regular = (w:Int)*multiplicity L regular :=
    (total_congr (fun l _ => cap_diff w L l hL)).trans (total_count _ _ _)
  rw [hright,hleft,hreg]
  simp

/-- At rational probes the singular kink positions 2*n+1 ± l
distinguish all admissible left and right lengths, including l=0
on the right. -/
theorem right_index (n L l : Nat) (hL : 2*L+1 ≤ n) (hl : 2*l+1 ≤ n) :
    rt n l = rt n L ↔ l = L := by unfold rt; omega

theorem left_index (n L l : Nat) :
    lt n l = lt n L ↔ l = L := by unfold lt; omega

theorem left_not_right (n L l : Nat) (hl : 0<l) :
    lt n l ≠ rt n L := by unfold rt lt; omega

theorem right_not_left (n L l : Nat) (hL : 0<L) :
    rt n l ≠ lt n L := by unfold rt lt; omega

theorem invert_right (n L : Nat) (right left regular : List Nat)
    (hL : 2*L+1 ≤ n)
    (hr : ∀ l ∈ right, 2*l+1 ≤ n)
    (hl : ∀ l ∈ left, 0<l)
    (hg : ∀ l ∈ regular, 2*l ≤ n) :
    diff (defect n 1 right left regular) (rt n L) = -(multiplicity L right : Int) := by
  have he : 0 < rt n L := by unfold rt; omega
  rw [defect_diff]
  have hright : total (fun l => diff (fun i => kink 1 i (rt n l)) (rt n L)) right =
      (-1:Int)*multiplicity L right := by
    refine (total_congr (fun l hl => ?_)).trans (total_count _ _ _)
    simp only [kink_one_diff _ _ he, right_index n L l hL (hr l hl)]
  have hleft : total (fun l => diff (fun i => kink 1 i (lt n l)) (rt n L)) left = 0 := by
    refine (total_congr (fun l hmem => ?_)).trans (total_zero _)
    rw [kink_one_diff _ _ he]
    simp [left_not_right n L l (hl l hmem)]
  have hreg : total (fun l => diff (fun i => cap 1 i l) (rt n L)) regular = 0 := by
    refine (total_congr (fun l hmem => ?_)).trans (total_zero _)
    have hlt : l < rt n L := by have := hg l hmem; unfold rt; omega
    rw [cap_diff _ _ _ he]
    simp [Nat.ne_of_lt hlt]
  rw [hright, hleft, hreg]
  simp

theorem invert_left (n L : Nat) (right left regular : List Nat)
    (hL : 0<L) (hg : ∀ l ∈ regular, 2*l ≤ n) :
    diff (defect n 1 right left regular) (lt n L) = -(multiplicity L left : Int) := by
  have he : 0 < lt n L := by unfold lt; omega
  rw [defect_diff]
  have hright : total (fun l => diff (fun i => kink 1 i (rt n l)) (lt n L)) right = 0 := by
    refine (total_congr (fun l _ => ?_)).trans (total_zero _)
    rw [kink_one_diff _ _ he]
    simp [right_not_left n L l hL]
  have hleft : total (fun l => diff (fun i => kink 1 i (lt n l)) (lt n L)) left =
      (-1:Int)*multiplicity L left := by
    refine (total_congr (fun l _ => ?_)).trans (total_count _ _ _)
    simp only [kink_one_diff _ _ he, left_index]
  have hreg : total (fun l => diff (fun i => cap 1 i l) (lt n L)) regular = 0 := by
    refine (total_congr (fun l hmem => ?_)).trans (total_zero _)
    have hlt : l < lt n L := by have := hg l hmem; unfold lt; omega
    rw [cap_diff _ _ _ he]
    simp [Nat.ne_of_lt hlt]
  rw [hright, hleft, hreg]
  simp

/-- No occurrence of an index outside the support. -/
theorem count_absent (L : Nat) (ls : List Nat) (h : L ∉ ls) :
    multiplicity L ls = 0 := by
  induction ls with
  | nil => rfl
  | cons l ls ih =>
    have hs : l ≠ L := by
      intro he
      exact h (he ▸ List.mem_cons_self ..)
    have ht : L ∉ ls := fun hm => h (List.mem_cons_of_mem l hm)
    simp [multiplicity, hs, ih ht]

theorem observed_diff {f g : Nat → Int} {e B : Nat}
    (he : e+1 ≤ B) (hobs : ∀ j ≤ B, f j = g j) :
    diff f e = diff g e := by
  unfold diff
  rw [hobs e (by omega), hobs (e-1) (by omega), hobs (e+1) he]

/-- On a fixed closed point, the bounding dimension n makes the
measurement window finite; a positive weight can be cancelled. -/
theorem unique_regular (n w : Nat) (right left regular right' left' regular' : List Nat)
    (hw : 0<w)
    (hr : ∀ l ∈ right, 2*l+1 ≤ n)
    (hr' : ∀ l ∈ right', 2*l+1 ≤ n)
    (hg : ∀ l ∈ regular, 0<l ∧ 2*w*l ≤ n)
    (hg' : ∀ l ∈ regular', 0<l ∧ 2*w*l ≤ n)
    (hobs : ∀ e ≤ 3*n+3,
      defect n w right left regular e = defect n w right' left' regular' e) :
    ∀ L, multiplicity L regular = multiplicity L regular' := by
  intro L
  by_cases hL : 0<L ∧ 2*w*L ≤ n
  · have hb : (L+1)*w ≤ n := early_bound n w L hL.1 hL.2
    have hmul := Nat.mul_le_mul_left (L+1) (show 1 ≤ w by omega)
    rw [Nat.mul_one] at hmul
    have hd := observed_diff (show L+1 ≤ 3*n+3 by omega) hobs
    rw [invert_regular n w L right left regular hL.1 hL.2 hr,
        invert_regular n w L right' left' regular' hL.1 hL.2 hr'] at hd
    have hcast : (w:Int) ≠ 0 := by omega
    exact Int.ofNat_inj.mp (Int.eq_of_mul_eq_mul_left hcast hd)
  · rw [count_absent L regular (fun hm => hL (hg L hm)),
        count_absent L regular' (fun hm => hL (hg' L hm))]

theorem unique_right (n : Nat) (right left regular right' left' regular' : List Nat)
    (hr : ∀ l ∈ right, 2*l+1 ≤ n)
    (hr' : ∀ l ∈ right', 2*l+1 ≤ n)
    (hl : ∀ l ∈ left, 0<l)
    (hl' : ∀ l ∈ left', 0<l)
    (hg : ∀ l ∈ regular, 2*l ≤ n)
    (hg' : ∀ l ∈ regular', 2*l ≤ n)
    (hobs : ∀ e ≤ 3*n+3,
      defect n 1 right left regular e = defect n 1 right' left' regular' e) :
    ∀ L, multiplicity L right = multiplicity L right' := by
  intro L
  by_cases hL : 2*L+1 ≤ n
  · have hd := observed_diff (show rt n L+1 ≤ 3*n+3 by unfold rt; omega) hobs
    rw [invert_right n L right left regular hL hr hl hg,
        invert_right n L right' left' regular' hL hr' hl' hg'] at hd
    omega
  · rw [count_absent L right (fun hm => hL (hr L hm)),
        count_absent L right' (fun hm => hL (hr' L hm))]

theorem unique_left (n : Nat) (right left regular right' left' regular' : List Nat)
    (hl : ∀ l ∈ left, 0<l ∧ 2*l+1 ≤ n)
    (hl' : ∀ l ∈ left', 0<l ∧ 2*l+1 ≤ n)
    (hg : ∀ l ∈ regular, 2*l ≤ n)
    (hg' : ∀ l ∈ regular', 2*l ≤ n)
    (hobs : ∀ e ≤ 3*n+3,
      defect n 1 right left regular e = defect n 1 right' left' regular' e) :
    ∀ L, multiplicity L left = multiplicity L left' := by
  intro L
  by_cases hL : 0<L ∧ 2*L+1 ≤ n
  · have hd := observed_diff (show lt n L+1 ≤ 3*n+3 by unfold lt; omega) hobs
    rw [invert_left n L right left regular hL.1 hg,
        invert_left n L right' left' regular' hL.1 hg'] at hd
    omega
  · rw [count_absent L left (fun hm => hL (hl L hm)),
        count_absent L left' (fun hm => hL (hl' L hm))]

end Inversion
#print axioms Inversion.diff_add
#print axioms Inversion.diff_total
#print axioms Inversion.total_congr
#print axioms Inversion.total_zero
#print axioms Inversion.total_count
#print axioms Inversion.cap_diff
#print axioms Inversion.kink_one_diff
#print axioms Inversion.kink_early
#print axioms Inversion.defect_diff
#print axioms Inversion.early_bound
#print axioms Inversion.right_early
#print axioms Inversion.left_early
#print axioms Inversion.invert_regular
#print axioms Inversion.right_index
#print axioms Inversion.left_index
#print axioms Inversion.left_not_right
#print axioms Inversion.right_not_left
#print axioms Inversion.invert_right
#print axioms Inversion.invert_left
#print axioms Inversion.count_absent
#print axioms Inversion.observed_diff
#print axioms Inversion.unique_regular
#print axioms Inversion.unique_right
#print axioms Inversion.unique_left

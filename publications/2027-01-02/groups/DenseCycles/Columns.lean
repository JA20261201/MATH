import Std

/- Dense cycle in thm:dense. Edges numbered from zero; W divides i+1
   precisely at the bonus edges. D is the prefix within the dense block. -/
namespace DenseWindows

variable {m a W q l J i n L : Nat}

def weight (a W q l J i : Nat) : Nat :=
  if i < a then q + (if W ∣ i+1 then l-1 else 0) +
    (if i = 0 then 1 else 0) + (if i+1 = a then 1 else 0)
  else if i = a+W+1 then J else 0

def D (a W q l i : Nat) : Nat :=
  q*i + (l-1)*(i/W) + (if i = 0 then 0 else 1) + (if i = a then 1 else 0)

def P (a W q l J i : Nat) : Nat :=
  if i ≤ a then D a W q l i else D a W q l a + (if a+W+1 < i then J else 0)

def F (m a W q l J i : Nat) : Nat :=
  if i < m then P a W q l J i else D a W q l a + J + P a W q l J (i-m)

def window (m a W q l J i : Nat) : Nat → Nat
  | 0 => 0
  | n+1 => window m a W q l J i n + weight a W q l J ((i+n)%m)

theorem start (ha : 2*W+2 < a) : D a W q l 0 = 0 := by
  simp [D, Nat.ne_of_lt (show 0 < a by omega)]

theorem step (ha : 2*W+2 < a) :
    P a W q l J (i+1) = P a W q l J i + weight a W q l J i := by
  unfold P weight
  by_cases h : i < a
  · rw [ite_eq_left h, ite_eq_left (show i+1 ≤ a by omega), ite_eq_left (show i ≤ a by omega)]
    unfold D
    rw [Nat.mul_succ, Nat.succ_div, Nat.mul_add, ite_eq_right (show i ≠ a by omega)]
    by_cases hb : W ∣ i+1
    · rw [ite_eq_left hb, Nat.mul_one]
      repeat' first | omega | split
    · rw [ite_eq_right hb, Nat.mul_zero]
      repeat' first | omega | split
  · rw [ite_eq_right h]
    repeat' first | omega | split
    rw [show i = a by omega]

theorem first (hm : a+2*W+4 ≤ m) (ha : 2*W+2 < a) (hi : i ≤ m) :
    F m a W q l J i = P a W q l J i := by
  unfold F
  split
  · rfl
  · rw [show i-m = 0 by omega]
    unfold P
    rw [ite_eq_left (Nat.zero_le a), start ha, ite_eq_right (show ¬i ≤ a by omega),
        ite_eq_left (show a+W+1 < i by omega), Nat.add_zero]

theorem advance (hm : a+2*W+4 ≤ m) (ha : 2*W+2 < a) (hi : i < 2*m) :
    F m a W q l J (i+1) = F m a W q l J i + weight a W q l J (i%m) := by
  by_cases h : i < m
  · rw [first hm ha (by omega : i+1 ≤ m), first hm ha (Nat.le_of_lt h), Nat.mod_eq_of_lt h]
    exact step ha
  · rw [Nat.mod_eq_sub_mod (by omega : m ≤ i), Nat.mod_eq_of_lt (by omega : i-m < m)]
    unfold F
    rw [ite_eq_right (by omega : ¬ i+1 < m), ite_eq_right h, show i+1-m = i-m+1 by omega,
        step ha, ← Nat.add_assoc]

theorem count (hm : a+2*W+4 ≤ m) (ha : 2*W+2 < a) (hi : i+n ≤ 2*m) :
    F m a W q l J (i+n) = F m a W q l J i + window m a W q l J i n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Nat.add_succ, advance hm ha (by omega : i+n < 2*m), ih (by omega),
        window, Nat.add_assoc]

theorem total (hm : a+2*W+4 ≤ m) (ha : 2*W+2 < a)
    (hJ : J + (l-1)*(a/W) + 1 = q*(m-a)) :
    window m a W q l J 0 m = q*m+1 := by
  have h := count (q := q) (l := l) (J := J) hm ha (by omega : 0+m ≤ 2*m)
  rw [Nat.zero_add, first hm ha (Nat.le_refl m), first hm ha (Nat.zero_le m)] at h
  unfold P at h
  rw [ite_eq_left (Nat.zero_le a), start ha, ite_eq_right (show ¬m ≤ a by omega),
      ite_eq_left (show a+W+1 < m by omega)] at h
  have e := Nat.mul_add q (m-a) a
  rw [Nat.sub_add_cancel (by omega : a ≤ m)] at e
  unfold D at h
  repeat' first | omega | split at h

theorem growth {b : Nat} (hb : b ≤ a) (hi : i < b) :
    D a W q l i + q ≤ D a W q l b := by
  have t := Nat.mul_le_mul_left q (show i+1 ≤ b by omega)
  rw [Nat.mul_succ] at t
  have u := Nat.mul_le_mul_left (l-1) (Nat.div_le_div_right (c := W) (Nat.le_of_lt hi))
  unfold D
  repeat' first | omega | split

theorem block (ha : 2*W+2 < a) (hw : 2 ≤ W) (hl : 2 ≤ l)
    (hL : L = q*W + l) (hi : i+W ≤ a) :
    D a W q l (i+W) = D a W q l i +
      (if i = 0 ∨ i+W = a then L else L-1) := by
  unfold D
  rw [Nat.mul_add q, Nat.add_div_right i (by omega : 0 < W), Nat.mul_succ]
  repeat' first | omega | split

theorem inside (hm : a+2*W+4 ≤ m) (ha : 2*W+2 < a) (hw : 2 ≤ W)
    (hl : 2 ≤ l) (hL : L = q*W + l) (hi : i+W ≤ a) :
    window m a W q l J i W = (if i = 0 ∨ i+W = a then L else L-1) := by
  have h := count (q := q) (l := l) (J := J) hm ha (by omega : i+W ≤ 2*m)
  rw [first hm ha (by omega : i+W ≤ m), first hm ha (by omega : i ≤ m)] at h
  unfold P at h
  rw [ite_eq_left hi, ite_eq_left (by omega : i ≤ a), block ha hw hl hL hi] at h
  exact (Nat.add_left_cancel h).symm

theorem wrapped (hm : a+2*W+4 ≤ m) (ha : 2*W+2 < a) (hi : i < m)
    (hn : n ≤ W+2) (he : m < i+n) :
    window m a W q l J i n = D a W q l (i+n-m) := by
  have h := count (q := q) (l := l) (J := J) hm ha (by omega : i+n ≤ 2*m)
  rw [first hm ha (Nat.le_of_lt hi)] at h
  unfold F P at h
  rw [ite_eq_right (by omega : ¬ i+n < m), ite_eq_left (by omega : i+n-m ≤ a),
      ite_eq_right (by omega : ¬ i ≤ a), ite_eq_left (by omega : a+W+1 < i)] at h
  exact (Nat.add_left_cancel h).symm

theorem front (ha : 2*W+2 < a) (hw : 2 ≤ W) (hl : 2 ≤ l)
    (hq : 2 ≤ q) (hL : L = q*W + l) (hi : i ≤ W) :
    D a W q l i ≤ L ∧ (i < W → D a W q l i < L) := by
  have e := block ha hw hl hL (by omega : 0+W ≤ a)
  rw [start ha, Nat.zero_add, ite_eq_left (Or.inl rfl), Nat.zero_add] at e
  by_cases hh : i = W
  · subst i
    omega
  · have t := growth (W := W) (q := q) (l := l) (by omega : W ≤ a) (by omega : i < W)
    omega

theorem outside (hm : a+2*W+4 ≤ m) (ha : 2*W+2 < a) (hw : 2 ≤ W)
    (hl : 2 ≤ l) (hq : 2 ≤ q) (hL : L = q*W + l) (hj : J < L)
    (hi : i < m) (hn : n ≤ W+1) (he : a < i+n) :
    window m a W q l J i n ≤ L ∧ (n ≤ W → window m a W q l J i n < L) := by
  by_cases hh : m < i+n
  · rw [wrapped hm ha hi (by omega) hh]
    have t := front ha hw hl hq hL (by omega : i+n-m ≤ W)
    omega
  have h := count (q := q) (l := l) (J := J) hm ha (by omega : i+n ≤ 2*m)
  rw [first hm ha (by omega : i+n ≤ m), first hm ha (Nat.le_of_lt hi)] at h
  unfold P at h
  rw [ite_eq_right (by omega : ¬ i+n ≤ a)] at h
  by_cases hd : i ≤ a
  · rw [ite_eq_left hd, ite_eq_right (by omega : ¬ a+W+1 < i+n)] at h
    have e := block ha hw hl hL (by omega : a-W+W ≤ a)
    rw [Nat.sub_add_cancel (by omega : W ≤ a), ite_eq_left (Or.inr rfl)] at e
    by_cases h0 : i = a-W
    · rw [h0] at h ⊢
      omega
    · have t := growth (W := W) (q := q) (l := l) hd (by omega : a-W < i)
      omega
  · rw [ite_eq_right hd] at h
    repeat' first | omega | split at h

theorem exactW (hm : a+2*W+4 ≤ m) (ha : 2*W+2 < a) (hw : 2 ≤ W)
    (hl : 2 ≤ l) (hq : 2 ≤ q) (hL : L = q*W + l) (hj : J < L) (hi : i < m) :
    window m a W q l J i W ≤ L ∧ (window m a W q l J i W = L ↔ i = 0 ∨ i+W = a) := by
  by_cases h : i+W ≤ a
  · rw [inside hm ha hw hl hL h]
    split <;> omega
  · have t := outside hm ha hw hl hq hL hj hi (by omega : W ≤ W+1) (by omega)
    omega

theorem long (hm : a+2*W+4 ≤ m) (ha : 2*W+2 < a) (hw : 2 ≤ W)
    (hl : 2 ≤ l) (hq : 2 ≤ q) (hL : L = q*W + l) (hj : J < L) (hi : i < m) :
    L < window m a W q l J i (W+1) ↔ i+(W+1) ≤ a := by
  by_cases h : i+(W+1) ≤ a
  · have t : q ≤ weight a W q l J (i+W) := by
      unfold weight
      rw [ite_eq_left (by omega : i+W < a)]
      omega
    rw [window, inside hm ha hw hl hL (by omega : i+W ≤ a),
        Nat.mod_eq_of_lt (by omega : i+W < m)]
    split <;> omega
  · have t := outside hm ha hw hl hq hL hj hi (Nat.le_refl (W+1)) (by omega)
    omega

theorem special (hm : a+2*W+4 ≤ m) (ha : 2*W+2 < a) (hw : 2 ≤ W)
    (hl : 2 ≤ l) (hq : 2 ≤ q) (hL : L = q*W + l) (hj : J < L)
    (hs : i < W ∨ i = a+W+1) :
    window m a W q l J ((m+i+1-(W+2))%m) (W+2) ≤ L := by
  rcases hs with h | h
  · have e : m+i+1-(W+2) < m := by omega
    rw [Nat.mod_eq_of_lt e, wrapped hm ha e (Nat.le_refl (W+2)) (by omega)]
    exact (front ha hw hl hq hL (by omega)).1
  · rw [show m+i+1-(W+2) = a+m by omega, Nat.add_mod_right,
        Nat.mod_eq_of_lt (by omega : a < m)]
    have t := count (q := q) (l := l) (J := J) hm ha (by omega : a+(W+2) ≤ 2*m)
    rw [first hm ha (by omega : a+(W+2) ≤ m), first hm ha (by omega : a ≤ m)] at t
    unfold P at t
    rw [ite_eq_left (Nat.le_refl a), ite_eq_right (by omega : ¬a+(W+2) ≤ a),
        ite_eq_left (by omega : a+W+1 < a+(W+2))] at t
    omega

end DenseWindows

#print axioms DenseWindows.weight
#print axioms DenseWindows.D
#print axioms DenseWindows.P
#print axioms DenseWindows.F
#print axioms DenseWindows.window
#print axioms DenseWindows.start
#print axioms DenseWindows.step
#print axioms DenseWindows.first
#print axioms DenseWindows.advance
#print axioms DenseWindows.count
#print axioms DenseWindows.total
#print axioms DenseWindows.growth
#print axioms DenseWindows.block
#print axioms DenseWindows.inside
#print axioms DenseWindows.wrapped
#print axioms DenseWindows.front
#print axioms DenseWindows.outside
#print axioms DenseWindows.exactW
#print axioms DenseWindows.long
#print axioms DenseWindows.special


/- thm:dense. A pair (index, exponent) represents t^exponent e_index.
   Exponents are not yet truncated. The only non-cycle starts z_i have
   a unit first edge into e_(i+1). -/
namespace Columns

variable {m r s l d W L a : Nat} {w : Nat → Nat}

def cost (m : Nat) (w : Nat → Nat) (i : Nat) : Nat → Nat
  | 0 => 0
  | n+1 => cost m w i n + w ((i+n)%m)

theorem join (m : Nat) (w : Nat → Nat) (i a b : Nat) :
    cost m w i (a+b) = cost m w i a + cost m w (i+a) b := by
  induction b with
  | zero => simp [cost]
  | succ b ih =>
    rw [← Nat.add_assoc, cost, ih, cost, Nat.add_assoc i a b, Nat.add_assoc]

theorem reduce (m : Nat) (w : Nat → Nat) (i n : Nat) :
    cost m w (i%m) n = cost m w i n := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [cost, ih, Nat.mod_add_mod]

theorem oneTurn (total : cost m w 0 m = d) (i : Nat) :
    cost m w i m = d := by
  induction i with
  | zero => exact total
  | succ i ih =>
    have e := join m w i 1 m
    rw [Nat.add_comm 1 m, cost, Nat.add_mod_right, ih] at e
    simp only [cost, Nat.zero_add, Nat.add_zero] at e
    omega

theorem full (total : cost m w 0 m = d) (i l : Nat) :
    cost m w i (l*m) = l*d := by
  induction l with
  | zero => simp [cost]
  | succ l ih =>
    rw [Nat.succ_mul, join, ih, oneTurn total, Nat.succ_mul]

def step (m : Nat) (w : Nat → Nat) (p : Nat × Nat) : Nat × Nat :=
  ((p.1+1)%m, p.2 + w p.1)

def walk (m : Nat) (w : Nat → Nat) (p : Nat × Nat) : Nat → Nat × Nat
  | 0 => p
  | n+1 => step m w (walk m w p n)

theorem walk_formula (m : Nat) (w : Nat → Nat) (i h n : Nat) :
    walk m w (i%m,h) n = ((i+n)%m,h+cost m w i n) := by
  induction n with
  | zero => simp [walk, cost]
  | succ n ih =>
    rw [walk, ih]
    simp only [step, Nat.mod_add_mod, cost, Nat.add_assoc]

theorem nondecreasing (m : Nat) (w : Nat → Nat) (p : Nat × Nat) (n : Nat) :
    (walk m w p n).2 ≤ (walk m w p (n+1)).2 := by
  rw [walk]
  exact Nat.le_add_right _ _

theorem complement (total : cost m w 0 m = d) {a b : Nat}
    (len : a+b = l*m) (i : Nat) :
    cost m w i a + cost m w ((i+a)%m) b = l*d := by
  rw [reduce, ← join, len, full total]

/- Row calculations over truncated coefficient sequences.  In a
   two-source row we use the NEGATIVE of the head coefficient, so
   t^a e + t^h y = 0 becomes equality of the two shifted sequences.
   No assumptions on coefficients beyond a distinguished zero are
   needed for these equalities. -/
variable {A : Type} [Zero A]

def shift (a : Nat) (x : Nat → A) (u : Nat) : A :=
  if a ≤ u then x (u-a) else 0

theorem shift_comp (a b : Nat) (x : Nat → A) (u : Nat) :
    shift a (shift b x) u = shift (a+b) x u := by
  unfold shift
  by_cases h : a+b ≤ u
  · rw [ite_eq_left (by omega : a ≤ u), ite_eq_left (by omega : b ≤ u-a), ite_eq_left h,
      Nat.sub_sub]
  · rw [ite_eq_right h]
    split
    · rw [ite_eq_right (by omega : ¬b ≤ u-a)]
    · rfl

theorem two_sources {a h : Nat} (ha : h < a) (hs : h < s) (e y : A) :
    (∃ x z : Nat → A, x 0 = e ∧ z 0 = y ∧
      ∀ u, u < s → shift a x u = shift h z u) ↔ y = 0 := by
  constructor
  · rintro ⟨x,z,_,hz,eq⟩
    have t := eq h hs
    rw [shift, ite_eq_right (by omega : ¬a ≤ h), shift, ite_eq_left (Nat.le_refl h),
      Nat.sub_self, hz] at t
    exact t.symm
  · intro hy
    refine ⟨fun _ => e, shift (a-h) (fun _ => e), rfl, ?_, ?_⟩
    · rw [shift, ite_eq_right (by omega : ¬a-h ≤ 0), hy]
    · intro u _
      rw [shift_comp, show h+(a-h) = a by omega]

theorem single_source (a s : Nat) (e : A) :
    (∃ x : Nat → A, x 0 = e ∧ ∀ u, u < s → shift a x u = 0) ↔
      s ≤ a ∨ e = 0 := by
  constructor
  · rintro ⟨x,hx,eq⟩
    by_cases h : s ≤ a
    · exact Or.inl h
    · have t := eq a (by omega)
      rw [shift, ite_eq_left (Nat.le_refl a), Nat.sub_self, hx] at t
      exact Or.inr t
  · intro h
    refine ⟨fun _ => e,rfl,?_⟩
    intro u hu
    unfold shift
    split
    · exact h.resolve_left (by omega)
    · rfl

def head (W a i : Nat) : Prop := i < W ∨ i = a+W+1

def active (W a i : Nat) : Prop := W+1 ≤ i ∧ i ≤ a

def image (m W a : Nat) (w : Nat → Nat) (j : Nat) : Prop :=
  ∃ i, i < m ∧ (i+1)%m = j ∧ (w i = 0 ∨ head W a i)

def tgt (m n i : Nat) : Nat := (i+n)%m

theorem recover {i b n : Nat} (hi : i < m) (len : n+b = l*m) :
    (tgt m n i + b)%m = i := by
  unfold tgt
  rw [Nat.mod_add_mod, Nat.add_assoc, len, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hi]

theorem exact_tgt {i b n : Nat} (hi : i < m) (len : n+b = l*m) (hb : b ≤ i) :
    tgt m n i = i-b := by
  unfold tgt
  rw [show i+n = i-b+l*m by omega, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (by omega)]

theorem distinct {i j b n : Nat} (hi : i < m) (hj : j < m) (len : n+b = l*m)
    (hne : i ≠ j) : tgt m n i ≠ tgt m n j := by
  intro eq
  apply hne
  exact (recover hi len).symm.trans ((congrArg (fun k => (k+b)%m) eq).trans (recover hj len))

theorem pos_cost {i n : Nat} (hd : 0 < d) (ht : cost m w 0 m = d) (hn : m ≤ n) :
    0 < cost m w i n := by
  have e := join m w i m (n-m)
  rw [Nat.add_sub_of_le hn, oneTurn ht] at e
  omega

theorem edge_lt {i : Nat} (hi : i < m) (ht : cost m w 0 m = d) (hd : d < s) :
    w i < s := by
  have e := join m w i 1 (m-1)
  rw [Nat.add_sub_of_le (by omega : 1 ≤ m), oneTurn ht] at e
  simp only [cost, Nat.add_zero, Nat.zero_add, Nat.mod_eq_of_lt hi] at e
  omega

/- L is lambda. Small-window data, support and one-turn total are inputs. -/
structure Bounds (m r s l d W L a : Nat) (w : Nat → Nat) : Prop where
  gap : a+2*W+4 ≤ m
  dense : 2*W+2 < a
  width : 2 ≤ W
  turns : 2 ≤ l
  lengths : r+W = l*m
  weight : l*d = s+L
  range : 0 < d ∧ d < s
  total : cost m w 0 m = d
  support : ∀ i, i < m → (0 < w i ↔ i < a ∨ i = a+W+1)
  short : ∀ j, j < m → cost m w j W ≤ L ∧ (cost m w j W = L ↔ j = 0 ∨ j = a-W)
  long : ∀ j, j < m → (L < cost m w j (W+1) ↔ j+W+1 ≤ a)
  front : ∀ i, i < W → cost m w (m+i+1-(W+2)) (W+2) ≤ L
  remote : cost m w a (W+2) ≤ L

variable (H : Bounds m r s l d W L a w)
include H

theorem period : 0 < m := by
  have := H.gap
  omega

theorem length : m+2 ≤ r := by
  have t := Nat.mul_le_mul_right m H.turns
  have := H.lengths
  have := H.gap
  omega

theorem kcol {i : Nat} (hi : i < m) :
    s ≤ (walk m w (i%m,0) r).2 ∧
    ((walk m w (i%m,0) r).2 = s ↔ i = W ∨ i = a) ∧
    (i = W → walk m w (i%m,0) r = (0,s)) ∧
    (i = a → walk m w (i%m,0) r = (a-W,s)) := by
  have hm := H.gap
  have ha := H.dense
  have eq := complement H.total H.lengths i
  rw [H.weight] at eq
  obtain ⟨le,iff⟩ := H.short _ (Nat.mod_lt (i+r) (period H))
  have hit : tgt m r i = 0 ∨ tgt m r i = a-W ↔ i = W ∨ i = a := by
    constructor
    · have h := recover hi H.lengths
      rintro (e | e)
      · rw [e, Nat.mod_eq_of_lt (by omega)] at h
        omega
      · rw [e, Nat.mod_eq_of_lt (by omega)] at h
        omega
    · intro e
      rw [exact_tgt hi H.lengths (by omega)]
      omega
  unfold tgt at hit
  rw [walk_formula]
  simp only [Nat.zero_add]
  refine ⟨by omega, by omega, ?_, ?_⟩
  · intro h
    have t := exact_tgt hi H.lengths (by omega)
    unfold tgt at t
    exact Prod.ext (by simp only; omega) (by simp only; omega)
  · intro h
    have t := exact_tgt hi H.lengths (by omega)
    unfold tgt at t
    exact Prod.ext (by simp only; omega) (by simp only; omega)

theorem xcol {i : Nat} (hi : i < m) :
    0 < (walk m w (i%m,0) (r-1)).2 ∧
    ((walk m w (i%m,0) (r-1)).2 < s ↔ active W a i) ∧
    (active W a i → (walk m w (i%m,0) (r-1)).1 = i-(W+1)) := by
  have hm := H.gap
  have hr := length H
  have len : r-1+(W+1) = l*m := by have := H.lengths; omega
  have eq := complement H.total len i
  rw [H.weight] at eq
  have iff := H.long _ (Nat.mod_lt (i+(r-1)) (period H))
  rw [walk_formula]
  simp only [Nat.zero_add]
  refine ⟨pos_cost H.range.1 H.total (by omega), ?_, fun h => exact_tgt hi len h.1⟩
  unfold active
  constructor
  · intro e
    have h := recover hi len
    unfold tgt at h
    rw [Nat.mod_eq_of_lt (by omega)] at h
    omega
  · intro e
    have h := exact_tgt hi len e.1
    unfold tgt at h
    omega

theorem xdistinct {i j : Nat} (hi : i < m) (hj : j < m) (hne : i ≠ j) :
    (walk m w (i%m,0) (r-1)).1 ≠ (walk m w (j%m,0) (r-1)).1 := by
  rw [walk_formula, walk_formula]
  have hr := length H
  have len : r-1+(W+1) = l*m := by have := H.lengths; omega
  exact distinct hi hj len hne

theorem headcol {i : Nat} (hi : head W a i) :
    s ≤ (walk m w ((i+1)%m,0) (r-2)).2 ∧
    s ≤ (walk m w ((i+1)%m,0) (r-1)).2 ∧
    image m W a w (walk m w ((i+1)%m,0) (r-1)).1 := by
  have hm := H.gap
  have ha := H.dense
  have hw := H.width
  have hr := length H
  have len : r-2+(W+2) = l*m := by have := H.lengths; omega
  have eq := complement H.total len (i+1)
  rw [H.weight] at eq
  have bounds : cost m w ((i+1+(r-2))%m) (W+2) ≤ L ∧
      w ((i+1+(r-2))%m) = 0 := by
    have hx := H.support _ (Nat.mod_lt (i+1+(r-2)) (period H))
    rcases hi with h | h
    · have e : (i+1+(r-2))%m = m+i+1-(W+2) := by
        have t : i+1+(r-2) = m+i+1-(W+2)+(l-1)*m := by
          have et := Nat.sub_mul l 1 m
          rw [Nat.one_mul] at et
          omega
        rw [t, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (by omega)]
      rw [e] at hx ⊢
      exact ⟨H.front i h, by omega⟩
    · have e : (i+1+(r-2))%m = a := by
        rw [show i+1+(r-2) = a+l*m by omega, Nat.add_mul_mod_self_right,
            Nat.mod_eq_of_lt (by omega)]
      rw [e] at hx ⊢
      exact ⟨H.remote, by omega⟩
  rw [show r-1 = r-2+1 by omega, walk, walk_formula]
  simp only [step, Nat.zero_add]
  exact ⟨by omega, by omega, _, Nat.mod_lt _ (period H), rfl, Or.inl bounds.2⟩

theorem image_test : image m W a w 0 ∧ ¬image m W a w (a-W) := by
  have hm := H.gap
  have ha := H.dense
  have hw := H.width
  constructor
  · have hs := H.support (m-1) (by omega)
    refine ⟨m-1, by omega, ?_, Or.inl (by omega)⟩
    rw [show m-1+1 = m by omega, Nat.mod_self]
  · rintro ⟨i, hi, e, hp⟩
    have hs := H.support i hi
    unfold head at hp
    by_cases hb : i+1 < m
    · rw [Nat.mod_eq_of_lt hb] at e
      omega
    · rw [show i+1 = m by omega, Nat.mod_self] at e
      omega

theorem attached_row {i : Nat} (hi : i < m) (hh : head W a i) (e y : A) :
    (∃ x z : Nat → A, x 0 = e ∧ z 0 = y ∧
      ∀ u, u < s → shift (w i) x u = shift 0 z u) ↔ y = 0 := by
  have := H.dense
  have := H.range
  have hp := H.support i hi
  unfold head at hh
  exact two_sources (by omega) (by omega) e y

theorem cycle_row {i : Nat} (hi : i < m) (e : A) :
    (∃ x : Nat → A, x 0 = e ∧ ∀ u, u < s → shift (w i) x u = 0) ↔ e = 0 := by
  rw [single_source]
  exact or_iff_right (Nat.not_le.mpr (edge_lt hi H.total H.range.2))

theorem xrow {i : Nat} (hi : i < m) (e : A) :
    (∃ x : Nat → A, x 0 = e ∧
      ∀ u, u < s → shift (walk m w (i%m,0) (r-1)).2 x u = 0) ↔
      ¬active W a i ∨ e = 0 := by
  rw [single_source, ← (xcol H hi).2.1, Nat.not_lt]

/- Cycle basis membership tests after removing the actual-kernel
   rows. The odd and even predicates are respectively the two
   expressions on the left, with the zero exponent threshold for n,
   the exponent s for K0, and strict survival below s for X. -/
theorem paired {i : Nat} (hi : i < m) :
    ((0 < w i ∧ (walk m w (i%m,0) r).2 ≠ s ∧ ¬head W a i) ↔ W < i ∧ i < a) ∧
    (((walk m w (i%m,0) (r-1)).2 < s ∧
      ((walk m w (i%m,0) r).2 = s → image m W a w (walk m w (i%m,0) r).1)) ↔
      W < i ∧ i < a) ∧
    0 < (walk m w (i%m,0) (r-2)).2 := by
  have ha := H.dense
  have hr := length H
  obtain ⟨_,ek,_,ka⟩ := kcol H hi
  have ex := (xcol H hi).2.1
  have he := H.support i hi
  unfold active at ex
  refine ⟨?_, ?_, ?_⟩
  · unfold head
    omega
  · constructor
    · rintro ⟨hx,hy⟩
      have ni : i ≠ a := by
        intro h
        have im := hy (ek.mpr (Or.inr h))
        rw [ka h] at im
        exact (image_test H).2 im
      omega
    · intro h
      exact ⟨by omega, by intro heq; omega⟩
  · rw [walk_formula]
    simp only [Nat.zero_add]
    exact pos_cost H.range.1 H.total (by omega)

theorem index_cost :
    (∀ k, k < a-W-1 ↔ W < W+1+k ∧ W+1+k < a) ∧
    (∀ i, W < i → i < a → ∃ k, k < a-W-1 ∧ W+1+k = i) ∧
    m+W+1 = (a-W-1)+(m-a)+2*W+2 := by
  have := H.gap
  have := H.dense
  exact ⟨fun k => by omega, fun i h1 h2 => ⟨i-(W+1),by omega,by omega⟩,by omega⟩

omit H

theorem costEq (m a W q l J i n : Nat) :
    cost m (DenseWindows.weight a W q l J) i n = DenseWindows.window m a W q l J i n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [cost, DenseWindows.window, ih]

theorem bridge {q J : Nat} (hm : a+2*W+4 ≤ m) (ha : 2*W+2 < a) (hw : 2 ≤ W)
    (hl : 2 ≤ l) (hq : 2 ≤ q) (hL : L = q*W+l) (hj : J < L) (hp : 1 ≤ J)
    (hJ : J + (l-1)*(a/W) + 1 = q*(m-a)) (hr : r+W = l*m) :
    Bounds m r (q*r) l (q*m+1) W L a (DenseWindows.weight a W q l J) := by
  refine ⟨hm, ha, hw, hl, hr, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [Nat.mul_add, Nat.mul_one, Nat.mul_left_comm, ← hr, Nat.mul_add, hL]
    omega
  · have h := Nat.mul_le_mul_right m hl
    have e := Nat.mul_le_mul_left q (by omega : m+1 ≤ r)
    rw [Nat.mul_succ] at e
    omega
  · rw [costEq, DenseWindows.total hm ha hJ]
  · intro i _
    unfold DenseWindows.weight
    repeat' first | omega | split
  · intro j hjm
    rw [costEq]
    have e := DenseWindows.exactW hm ha hw hl hq hL hj hjm
    omega
  · intro j hjm
    rw [costEq, DenseWindows.long hm ha hw hl hq hL hj hjm, Nat.add_assoc]
  · intro i hi
    have e := DenseWindows.special hm ha hw hl hq hL hj (Or.inl hi)
    rw [Nat.mod_eq_of_lt (by omega : m+i+1-(W+2) < m)] at e
    rw [costEq]
    exact e
  · have e := DenseWindows.special hm ha hw hl hq hL hj (Or.inr rfl)
    rw [show m+(a+W+1)+1-(W+2) = a+m by omega, Nat.add_mod_right,
        Nat.mod_eq_of_lt (by omega : a < m)] at e
    rw [costEq]
    exact e

end Columns
#print axioms Columns.cost
#print axioms Columns.join
#print axioms Columns.reduce
#print axioms Columns.oneTurn
#print axioms Columns.full
#print axioms Columns.step
#print axioms Columns.walk
#print axioms Columns.walk_formula
#print axioms Columns.nondecreasing
#print axioms Columns.complement
#print axioms Columns.shift
#print axioms Columns.shift_comp
#print axioms Columns.two_sources
#print axioms Columns.single_source
#print axioms Columns.head
#print axioms Columns.active
#print axioms Columns.image
#print axioms Columns.tgt
#print axioms Columns.recover
#print axioms Columns.exact_tgt
#print axioms Columns.distinct
#print axioms Columns.pos_cost
#print axioms Columns.edge_lt
#print axioms Columns.period
#print axioms Columns.length
#print axioms Columns.kcol
#print axioms Columns.xcol
#print axioms Columns.xdistinct
#print axioms Columns.headcol
#print axioms Columns.image_test
#print axioms Columns.attached_row
#print axioms Columns.cycle_row
#print axioms Columns.xrow
#print axioms Columns.paired
#print axioms Columns.index_cost
#print axioms Columns.costEq
#print axioms Columns.bridge

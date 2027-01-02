import Std

/- Cyclic sparse weights for thm:window. Starts are zero-based,
   intervals half-open. P counts a prefix, F unrolls two periods. -/
namespace SparseWindows

variable {m g W L R i n : Nat}

def weight (g W L R i : Nat) : Nat :=
  if i < g then 2 else if i = g then L - 2*g else
  if W-1 ≤ i ∧ i < W+g-1 then 2 else if i = 2*W+g then R else 0

def P (g W L R i : Nat) : Nat :=
  if i ≤ g then 2*i else if i < W then L else
  if i < W+g then L+2*(i+1-W) else
  if i ≤ 2*W+g then L+2*g else L+2*g+R

def F (m g W L R i : Nat) : Nat :=
  if i < m then P g W L R i else L+2*g+R + P g W L R (i-m)

def window (m g W L R i : Nat) : Nat → Nat
  | 0 => 0
  | n+1 => window m g W L R i n + weight g W L R ((i+n)%m)

theorem step (hw : g+2 ≤ W) (hl : 2*g+2 ≤ L) :
    P g W L R (i+1) = P g W L R i + weight g W L R i := by
  unfold P weight
  repeat' first | omega | split

theorem first (hm : 4*W+2*g ≤ m) (hw : g+2 ≤ W) (hi : i ≤ m) :
    F m g W L R i = P g W L R i := by
  unfold F
  split
  · rfl
  · unfold P
    repeat' first | omega | split

theorem advance (hm : 4*W+2*g ≤ m) (hw : g+2 ≤ W) (hl : 2*g+2 ≤ L)
    (hi : i < 2*m) :
    F m g W L R (i+1) = F m g W L R i + weight g W L R (i%m) := by
  by_cases h : i < m
  · rw [first hm hw (by omega : i+1 ≤ m), first hm hw (Nat.le_of_lt h), Nat.mod_eq_of_lt h]
    exact step hw hl
  · rw [Nat.mod_eq_sub_mod (by omega : m ≤ i), Nat.mod_eq_of_lt (by omega : i-m < m)]
    unfold F
    rw [ite_eq_right (by omega : ¬ i+1 < m), ite_eq_right h, show i+1-m = i-m+1 by omega,
        step hw hl, ← Nat.add_assoc]

theorem count (hm : 4*W+2*g ≤ m) (hw : g+2 ≤ W) (hl : 2*g+2 ≤ L)
    (hi : i+n ≤ 2*m) :
    F m g W L R (i+n) = F m g W L R i + window m g W L R i n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Nat.add_succ, advance hm hw hl (by omega : i+n < 2*m), ih (by omega),
        window, Nat.add_assoc]

theorem total (hm : 4*W+2*g ≤ m) (hw : g+2 ≤ W) (hl : 2*g+2 ≤ L) :
    window m g W L R 0 m = L+2*g+R := by
  have h := count (R := R) hm hw hl (by omega : 0+m ≤ 2*m)
  rw [Nat.zero_add, first hm hw (Nat.le_refl m), first hm hw (Nat.zero_le m)] at h
  unfold P at h
  repeat' first | omega | split at h

theorem active (hm : 4*W+2*g ≤ m) (hw : g+2 ≤ W) (hl : 2*g+2 ≤ L)
    (hi : i < g) :
    window m g W L R i W = L+2 ∧ weight g W L R i = 2 ∧
    weight g W L R ((i+(W-1))%m) = 2 := by
  have h := count (R := R) hm hw hl (by omega : i+W ≤ 2*m)
  rw [first hm hw (by omega : i+W ≤ m), first hm hw (by omega : i ≤ m)] at h
  rw [Nat.mod_eq_of_lt (by omega : i+(W-1) < m)]
  refine ⟨?_,?_,?_⟩
  · unfold P at h
    repeat' first | omega | split at h
  · unfold weight
    rw [ite_eq_left hi]
  · unfold weight
    repeat' first | omega | split

theorem inactive (hm : 4*W+2*g ≤ m) (hw : g+2 ≤ W) (hl : 2*g+2 ≤ L)
    (hr : R ≤ L) (hi : i < m) (hg : g ≤ i) :
    window m g W L R i W ≤ L := by
  have h := count (R := R) hm hw hl (by omega : i+W ≤ 2*m)
  rw [first hm hw (Nat.le_of_lt hi)] at h
  unfold F P at h
  repeat' first | omega | split at h

theorem short (hm : 4*W+2*g ≤ m) (hw : g+2 ≤ W) (hl : 2*g+2 ≤ L)
    (hr : R ≤ L) (hi : i < m) :
    window m g W L R i (W-1) ≤ L := by
  have h : window m g W L R i W = window m g W L R i (W-1) +
      weight g W L R ((i+(W-1))%m) := by
    rw [← window, show (W-1).succ = W by omega]
  by_cases hg : i < g
  · obtain ⟨ha,_,hb⟩ := active (R := R) hm hw hl hg
    omega
  · have ha := inactive hm hw hl hr hi (by omega)
    omega

end SparseWindows
#print axioms SparseWindows.weight
#print axioms SparseWindows.P
#print axioms SparseWindows.F
#print axioms SparseWindows.window
#print axioms SparseWindows.step
#print axioms SparseWindows.first
#print axioms SparseWindows.advance
#print axioms SparseWindows.count
#print axioms SparseWindows.total
#print axioms SparseWindows.active
#print axioms SparseWindows.inactive
#print axioms SparseWindows.short

/- Monomial paths for the shared cycle in thm:window.
   A pair (index, exponent) encodes the column t^exponent e_index.
   The window bounds are inputs; the computations are over Nat,
   before truncation, and no scalar ring structure is assumed. -/
namespace Paths

variable {m r s l d W L : Nat} {w : Nat → Nat} {B : Nat → Prop}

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

/- B is the active set of final edges of heavy windows.
   L denotes lambda. The hypotheses only involve one turn or less. -/
structure Bounds (m r s l d W L : Nat) (w : Nat → Nat) (B : Nat → Prop) : Prop where
  period : 0 < m
  height : 2 ≤ s
  pow : 3 ≤ r
  width : 1 ≤ W
  lengths : W + r = l*m + 2
  weight : l*d = s+L
  total : cost m w 0 m = d
  short : ∀ j, j < m → cost m w j (W-1) ≤ L
  light : ∀ j, j < m → ¬B ((j+(W-1))%m) → cost m w j W ≤ L
  heavy : ∀ j, j < m → B ((j+(W-1))%m) →
    cost m w j W = L+2 ∧ w j = 2 ∧ w ((j+(W-1))%m) = 2

variable (H : Bounds m r s l d W L w B)
include H

theorem cycle (i : Nat) :
    s ≤ (walk m w (i%m,0) (r-1)).2 ∧ s ≤ (walk m w (i%m,0) r).2 := by
  have len : (r-1)+(W-1) = l*m := by
    have := H.lengths
    have := H.width
    have := H.pow
    omega
  have eq := complement H.total len i
  rw [H.weight] at eq
  have lim := H.short _ (Nat.mod_lt (i+(r-1)) H.period)
  have lo : s ≤ (walk m w (i%m,0) (r-1)).2 := by
    rw [walk_formula]
    simp only [Nat.zero_add]
    omega
  refine ⟨lo, Nat.le_trans lo ?_⟩
  have t := nondecreasing m w (i%m,0) (r-1)
  rwa [Nat.sub_add_cancel (Nat.le_trans (by decide : 1 ≤ 3) H.pow)] at t

omit H in
def target (m r i : Nat) : Nat := (i+1+(r-2))%m

theorem recover {i : Nat} (hi : i < m) : (target m r i + (W-1))%m = i := by
  have len : i+1+(r-2)+(W-1) = i+l*m := by
    have := H.lengths
    have := H.width
    have := H.pow
    omega
  unfold target
  rw [Nat.mod_add_mod, len, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hi]

theorem distinct {i j : Nat} (hi : i < m) (hj : j < m) (hne : i ≠ j) :
    target m r i ≠ target m r j := by
  intro eq
  apply hne
  exact (recover H hi).symm.trans ((congrArg (fun a => (a+(W-1))%m) eq).trans (recover H hj))

theorem head_cost (i : Nat) :
    cost m w (i+1) (r-2) + cost m w (target m r i) W = s+L := by
  have len : (r-2)+W = l*m := by
    have := H.lengths
    have := H.pow
    omega
  exact (complement H.total len (i+1)).trans H.weight

theorem inactive {i : Nat} (hi : i < m) (hb : ¬B i) :
    s ≤ (walk m w ((i+1)%m,0) (r-2)).2 ∧
    s ≤ (walk m w ((i+1)%m,0) (r-1)).2 := by
  have lt : target m r i < m := Nat.mod_lt _ H.period
  have lim := H.light _ lt (by rwa [recover H hi])
  have eq := head_cost H i
  have lo : s ≤ (walk m w ((i+1)%m,0) (r-2)).2 := by
    rw [walk_formula]
    simp only [Nat.zero_add]
    omega
  refine ⟨lo, Nat.le_trans lo ?_⟩
  have t := nondecreasing m w ((i+1)%m,0) (r-2)
  have hr := H.pow
  rwa [show r-2+1 = r-1 by omega] at t

theorem active {i : Nat} (hi : i < m) (hb : B i) :
    w i = 2 ∧
    walk m w ((i+1)%m,1) (r-2) = (target m r i,s-1) ∧
    walk m w ((i+1)%m,1) (r-1) = ((target m r i+1)%m,s+1) := by
  have lt : target m r i < m := Nat.mod_lt _ H.period
  obtain ⟨hw,hj,hiw⟩ := H.heavy _ lt (by rwa [recover H hi])
  rw [recover H hi] at hiw
  have eq := head_cost H i
  have hs := H.height
  have hr := H.pow
  have col : walk m w ((i+1)%m,1) (r-2) = (target m r i,s-1) := by
    rw [walk_formula, show 1+cost m w (i+1) (r-2) = s-1 by omega]
    rfl
  refine ⟨hiw,col,?_⟩
  rw [show r-1 = r-2+1 by omega, walk, col]
  simp only [step, hj, show s-1+2 = s+1 by omega]

omit H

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

include H in
theorem active_rows {i : Nat} (hi : i < m) (hb : B i) (e y : A) :
    ((∃ x z : Nat → A, x 0 = e ∧ z 0 = y ∧
      ∀ u, u < s → shift (w i) x u = shift 1 z u) ↔ y = 0) ∧
    ((∃ z : Nat → A, z 0 = y ∧
      ∀ u, u < s → shift (walk m w ((i+1)%m,1) (r-2)).2 z u = 0) ↔ y = 0) ∧
    (shift (w i) (fun _ => e) 0 = shift 1 (fun _ => y) 0) := by
  obtain ⟨hw,hx,_⟩ := active H hi hb
  have hs := H.height
  rw [hw,hx]
  refine ⟨two_sources (by decide) (by omega) e y, ?_, rfl⟩
  rw [single_source]
  exact or_iff_right (by simp only; omega)

end Paths
#print axioms Paths.cost
#print axioms Paths.join
#print axioms Paths.reduce
#print axioms Paths.oneTurn
#print axioms Paths.full
#print axioms Paths.step
#print axioms Paths.walk
#print axioms Paths.walk_formula
#print axioms Paths.nondecreasing
#print axioms Paths.complement
#print axioms Paths.cycle
#print axioms Paths.target
#print axioms Paths.recover
#print axioms Paths.distinct
#print axioms Paths.head_cost
#print axioms Paths.inactive
#print axioms Paths.active
#print axioms Paths.shift
#print axioms Paths.shift_comp
#print axioms Paths.two_sources
#print axioms Paths.single_source
#print axioms Paths.active_rows

namespace SharedCycle

variable {m g W L R d r s l i : Nat}

def activeEdge (g W i : Nat) : Prop := W-1 ≤ i ∧ i < W+g-1

theorem activeIff (hm : 4*W+2*g ≤ m) (hw : g+2 ≤ W) (hi : i < m) :
    activeEdge g W ((i+(W-1))%m) ↔ i < g := by
  unfold activeEdge
  by_cases h : i+W-1 < m
  · rw [Nat.mod_eq_of_lt (show i+(W-1) < m by omega)]
    omega
  · have eq : (i+(W-1))%m = i+(W-1)-m := by
      have e : i+(W-1) = (i+(W-1)-m)+m := by omega
      conv => lhs; rw [e]
      rw [Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
    rw [eq]
    omega

theorem costEq (m g W L R i n : Nat) :
    Paths.cost m (SparseWindows.weight g W L R) i n =
       SparseWindows.window m g W L R i n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [Paths.cost, SparseWindows.window, ih]

theorem bridge (hm : 4*W+2*g ≤ m) (hw : g+2 ≤ W) (hl : 2*g+2 ≤ L)
    (hR : R ≤ L) (hd : d = L+2*g+R) (hr : 3 ≤ r) (hs : 2 ≤ s)
    (hlen : W+r=l*m+2) (hwt : l*d=s+L) :
    Paths.Bounds m r s l d W L (SparseWindows.weight g W L R) (activeEdge g W) := by
  refine ⟨by omega,hs,hr,by omega,hlen,hwt,?_,?_,?_,?_⟩
  · rw [costEq, SparseWindows.total hm hw hl, hd]
  · intro j hj
    rw [costEq]
    exact SparseWindows.short hm hw hl hR hj
  · intro j hj hjb
    rw [costEq]
    exact SparseWindows.inactive hm hw hl hR hj (by rw [activeIff hm hw hj] at hjb; omega)
  · intro j hj hjb
    rw [costEq]
    exact SparseWindows.active hm hw hl ((activeIff hm hw hj).mp hjb)

theorem concrete (hm : 4*W+2*g ≤ m) (hw : g+2 ≤ W) (hl : 2*g+2 ≤ L)
    (hR : R ≤ L) (hd : d = L+2*g+R) (hr : 3 ≤ r) (hs : 2 ≤ s)
    (hlen : W+r=l*m+2) (hwt : l*d=s+L) :
    let w := SparseWindows.weight g W L R
    (∀ i, s ≤ (Paths.walk m w (i%m,0) (r-1)).2 ∧
      s ≤ (Paths.walk m w (i%m,0) r).2) ∧
    (∀ i, i < m → ¬activeEdge g W i →
      s ≤ (Paths.walk m w ((i+1)%m,0) (r-2)).2 ∧
      s ≤ (Paths.walk m w ((i+1)%m,0) (r-1)).2) ∧
    (∀ i, i < m → activeEdge g W i →
      w i = 2 ∧
      Paths.walk m w ((i+1)%m,1) (r-2) = (Paths.target m r i,s-1) ∧
      Paths.walk m w ((i+1)%m,1) (r-1) = ((Paths.target m r i+1)%m,s+1)) ∧
    (∀ i j, i < m → j < m → i ≠ j → Paths.target m r i ≠ Paths.target m r j) := by
  have H := bridge hm hw hl hR hd hr hs hlen hwt
  exact ⟨Paths.cycle H, fun _ => Paths.inactive H, fun _ => Paths.active H,
    fun _ _ => Paths.distinct H⟩

end SharedCycle
#print axioms SharedCycle.activeEdge
#print axioms SharedCycle.activeIff
#print axioms SharedCycle.costEq
#print axioms SharedCycle.bridge
#print axioms SharedCycle.concrete

import Std

/- Row reduction for the shifted block, conditional on the edge and
   power bounds. Int indices h in [-L,m-W) designate surviving x columns.
   We append the indices of y, giving a contiguous pivot interval P.
   The other columns (x on I) use a second copy of their indices.
   Store pivot coefficients with reversed signs: each two-column row
   equation then compares shifted sequences. -/
namespace Kernels

structure Block where
  m : Int
  b : Int
  W : Int
  L : Int
  hb : 0 < b
  hw : 0 < W
  hm : W + b < m
  edge : L ≤ W
  cover : min W b ≤ L

variable (p : Block)

def G (h : Int) := -p.L ≤ h ∧ h < p.m-p.W
def Y (j : Int) := p.m-p.W ≤ j ∧ j < p.m-p.b
def I (j : Int) := p.m-p.W ≤ j ∧ j < p.m
def P (h : Int) := -p.L ≤ h ∧ h < p.m-min p.W p.b

def row (h : Int) := if h+p.b < p.m then h+p.b else h+p.b-p.m
def mate (j : Int) := if j+p.b < p.m then j else j-p.m
def back (h : Int) := if h < 0 then h+p.m else h

theorem partition (h : Int) : P p h ↔ G p h ∨ Y p h := by
  have := p.hm; have := p.cover; have := p.hw; have := p.hb
  unfold P G Y; omega

theorem disjoint {h : Int} (g : G p h) (y : Y p h) : False := by
  unfold G at g; unfold Y at y; omega

theorem target {h : Int} (hp : P p h) :
    -p.L ≤ row p h ∧ row p h < p.m := by
  have := p.hm; have := p.cover; have := p.hw; have := p.hb
  unfold P at hp; unfold row; split <;> omega

theorem pivot_unique {h k : Int} (hp : P p h) (kp : P p k)
    (H : row p h = row p k) : h = k := by
  have := p.edge; have := p.cover
  /- If W>b we may have L>b, but all pivots then have h+b<m. -/
  unfold P at hp kp; unfold row at H
  split at H <;> split at H <;> omega

theorem attachment {j : Int} (hj : I p j) :
    P p (mate p j) ∧ row p (mate p j) = row p j ∧ back p (mate p j) = j := by
  have := p.hm; have := p.cover; have := p.hw; have := p.hb
  unfold I at hj
  unfold P back row mate
  split <;> repeat' split
  all_goals omega

theorem collision {h j : Int} (hp : P p h) (hj : I p j) :
    row p h = row p j ↔ mate p j = h := by
  obtain ⟨ht,he,_⟩ := attachment p hj
  constructor
  · exact fun eq => pivot_unique p ht hp (he.trans eq.symm)
  · exact fun eq => eq ▸ he

theorem bad_unique {j k : Int} (hj : I p j) (hk : I p k)
    (H : row p j = row p k) : j = k := by
  obtain ⟨hp,he,hb⟩ := attachment p hj
  have h := (collision p hp hk).mp (he.trans H)
  exact hb.symm.trans ((congrArg (back p) h.symm).trans (attachment p hk).2.2)

theorem special {j : Int} (hj : I p j) :
    (Y p (mate p j) ∧ mate p j = j) ∨
    (G p (mate p j) ∧ mate p j < 0 ∧ p.m ≤ j+p.b) := by
  have := p.hm; have := p.cover; have := p.hw; have := p.hb
  unfold I at hj; unfold G Y mate; split <;> omega

theorem units {j : Int} (hj : Y p j) :
    row p j = j+p.b ∧ 0 ≤ j+p.b ∧ j+p.b < p.m := by
  have := p.hm; have := p.hb
  unfold Y at hj; unfold row; split <;> omega

theorem power_support {h : Int} (hg : G p h) :
    0 ≤ h+p.W ∧ h+p.W < p.m := by
  have := p.edge; unfold G at hg; omega

theorem power_unique {h k : Int} (hrow : h+p.W = k+p.W) : h = k := by omega

structure Weights (p : Block) where
  q : Nat
  s : Nat
  w : Int → Nat
  qpos : 0 < q
  below : ∀ h, -p.L ≤ h → h < p.m → w h < s
  positive : ∀ h, -p.L ≤ h → h < p.m → 0 < w h
  ordinary : ∀ h, -p.L ≤ h → h+p.b < p.m → w h ≤ q
  wrap : ∀ h, p.m ≤ h+p.b → h < p.m → q < w h

def pv (w : Weights p) (h : Int) := if h < p.m-p.W then w.w h else 0

theorem live (w : Weights p) {h : Int} (hp : P p h) :
    pv p w h < w.s := by
  have := p.hb; have := p.hw
  unfold P at hp
  have := w.below h hp.1 (by omega)
  unfold pv; split <;> omega

theorem heavy (w : Weights p) {j : Int} (hj : I p j) :
    pv p w (mate p j) < w.w j := by
  have := p.hm; have := p.cover; have := p.hw; have := p.hb
  rcases special p hj with ⟨hy,he⟩|⟨hg,hn,hw⟩
  · unfold Y at hy; unfold I at hj
    unfold pv; rw [ite_eq_right (by omega)]
    exact w.positive j (by omega) hj.2
  · unfold G at hg; unfold I at hj
    unfold pv; rw [ite_eq_left hg.2]
    exact Nat.lt_of_le_of_lt (w.ordinary _ hg.1 (by omega)) (w.wrap _ hw hj.2)

variable {V : Type} [Zero V]

def shift (a : Nat) (x : Nat → V) (j : Nat) : V :=
  if a ≤ j then x (j-a) else 0

def spike (k : Nat) (v : V) (j : Nat) : V := if j = k then v else 0

theorem cancel {u v : Nat} (h : u < v) (c : V) (j : Nat) :
    shift u (spike (v-u) c) j = shift v (spike 0 c) j := by
  unfold shift spike
  repeat' split
  all_goals first | rfl | omega

def Lift (x y : Int → V) (u v : Int → Nat → V) : Prop :=
  (∀ i, P p i → u i 0 = x i) ∧ (∀ j, I p j → v j 0 = y j)

def WN (w : Weights p) (x y : Int → V) : Prop :=
  ∃ u v : Int → Nat → V, Lift p x y u v ∧
    (∀ i, P p i → (∀ j, I p j → mate p j ≠ i) →
      ∀ k, k < w.s → shift (pv p w i) (u i) k = 0) ∧
    (∀ j, I p j → ∀ k, k < w.s →
      shift (pv p w (mate p j)) (u (mate p j)) k = shift (w.w j) (v j) k)

theorem odd_kernel (w : Weights p) (x y : Int → V) :
    WN p w x y ↔ ∀ i, P p i → x i = 0 := by
  constructor
  · rintro ⟨u,v,⟨hu,_⟩,alone,two⟩ i hi
    rw [← hu i hi]
    by_cases h : ∃ j, I p j ∧ mate p j = i
    · obtain ⟨j,hj,rfl⟩ := h
      have eq := two j hj _ (live p w hi)
      simpa [shift, Nat.not_le.mpr (heavy p w hj)] using eq
    · have eq := alone i hi (fun j hj e => h ⟨j,hj,e⟩) _ (live p w hi)
      simpa [shift] using eq
  · intro hx
    let u := fun i =>
      if (p.m-p.W ≤ back p i ∧ back p i < p.m) ∧ mate p (back p i) = i
      then spike (w.w (back p i) - pv p w i) (y (back p i)) else fun _ => 0
    refine ⟨u,fun j => spike 0 (y j),⟨?_,?_⟩,?_,?_⟩
    · intro i hi
      rw [hx i hi]
      unfold u; split
      · rename_i h
        have hh := heavy p w (j := back p i) h.1
        rw [h.2] at hh
        exact ite_eq_right (by omega)
      · rfl
    · intro j _
      simp [spike]
    · intro i _ hn k _
      have hb : ¬ ((p.m-p.W ≤ back p i ∧ back p i < p.m) ∧ mate p (back p i) = i) :=
        fun h => hn _ h.1 h.2
      simp [u, hb, shift]
    · intro j hj k _
      have hb := (attachment p hj).2.2
      unfold u
      rw [hb, ite_eq_left ⟨hj,rfl⟩]
      exact cancel (heavy p w hj) _ _

/- The surviving X columns have pairwise distinct targets. The
   exceptional x columns and all y are zero at this precision, so
   they contribute no constraint even if they share a target. -/
structure Long (p : Block) where
  s : Nat
  a : Int → Nat
  c : Int → Nat
  alive : ∀ i, G p i → a i < s
  dead : ∀ i, Y p i → s ≤ a i
  high : ∀ j, I p j → s ≤ c j

def WX (w : Long p) (x y : Int → V) : Prop :=
  ∃ u v : Int → Nat → V, Lift p x y u v ∧
    (∀ i, P p i → ∀ k, k < w.s → shift (w.a i) (u i) k = 0) ∧
    (∀ j, I p j → ∀ k, k < w.s → shift (w.c j) (v j) k = 0)

theorem even_kernel (w : Long p) (x y : Int → V) :
    WX p w x y ↔ ∀ i, G p i → x i = 0 := by
  constructor
  · rintro ⟨u,v,⟨hu,_⟩,h,_⟩ i hi
    have hp := (partition p i).mpr (.inl hi)
    rw [← hu i hp]
    simpa [shift] using h i hp _ (w.alive i hi)
  · intro hx
    refine ⟨fun i => spike 0 (x i),fun j => spike 0 (y j),
      ⟨by simp [spike],by simp [spike]⟩,?_,?_⟩
    · intro i hi k hk
      rcases (partition p i).mp hi with h|h
      · simp [shift, spike, hx i h]
      · have := w.dead i h
        exact ite_eq_right (by omega)
    · intro j hj k hk
      have := w.high j hj
      exact ite_eq_right (by omega)

/- Reduction modulo t retains only the y columns. The image is
   supported on x coordinates, which are themselves killed. -/
def image (x : Int → V) (k : Int) : V :=
  if p.m-p.W ≤ k-p.b ∧ k-p.b < p.m-p.b then x (k-p.b) else 0

def Kn (x : Int → V) := ∀ k, -p.L ≤ k → k < p.m → image p x k = 0

theorem kernel_mod (x : Int → V) :
    Kn p x ↔ ∀ i, Y p i → x i = 0 := by
  constructor
  · intro he i hi
    obtain ⟨_,h,h'⟩ := units p hi
    have := p.cover; have := p.hb; have := p.hw
    have hz := he (i+p.b) (by omega) h'
    unfold image at hz
    unfold Y at hi
    rw [Int.add_sub_cancel, ite_eq_left hi] at hz
    exact hz
  · intro hx k _ _
    unfold image
    split
    · rename_i h; exact hx _ h
    · rfl

def trim (x : Int → V) (i : Int) : V :=
  if i < p.m-p.W then x i else 0

theorem no_units (x : Int → V) : Kn p (trim p x) := by
  apply (kernel_mod p _).mpr
  intro i h
  exact ite_eq_right (Int.not_lt.mpr h.1)

theorem keeps (x : Int → V) {i : Int} (h : G p i) : trim p x i = x i :=
  ite_eq_left h.2

theorem matching (v : Weights p) (w : Long p) (x y : Int → V) :
    WN p v x y ↔ Kn p x ∧ WX p w x y := by
  rw [odd_kernel, kernel_mod, even_kernel]
  constructor
  · intro h
    exact ⟨fun i hy => h i ((partition p i).mpr (.inr hy)),
           fun i hg => h i ((partition p i).mpr (.inl hg))⟩
  · rintro ⟨hy,hg⟩ i hi
    exact ((partition p i).mp hi).elim (hg i) (hy i)

/- The inverse to inclusion on the two obstruction quotients is
   represented by keeping the G coordinates and zeroing y. -/
theorem representatives (w : Long p) (x y : Int → V) :
    Kn p (trim p x) ∧ WX p w (trim p x) y ↔ WX p w x y := by
  rw [even_kernel, even_kernel]
  constructor
  · rintro ⟨_,h⟩ i hi
    rw [← keeps p x hi]
    exact h _ hi
  · intro h
    exact ⟨no_units p x, fun i hi => (keeps p x hi).trans (h i hi)⟩

def size (a b : Int) := (b-a).toNat

theorem account :
    let g := size (-p.L) (p.m-p.W)
    let f := size (-p.L) p.m + size (p.m-p.W) (p.m-p.b)
    0 < g ∧ (g : Int) = p.m-p.W+p.L ∧ (f : Int) = g+2*p.W-min p.W p.b := by
  have := p.hm; have := p.hw; have := p.hb; have := p.cover
  unfold size
  omega

def step (x : Int → V) (i : Int) : V := trim p (image p x) i

theorem second (x : Int → V) : Kn p (step p x) := no_units p (image p x)

theorem zero_shift {a s : Nat} (ha : s ≤ a) (v : Nat → V)
    {j : Nat} (hj : j < s) : shift a v j = 0 := ite_eq_right (by omega)

theorem high_zero (w : Long p) (u v : Int → Nat → V) {k : Nat} (hk : k < w.s) :
    (∀ i, Y p i → shift (w.a i) (u i) k = 0) ∧
    (∀ j, I p j → shift (w.c j) (v j) k = 0) :=
  ⟨fun i hi => zero_shift (w.dead i hi) _ hk, fun j hj => zero_shift (w.high j hj) _ hk⟩

end Kernels
#print axioms Kernels.G
#print axioms Kernels.Y
#print axioms Kernels.I
#print axioms Kernels.P
#print axioms Kernels.row
#print axioms Kernels.mate
#print axioms Kernels.back
#print axioms Kernels.partition
#print axioms Kernels.disjoint
#print axioms Kernels.target
#print axioms Kernels.pivot_unique
#print axioms Kernels.attachment
#print axioms Kernels.collision
#print axioms Kernels.bad_unique
#print axioms Kernels.special
#print axioms Kernels.units
#print axioms Kernels.power_support
#print axioms Kernels.power_unique
#print axioms Kernels.pv
#print axioms Kernels.live
#print axioms Kernels.heavy
#print axioms Kernels.shift
#print axioms Kernels.spike
#print axioms Kernels.cancel
#print axioms Kernels.Lift
#print axioms Kernels.WN
#print axioms Kernels.odd_kernel
#print axioms Kernels.WX
#print axioms Kernels.even_kernel
#print axioms Kernels.image
#print axioms Kernels.Kn
#print axioms Kernels.kernel_mod
#print axioms Kernels.trim
#print axioms Kernels.no_units
#print axioms Kernels.keeps
#print axioms Kernels.matching
#print axioms Kernels.representatives
#print axioms Kernels.size
#print axioms Kernels.account
#print axioms Kernels.step
#print axioms Kernels.second
#print axioms Kernels.zero_shift
#print axioms Kernels.high_zero

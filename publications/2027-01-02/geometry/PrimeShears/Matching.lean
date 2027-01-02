import Std

/-!
Matching high summands in a commutative nonunital ring M.
In the application M is the maximal ideal modulo the socle of Q.
Multiplication by M is enough for the commutation argument. The Fitting
alternative is proved at the end for finite M with primitive blocks.
The all-high condition is an input for the graph calculation.
-/
namespace Matching
variable {M : Type} [Zero M] [Add M] [Neg M] [Mul M]

structure Laws (M : Type) [Zero M] [Add M] [Neg M] [Mul M] : Prop where
  za : ∀ x : M, 0 + x = x
  az : ∀ x : M, x + 0 = x
  comm : ∀ x y : M, x + y = y + x
  assoc : ∀ x y z : M, x + y + z = x + (y + z)
  na : ∀ x : M, -x + x = 0
  mc : ∀ x y : M, x * y = y * x
  mz : ∀ x : M, x * 0 = 0
  ma : ∀ x y z : M, x * (y + z) = x*y + x*z
  mn : ∀ x y : M, x * (-y) = -(x*y)

structure Proj (M : Type) [Zero M] [Add M] [Neg M] [Mul M] where
  f : M → M
  zero : f 0 = 0
  add : ∀ x y, f (x+y) = f x + f y
  neg : ∀ x, f (-x) = -f x
  lin : ∀ x y, f (x*y) = x * f y
  idem : ∀ x, f (f x) = f x

def iter (f : M → M) : Nat → M → M
  | 0, x => x
  | n+1, x => f (iter f n x)

def cut (P Q : Proj M) (x : M) := P.f (Q.f (P.f x))

def Fitting (P Q : Proj M) : Prop :=
  (∀ x y, P.f x = x → P.f y = y → cut P Q x = cut P Q y → x = y) ∨
  ∃ n, ∀ x, P.f x = x → iter (cut P Q) n x = 0

structure Blocks (I M : Type) [Zero M] [Add M] [Neg M] [Mul M] where
  atId : I → Proj M
  disjoint : ∀ i j, i ≠ j → ∀ x, (atId i).f ((atId j).f x) = 0
  joint : ∀ x, (∀ i, (atId i).f x = 0) → x = 0
  high : ∀ i, ∃ x y, (atId i).f (x*y) ≠ 0

def Square (x : M) : Prop :=
  ∀ U : M → Prop, U 0 → (∀ a b, U (a*b)) →
    (∀ a b, U a → U b → U (a+b)) → (∀ a, U a → U (-a)) → U x

def Soc (x : M) : Prop := ∀ y, y*x = 0

def Same (P Q : Proj M) : Prop := ∀ x y, P.f (x*y) = Q.f (x*y)

def Overlap (P Q : Proj M) : Prop := ∃ x y, Q.f (P.f (x*y)) ≠ 0

variable (L : Laws M) (P Q : Proj M)
include L

theorem left (x y : M) : P.f (x*y) = P.f x * y := by
  rw [L.mc x y, P.lin, L.mc]

theorem commute (x y : M) : P.f (Q.f (x*y)) = Q.f (P.f (x*y)) := by
  rw [Q.lin, left L P, left L P, Q.lin]

theorem multiplicative (x y : M) : P.f (x*y) = P.f x * P.f y := by
  calc
    _ = P.f (P.f (x*y)) := (P.idem _).symm
    _ = _ := by rw [P.lin x y, left L P]

theorem flip_overlap (h : Overlap P Q) : Overlap Q P := by
  obtain ⟨x,y,hxy⟩ := h
  exact ⟨x,y, by rwa [commute L P Q]⟩

theorem cut_prod (x y : M) : cut P Q (P.f (x*y)) = Q.f (P.f (x*y)) := by
  rw [cut, P.idem, P.lin x y, commute L P Q, ← P.lin x y, P.idem]

omit L [Zero M] [Add M] [Neg M] [Mul M] in
theorem iter_fixed (f : M → M) (x : M) (h : f x = x) (n : Nat) :
    iter f n x = x := by
  induction n with
  | zero => rfl
  | succ n ih => rw [iter, ih, h]

theorem overlap_fixes (hf : Fitting P Q) (h : Overlap P Q) (x y : M) :
    Q.f (P.f (x*y)) = P.f (x*y) := by
  have fix : ∀ a b, P.f (Q.f (P.f (a*b))) = Q.f (P.f (a*b)) := by
    intro a b
    rw [P.lin a b, commute L P Q, ← P.lin a b, P.idem]
  have fix' : ∀ a b, cut P Q (Q.f (P.f (a*b))) = Q.f (P.f (a*b)) := by
    intro a b
    rw [cut, fix, Q.idem, fix]
  rcases hf with inj | ⟨n, nil⟩
  · apply inj _ _ (fix x y) (P.idem _)
    rw [fix', cut_prod L]
  · obtain ⟨a,b,hab⟩ := h
    have hn := nil _ (fix a b)
    rw [iter_fixed _ _ (fix' a b)] at hn
    exact False.elim (hab hn)

theorem matched (hf : Fitting P Q) (hg : Fitting Q P) (h : Overlap P Q) :
    Same P Q := by
  intro x y
  calc
    _ = Q.f (P.f (x*y)) := (overlap_fixes L P Q hf h x y).symm
    _ = P.f (Q.f (x*y)) := (commute L P Q x y).symm
    _ = _ := overlap_fixes L Q P hg (flip_overlap L P Q h) x y

variable {I J : Type} (B : Blocks I M) (C : Blocks J M)

theorem match_exists
    (hf : ∀ i j, Fitting (B.atId i) (C.atId j))
    (hg : ∀ j i, Fitting (C.atId j) (B.atId i))
    (i : I) : ∃ j, Same (B.atId i) (C.atId j) := by
  obtain ⟨x,y,h⟩ := B.high i
  apply Classical.byContradiction
  intro no
  apply h
  apply C.joint
  intro j
  apply Classical.byContradiction
  intro hn
  exact no ⟨j, matched L _ _ (hf i j) (hg j i) ⟨x,y,hn⟩⟩

omit L in
theorem same_flip (h : Same P Q) : Same Q P := fun x y => (h x y).symm

omit L in
theorem unique (i : I) {j k : J}
    (hj : Same (B.atId i) (C.atId j)) (hk : Same (B.atId i) (C.atId k)) : j = k := by
  obtain ⟨x,y,h⟩ := B.high i
  apply Classical.byContradiction
  intro hn
  apply h
  have e := C.disjoint j k hn (x*y)
  rw [← hk x y, hj x y, (C.atId j).idem] at e
  exact (hj x y).trans e

theorem match_bijection
    (hf : ∀ i j, Fitting (B.atId i) (C.atId j))
    (hg : ∀ j i, Fitting (C.atId j) (B.atId i)) :
    ∃ σ : I → J, (Function.Injective σ ∧ Function.Surjective σ) ∧
      ∀ i j, σ i = j ↔ Same (B.atId i) (C.atId j) := by
  let σ := fun i => Classical.choose (match_exists L B C hf hg i)
  have hs : ∀ i, Same (B.atId i) (C.atId (σ i)) :=
    fun i => Classical.choose_spec (match_exists L B C hf hg i)
  refine ⟨σ, ⟨?_, ?_⟩, ?_⟩
  · intro i k h
    have hi := hs i
    rw [h] at hi
    exact unique C B (σ k) (same_flip _ _ hi) (same_flip _ _ (hs k))
  · intro j
    obtain ⟨i,h⟩ := match_exists L C B hg hf j
    exact ⟨i, unique B C i (hs i) (same_flip _ _ h)⟩
  · intro i j
    exact ⟨fun e => e ▸ hs i, unique B C i (hs i)⟩

omit L in
theorem on_square (h : Same P Q) {x : M} (hx : Square x) : P.f x = Q.f x := by
  apply hx (fun z => P.f z = Q.f z) (P.zero.trans Q.zero.symm) h
  · intro a b ha hb
    rw [P.add, Q.add, ha, hb]
  · intro a ha
    rw [P.neg, Q.neg, ha]

def displacement (x : M) := Q.f x + -(P.f x)

theorem into_soc (h : Same P Q) (x : M) : Soc (displacement P Q x) := by
  intro a
  rw [displacement, L.ma, L.mn, ← Q.lin, ← P.lin, h, L.comm, L.na]

theorem plus_opposite (x : M) : x + -x = 0 := (L.comm _ _).trans (L.na x)

theorem cancel (x y : M) (h : x + -y = 0) : x = y := by
  calc
    x = x + -y + y := by rw [L.assoc, L.na, L.az]
    _ = y := by rw [h, L.za]

theorem zero_on_square (h : Same P Q) {x : M} (hx : Square x) :
    displacement P Q x = 0 := by
  rw [displacement, on_square P Q h hx, plus_opposite L]

theorem swap_add (a b c d : M) : a+b+(c+d) = a+c+(b+d) := by
  rw [L.assoc, ← L.assoc b, L.comm b c, L.assoc c, L.assoc]

theorem neg_add (a b : M) : -(a+b) = -a + -b := by
  calc
    _ = -(a+b) + ((a+b) + (-a + -b)) := by
      rw [swap_add L a b, plus_opposite L, plus_opposite L, L.za, L.az]
    _ = -a + -b := by rw [← L.assoc, L.na, L.za]

theorem shift_add (x y : M) :
    displacement P Q (x+y) = displacement P Q x + displacement P Q y := by
  unfold displacement
  rw [P.add, Q.add, neg_add L, swap_add L]

theorem modulo_square (h : Same P Q) {x y : M} (hxy : Square (x + -y)) :
    displacement P Q x = displacement P Q y := by
  have e := zero_on_square L P Q h hxy
  rw [shift_add L] at e
  apply cancel L
  have t : displacement P Q (-y) = -(displacement P Q y) := by
    unfold displacement
    rw [Q.neg, P.neg, neg_add L]
  rwa [t] at e

variable (ha : ∀ x : M, Soc x → Square x)

include ha in
theorem diagonal_zero (h : Same P Q) {x : M} (hx : P.f x = x) :
    P.f (displacement P Q x) = 0 := by
  rw [on_square P Q h (ha _ (into_soc L P Q h x))]
  rw [displacement, Q.add, Q.neg, Q.idem, hx, plus_opposite L]

include ha in
theorem back (h : Same P Q) {x : M} (hx : P.f x = x) :
    P.f (Q.f x) = x := by
  have e := diagonal_zero L P Q ha h hx
  rw [displacement, P.add, P.neg, P.idem, hx] at e
  exact cancel L _ _ e

theorem graph (x : M) (hx : P.f x = x) :
    Q.f x = x + displacement P Q x := by
  rw [displacement, hx, L.comm x, L.assoc, L.na, L.az]

include ha in
theorem graph_image (h : Same P Q) (y : M) :
    Q.f y = y ↔ ∃ x, P.f x = x ∧ y = x + displacement P Q x := by
  constructor
  · intro hy
    exact ⟨P.f y, P.idem _, (back L Q P ha (same_flip P Q h) hy).symm.trans
      (graph L P Q _ (P.idem _))⟩
  · rintro ⟨x,hx,rfl⟩
    rw [← graph L P Q x hx, Q.idem]

include ha in
theorem fixed_algebra (h : Same P Q) :
    (∀ x, P.f x = x → P.f (Q.f x) = x) ∧
    (∀ y, Q.f y = y → Q.f (P.f y) = y) ∧
    (∀ x y, Q.f (x*y) = Q.f x * Q.f y) ∧
    (∀ x y, P.f (x*y) = P.f x * P.f y) :=
  ⟨fun _ hx => back L P Q ha h hx,
   fun _ hy => back L Q P ha (same_flip P Q h) hy,
   multiplicative L Q, multiplicative L P⟩

omit L in
theorem same_square_iff :
    Same P Q ↔ (∀ x, Square x → P.f x = Q.f x) := by
  constructor
  · exact fun h _ hx => on_square P Q h hx
  · exact fun h x y => h _ (fun _ _ prod _ _ => prod x y)

/-- Compare the embedded square submodules themselves, not their lengths. -/
def Foot (P : Proj M) (x : M) : Prop := Square x ∧ P.f x = x

omit L in
theorem square_image {x : M} (hx : Square x) : Square (P.f x) := by
  intro U z prod add neg
  refine hx (fun a => U (P.f a)) ?_ ?_ ?_ ?_
  · rw [P.zero]; exact z
  · intro a b; rw [P.lin]; apply prod
  · intro a b ha' hb; rw [P.add]; exact add _ _ ha' hb
  · intro a ha'; rw [P.neg]; exact neg _ ha'

theorem commute_square {x : M} (hx : Square x) : P.f (Q.f x) = Q.f (P.f x) := by
  refine hx (fun a => P.f (Q.f a) = Q.f (P.f a)) ?_ (commute L P Q) ?_ ?_
  · rw [P.zero, Q.zero, P.zero]
  · intro a b h1 h2
    rw [Q.add, P.add, P.add, Q.add, h1, h2]
  · intro a h1
    rw [Q.neg, P.neg, P.neg, Q.neg, h1]

theorem same_foot : Same P Q ↔ (∀ x, Foot P x ↔ Foot Q x) := by
  constructor
  · intro h x
    exact ⟨fun hx => ⟨hx.1, (on_square P Q h hx.1).symm.trans hx.2⟩,
      fun hx => ⟨hx.1, (on_square P Q h hx.1).trans hx.2⟩⟩
  · intro h
    apply (same_square_iff P Q).mpr
    intro a ha'
    have t := ((h _).mp ⟨square_image P ha', P.idem a⟩).2
    have u := ((h _).mpr ⟨square_image Q ha', Q.idem a⟩).2
    exact t.symm.trans ((commute_square L P Q ha').symm.trans u)

variable {V : Type} [Zero V] [Add V]

/-- Lift products take values in the original ring. Products with one
socle and one square argument vanish in the all-high setting. -/
structure Pairing (M V : Type) [Zero M] [Add M] [Neg M] [Mul M]
    [Zero V] [Add V] where
  pair : M → M → V
  add_left : ∀ x y z, pair (x+y) z = pair x z + pair y z
  add_right : ∀ x y z, pair x (y+z) = pair x y + pair x z
  kill : ∀ x y, Square x → Soc y → pair x y = 0
  az : ∀ x : V, x + 0 = x
  za : ∀ x : V, 0 + x = x

variable (b : Pairing M V)

omit L in
include ha in
theorem graph_pair {x y a c : M} (h : b.pair x y = 0)
    (hs : Soc a) (ht : Soc c) :
    b.pair (x+a) (y+c) = b.pair x c + b.pair a y := by
  rw [b.add_left, b.add_right, b.add_right, h, b.kill a c (ha a hs) ht, b.za, b.az]

include ha in
theorem reciprocal (P' Q' : Proj M)
    (h : Same P Q) (h' : Same P' Q') {x y : M}
    (hx : P.f x = x) (hy : P'.f y = y)
    (hold : b.pair x y = 0) :
    b.pair (Q.f x) (Q'.f y) = 0 ↔
    b.pair x (displacement P' Q' y) + b.pair (displacement P Q x) y = 0 := by
  rw [graph L P Q x hx, graph L P' Q' y hy,
    graph_pair ha b hold (into_soc L P Q h x) (into_soc L P' Q' h' y)]

structure Shear (M : Type) [Zero M] [Add M] [Neg M] [Mul M] where
  f : M → M
  add : ∀ x y, f (x+y) = f x + f y
  vanish : ∀ x, Square x → f x = 0
  land : ∀ x, Soc (f x)

variable (F : Shear M)

def move (x : M) := x + F.f x
def undo (x : M) := x + -(F.f x)

theorem move_add (x y : M) : move F (x+y) = move F x + move F y := by
  unfold move
  rw [F.add, swap_add L]

theorem fixes_square {x : M} (hx : Square x) : move F x = x := by
  rw [move, F.vanish x hx, L.az]

theorem move_linear (x y : M) : move F (x*y) = x * move F y := by
  rw [fixes_square L F (fun _ _ prod _ _ => prod x y)]
  rw [move, L.ma, F.land y x, L.az]

include ha in
theorem inverse (x : M) : undo F (move F x) = x ∧ move F (undo F x) = x := by
  have t := ha _ (F.land x)
  have nt : Square (-(F.f x)) := fun U z prod a n => n _ (t U z prod a n)
  constructor
  · rw [undo, move, F.add, F.vanish _ t, L.az, L.assoc, plus_opposite L, L.az]
  · rw [move, undo, F.add, F.vanish _ nt, L.az, L.assoc, L.na, L.az]

include ha in
theorem shear_iso : Function.Injective (move F) ∧ Function.Surjective (move F) ∧
    (∀ x y, move F (x+y) = move F x + move F y) ∧
    (∀ x y, move F (x*y) = x * move F y) ∧
    (∀ x, Square x → move F x = x) := by
  refine ⟨?_, fun y => ⟨undo F y, (inverse L ha F y).2⟩, move_add L F,
    move_linear L F, fun _ h => fixes_square L F h⟩
  intro x y h
  exact (inverse L ha F x).1.symm.trans
    ((congrArg (undo F) h).trans (inverse L ha F y).1)

omit L in
include ha in
theorem shear_orthogonal {x y : M} (h : b.pair x y = 0) :
    b.pair (move F x) (move F y) = 0 ↔ b.pair x (F.f y) + b.pair (F.f x) y = 0 := by
  unfold move
  rw [graph_pair ha b h (F.land x) (F.land y)]

end Matching
#print axioms Matching.iter
#print axioms Matching.cut
#print axioms Matching.Fitting
#print axioms Matching.Square
#print axioms Matching.Soc
#print axioms Matching.Same
#print axioms Matching.Overlap
#print axioms Matching.left
#print axioms Matching.commute
#print axioms Matching.multiplicative
#print axioms Matching.flip_overlap
#print axioms Matching.cut_prod
#print axioms Matching.iter_fixed
#print axioms Matching.overlap_fixes
#print axioms Matching.matched
#print axioms Matching.match_exists
#print axioms Matching.same_flip
#print axioms Matching.unique
#print axioms Matching.match_bijection
#print axioms Matching.on_square
#print axioms Matching.displacement
#print axioms Matching.into_soc
#print axioms Matching.plus_opposite
#print axioms Matching.cancel
#print axioms Matching.zero_on_square
#print axioms Matching.swap_add
#print axioms Matching.neg_add
#print axioms Matching.shift_add
#print axioms Matching.modulo_square
#print axioms Matching.diagonal_zero
#print axioms Matching.back
#print axioms Matching.graph
#print axioms Matching.graph_image
#print axioms Matching.fixed_algebra
#print axioms Matching.same_square_iff
#print axioms Matching.Foot
#print axioms Matching.square_image
#print axioms Matching.commute_square
#print axioms Matching.same_foot
#print axioms Matching.graph_pair
#print axioms Matching.reciprocal
#print axioms Matching.move
#print axioms Matching.undo
#print axioms Matching.move_add
#print axioms Matching.fixes_square
#print axioms Matching.move_linear
#print axioms Matching.inverse
#print axioms Matching.shear_iso
#print axioms Matching.shear_orthogonal
namespace Matching

theorem repeat_seq {α : Type} (l : List α) (u : Nat → α) (hl : ∀ n, u n ∈ l) :
    ∃ i j, i < j ∧ u i = u j := by
  induction l generalizing u with
  | nil => have h := hl 0; simp at h
  | cons a l ih =>
    by_cases h : ∃ n, u n = a
    · obtain ⟨n, hn⟩ := h
      by_cases h' : ∃ m, n < m ∧ u m = a
      · obtain ⟨m,hm,e⟩ := h'
        exact ⟨n,m,hm,hn.trans e.symm⟩
      · have hs : ∀ i, u (n+1+i) ∈ l := by
          intro i
          exact (List.mem_cons.mp (hl _)).resolve_left (fun e => h' ⟨_, by omega, e⟩)
        obtain ⟨i,j,hi,e⟩ := ih (fun i => u (n+1+i)) hs
        exact ⟨n+1+i,n+1+j,by omega,e⟩
    · exact ih u (fun k => (List.mem_cons.mp (hl k)).resolve_left (fun e => h ⟨k,e⟩))

theorem partial_maps {α : Type} (z : α) (l : List α) (hl : ∀ x, x ∈ l)
    (t : List α) : ∃ w : List (α → α), ∀ f : α → α,
      ∃ g, g ∈ w ∧ ∀ x, x ∈ t → g x = f x := by
  classical
  induction t with
  | nil => exact ⟨[fun _ => z], fun _ => ⟨fun _ => z, by simp, by simp⟩⟩
  | cons a t ih =>
    obtain ⟨w,hw⟩ := ih
    let patch := fun (g : α → α) (b x : α) => if x = a then b else g x
    refine ⟨w.flatMap (fun g => l.map (patch g)), ?_⟩
    intro f
    obtain ⟨g,hg,hgf⟩ := hw f
    refine ⟨patch g (f a), List.mem_flatMap.mpr ⟨g,hg,List.mem_map.mpr ⟨_,hl _,rfl⟩⟩,?_⟩
    intro x hx
    by_cases e : x = a
    · simp [patch,e]
    · exact (ite_eq_right e).trans (hgf x ((List.mem_cons.mp hx).resolve_left e))

theorem iter_add {M : Type} (f : M → M) (a b : Nat) (x : M) :
    iter f (a+b) x = iter f a (iter f b x) := by
  induction a with
  | zero => rw [Nat.zero_add, iter]
  | succ a ih => rw [Nat.succ_add, iter, iter, ih]

theorem power_projector {M : Type} (z : M) (l : List M) (hl : ∀ x, x ∈ l)
    (f : M → M) : ∃ n, 0 < n ∧ ∀ x, iter f n (iter f n x) = iter f n x := by
  obtain ⟨w,hw⟩ := partial_maps z l hl l
  have all : ∀ n, iter f n ∈ w := by
    intro n
    obtain ⟨g,hg,e⟩ := hw (iter f n)
    rwa [show g = iter f n from funext (fun x => e x (hl x))] at hg
  obtain ⟨i,j,lt,he⟩ := repeat_seq w (iter f) all
  let d := j-i
  have hd : 0 < d := by unfold d; omega
  have periodic (a : Nat) (ha : i ≤ a) (x : M) : iter f (a+d) x = iter f a x := by
    have e : a+d = (a-i)+j := by unfold d; omega
    rw [e, iter_add, ← he, ← iter_add, Nat.sub_add_cancel ha]
  have many (k a : Nat) (ha : i ≤ a) (x : M) :
      iter f (a + k*d) x = iter f a x := by
    induction k with
    | zero => simp
    | succ k ih => rw [Nat.succ_mul, ← Nat.add_assoc, periodic _ (by omega), ih]
  have h := Nat.le_mul_of_pos_right (i+1) hd
  refine ⟨(i+1)*d,by omega,fun x => ?_⟩
  rw [← iter_add]
  exact many _ _ (by omega) x

variable {M : Type} [Zero M] [Add M] [Neg M] [Mul M] (P Q : Proj M)

/-- Indecomposability expressed by absence of a nontrivial idempotent
linear endomorphism on the image. The ambient function is only required
to preserve operations when its arguments lie in the block. -/
def Primitive : Prop :=
  ∀ g : M → M, (∀ x, P.f x = x → P.f (g x) = g x) →
    (∀ x y, P.f x = x → P.f y = y → g (x+y) = g x + g y) →
    (∀ a x, P.f x = x → g (a*x) = a * g x) →
    (∀ x, P.f x = x → g (g x) = g x) →
    (∀ x, P.f x = x → g x = x) ∨ (∀ x, P.f x = x → g x = 0)

theorem finite_fitting (l : List M) (hl : ∀ x, x ∈ l) (hp : Primitive P) : Fitting P Q := by
  obtain ⟨n,hn,h⟩ := power_projector 0 l hl (cut P Q)
  have land (x : M) (hx : P.f x = x) : P.f (iter (cut P Q) n x) = iter (cut P Q) n x := by
    cases n with
    | zero => exact hx
    | succ n => exact P.idem _
  have add (m : Nat) (x y : M) :
      iter (cut P Q) m (x+y) = iter (cut P Q) m x + iter (cut P Q) m y := by
    induction m with
    | zero => rfl
    | succ m ih => rw [iter, iter, iter, ih, cut, P.add, Q.add, P.add]; rfl
  have lin (m : Nat) (a x : M) :
      iter (cut P Q) m (a*x) = a * iter (cut P Q) m x := by
    induction m with
    | zero => rfl
    | succ m ih => rw [iter, iter, ih, cut, P.lin, Q.lin, P.lin]; rfl
  rcases hp _ land (fun x y _ _ => add n x y) (fun a x _ => lin n a x)
      (fun x _ => h x) with yes | no
  · left
    intro x y hx hy hxy
    have eq : iter (cut P Q) n x = iter (cut P Q) n y := by
      have e := congrArg (iter (cut P Q) (n-1)) hxy
      have en : n-1+1=n := by omega
      change iter (cut P Q) (n-1) (iter (cut P Q) 1 x) =
        iter (cut P Q) (n-1) (iter (cut P Q) 1 y) at e
      rwa [← iter_add, ← iter_add, en] at e
    rwa [yes x hx, yes y hy] at eq
  · exact Or.inr ⟨n,no⟩

theorem finite_matching (L : Laws M) (l : List M) (hl : ∀ x, x ∈ l)
    {I J : Type} (B : Blocks I M) (C : Blocks J M)
    (hb : ∀ i, Primitive (B.atId i)) (hc : ∀ j, Primitive (C.atId j)) :
    ∃ σ : I → J, (Function.Injective σ ∧ Function.Surjective σ) ∧
      ∀ i j, σ i = j ↔ ∀ x, Foot (B.atId i) x ↔ Foot (C.atId j) x := by
  obtain ⟨σ,good,e⟩ := match_bijection L B C (fun i _ => finite_fitting _ _ l hl (hb i))
    (fun j _ => finite_fitting _ _ l hl (hc j))
  exact ⟨σ,good, fun i j => (e i j).trans (same_foot L _ _)⟩

end Matching
#print axioms Matching.repeat_seq
#print axioms Matching.partial_maps
#print axioms Matching.iter_add
#print axioms Matching.power_projector
#print axioms Matching.Primitive
#print axioms Matching.finite_fitting
#print axioms Matching.finite_matching

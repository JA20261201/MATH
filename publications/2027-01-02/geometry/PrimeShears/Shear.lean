import Std

/-!
The shear on the radical and its effect on graph summands.
R models the radical, M the radical modulo the socle, and T the
tangent quotient. All three use additive operations, not field
coordinates. The pairing is used only on the image of K; it takes
values in the radical (in the application, in its socle).
-/
namespace Shear

structure Plus (X : Type) [Zero X] [Add X] [Neg X] : Prop where
  za : ∀ x : X, 0 + x = x
  az : ∀ x : X, x + 0 = x
  aa : ∀ x y z : X, x + y + z = x + (y + z)
  ac : ∀ x y : X, x + y = y + x
  an : ∀ x : X, x + -x = 0

namespace Plus
variable {X : Type} [Zero X] [Add X] [Neg X] (L : Plus X)
include L

theorem na (x : X) : -x + x = 0 := (L.ac _ _).trans (L.an x)

theorem undo (x y : X) : x + y + -y = x := by
  rw [L.aa, L.an, L.az]

theorem redo (x y : X) : x + -y + y = x := by
  rw [L.aa, L.na, L.az]

theorem exch (x y z : X) : x + y + z = x + z + y := by
  rw [L.aa, L.ac y z, ← L.aa]

theorem shuffle (x y z w : X) : x + y + (z + w) = x + z + (y + w) := by
  rw [← L.aa, L.exch x y z, L.aa]

end Plus

structure Model (R M T : Type) [Zero R] [Add R] [Neg R] [Mul R]
    [Zero M] [Add M] [Neg M] [Zero T] [Add T] where
  rad : Plus R
  modSoc : Plus M
  tz : ∀ t : T, t + 0 = t
  mc : ∀ x y : R, x*y = y*x
  ma : ∀ x y z : R, x * (y+z) = x*y + x*z
  p : R
  q : R → M
  qAdd : ∀ x y, q (x+y) = q x + q y
  qNeg : ∀ x, q (-x) = -q x
  top : M → T
  topAdd : ∀ x y, top (x+y) = top x + top y
  topNegZero : ∀ x, top x = 0 → top (-x) = 0
  topProd : ∀ x y, top (q (x*y)) = 0
  K : T → M
  kAdd : ∀ u v, K (u+v) = K u + K v
  kZero : K 0 = 0
  kPrime : K (top (q p)) = 0
  deep : ∀ u, top (K u) = 0
  pair : M → T → R
  eval : ∀ (x y : R) u, q x = K u → x*y = pair (K u) (top (q y))
  zeroLeft : ∀ t, pair 0 t = 0
  skew : ∀ u v, pair (K u) v + pair (K v) u = 0

variable {R M T : Type} [Zero R] [Add R] [Neg R] [Mul R]
  [Zero M] [Add M] [Neg M] [Zero T] [Add T]
namespace Model
variable (D : Model R M T)

def tan (x : R) := D.top (D.q x)

theorem image_annihilates_prime (u : T) : D.pair (D.K u) (D.tan D.p) = 0 := by
  have h := D.skew u (D.tan D.p)
  have hp : D.K (D.tan D.p) = 0 := D.kPrime
  rwa [hp, D.zeroLeft, D.rad.az] at h

/-- All lifts, before choosing a linear section. -/
theorem killed_by_p (x : R) (hx : ∃ u, D.q x = D.K u) : D.p * x = 0 := by
  obtain ⟨u, hu⟩ := hx
  rw [D.mc, D.eval x D.p u hu]
  exact D.image_annihilates_prime u

theorem pair_zero (u : T) : D.pair (D.K u) 0 = 0 := by
  have h := D.skew u 0
  rwa [D.kZero, D.zeroLeft, D.rad.az] at h

include D in
theorem mul_add (x y z : R) : (x + y) * z = x*z + y*z := by
  rw [D.mc, D.ma, D.mc z x, D.mc z y]

theorem tan_add (x y : R) : D.tan (x+y) = D.tan x + D.tan y := by
  rw [tan, D.qAdd, D.topAdd]; rfl

/-- Only the restriction of E to the image is used. -/
structure Section where
  E : M → R
  zero : E 0 = 0
  add : ∀ u v, E (D.K u + D.K v) = E (D.K u) + E (D.K v)
  lift : ∀ u, D.q (E (D.K u)) = D.K u

variable (L : D.Section)

def step (x : R) : R := L.E (D.K (D.tan x))
def forward (x : R) : R := x + D.step L x
def backward (x : R) : R := x + -D.step L x

theorem step_add (x y : R) : D.step L (x+y) = D.step L x + D.step L y := by
  rw [step, D.tan_add, D.kAdd, L.add]; rfl

theorem step_deep (x : R) : D.tan (D.step L x) = 0 := by
  unfold tan step
  rw [L.lift, D.deep]

theorem forward_add (x y : R) :
    D.forward L (x+y) = D.forward L x + D.forward L y := by
  unfold forward
  rw [D.step_add, D.rad.shuffle]

theorem forward_fix (x : R) (h : D.tan x = 0) : D.forward L x = x := by
  rw [forward, step, h, D.kZero, L.zero, D.rad.az]

theorem forward_prime : D.forward L D.p = D.p := by
  rw [forward, step, tan, D.kPrime, L.zero, D.rad.az]

theorem step_product (x y : R) :
    D.step L x * y = D.pair (D.K (D.tan x)) (D.tan y) :=
  D.eval _ _ _ (L.lift _)

theorem step_square (x y : R) : D.step L x * D.step L y = 0 := by
  rw [D.step_product, D.step_deep, D.pair_zero]

theorem forward_mul (x y : R) :
    D.forward L (x*y) = D.forward L x * D.forward L y := by
  rw [D.forward_fix L _ (D.topProd x y), forward, forward, D.mul_add,
    D.ma, D.ma, D.step_square, D.rad.az, D.mc x (D.step L y),
    D.step_product, D.step_product, D.rad.aa, D.skew, D.rad.az]

theorem tan_forward (x : R) : D.tan (D.forward L x) = D.tan x := by
  rw [forward, D.tan_add, D.step_deep, D.tz]

theorem tan_backward (x : R) : D.tan (D.backward L x) = D.tan x := by
  have hn : D.tan (-D.step L x) = 0 := by
    unfold tan
    rw [D.qNeg, D.topNegZero _ (D.step_deep L x)]
  rw [backward, D.tan_add, hn, D.tz]

theorem backward_forward (x : R) : D.backward L (D.forward L x) = x := by
  rw [backward, step, D.tan_forward, forward]
  exact D.rad.undo _ _

theorem forward_backward (x : R) : D.forward L (D.backward L x) = x := by
  rw [forward, step, D.tan_backward, backward]
  exact D.rad.redo _ _

theorem automorphism :
    (∀ x y, D.forward L (x+y) = D.forward L x + D.forward L y) ∧
    (∀ x y, D.forward L (x*y) = D.forward L x * D.forward L y) ∧
    Function.Injective (D.forward L) ∧ Function.Surjective (D.forward L) ∧
    D.forward L D.p = D.p := by
  refine ⟨D.forward_add L, D.forward_mul L, ?_, ?_, D.forward_prime L⟩
  · intro x y h
    have hh := congrArg (D.backward L) h
    rwa [D.backward_forward, D.backward_forward] at hh
  · exact fun y => ⟨D.backward L y, D.forward_backward L y⟩

/-- The induced map modulo the socle. -/
def down (z : M) : M := z + D.K (D.top z)

theorem project_forward (x : R) : D.q (D.forward L x) = D.down (D.q x) := by
  rw [forward, D.qAdd, step, L.lift]; rfl

theorem down_injective : Function.Injective D.down := by
  have inv : ∀ z, D.down z + -D.K (D.top (D.down z)) = z := by
    intro z
    unfold down
    rw [D.topAdd, D.deep, D.tz, D.modSoc.undo]
  intro x y h
  exact (inv x).symm.trans ((congrArg (fun z => z + -D.K (D.top z)) h).trans (inv y))

/-- I selects one summand. The decomposition of K into H (diagonal)
and O (off-diagonal) requires only H to preserve this summand.
In particular the same lemma applies to each index of a splitting. -/
structure Block (I : M → Prop) where
  add : ∀ x y, I x → I y → I (x + y)
  neg : ∀ x, I x → I (-x)
  H : T → M
  O : T → M
  decomp : ∀ t, D.K t = H t + O t
  diagonal : ∀ x, I x → I (H (D.top x))
  low : ∀ t, D.top (H t) = 0

def graph (I : M → Prop) (F : T → M) (z : M) : Prop :=
  ∃ u, I u ∧ z = u + F (D.top u)

variable {I : M → Prop} (B : D.Block I) (F : T → M)

theorem reparametrize (hF : ∀ t, D.top (F t) = 0) (u : M) :
    D.down (u + F (D.top u)) =
      (u + B.H (D.top u)) +
        (F (D.top (u + B.H (D.top u))) + B.O (D.top (u + B.H (D.top u)))) := by
  rw [down, D.topAdd, hF, D.tz, B.decomp, D.topAdd, B.low, D.tz, D.modSoc.shuffle]

theorem diagonal_onto (u : M) (hu : I u) :
    ∃ v, I v ∧ v + B.H (D.top v) = u := by
  refine ⟨u + -B.H (D.top u), B.add _ _ hu (B.neg _ (B.diagonal _ hu)), ?_⟩
  rw [D.topAdd, D.topNegZero _ (B.low _), D.tz, D.modSoc.redo]

theorem translate (hF : ∀ t, D.top (F t) = 0) (z : M) :
    D.graph I F z ↔ D.graph I (fun t => F t + B.O t) (D.down z) := by
  constructor
  · rintro ⟨u, hu, rfl⟩
    exact ⟨_, B.add _ _ hu (B.diagonal _ hu), D.reparametrize B F hF u⟩
  · rintro ⟨u, hu, he⟩
    obtain ⟨v, hv, rfl⟩ := D.diagonal_onto B u hu
    exact ⟨v, hv, D.down_injective (he.trans (D.reparametrize B F hF v).symm)⟩

theorem graph_transport (hF : ∀ t, D.top (F t) = 0) (x : R) :
    D.graph I F (D.q x) ↔
    D.graph I (fun t => F t + B.O t) (D.q (D.forward L x)) := by
  rw [D.project_forward]
  exact D.translate B F hF _

end Model

/-- Nonnegative integer multiples in the additive radical. -/
def times {X : Type} [Zero X] [Add X] (x : X) : Nat → X
  | 0 => 0
  | n+1 => times x n + x

namespace Model
variable (D : Model R M T) (L : D.Section)

/-- The integer-plus-radical presentation of the ambient ring:
rep n x represents n times the unit plus x. The equality criterion
records the overlap of the integers and the radical. -/
structure Ambient (Q : Type) [One Q] [Add Q] [Mul Q] where
  prime : Nat
  rep : Nat → R → Q
  head : Q → Nat
  tail : Q → R
  cover : ∀ z, rep (head z) (tail z) = z
  one : rep 1 0 = 1
  eq : ∀ n m x y, rep n x = rep m y ↔ ∃ a b : Nat,
      n + a*prime = m + b*prime ∧ x + times D.p b = y + times D.p a
  plus : ∀ n m x y, rep n x + rep m y = rep (n+m) (x+y)
  prod : ∀ n m x y, rep n x * rep m y =
    rep (n*m) (times y n + times x m + x*y)

theorem forward_zero : D.forward L 0 = 0 := by
  have h := D.forward_add L 0 0
  rw [D.rad.az] at h
  have hh := congrArg (fun z => z + -D.forward L 0) h
  change D.forward L 0 + -D.forward L 0 =
    D.forward L 0 + D.forward L 0 + -D.forward L 0 at hh
  rw [D.rad.undo, D.rad.an] at hh
  exact hh.symm

theorem forward_times (x : R) (n : Nat) :
    D.forward L (times x n) = times (D.forward L x) n := by
  induction n with
  | zero => exact D.forward_zero L
  | succ n ih => rw [times, times, D.forward_add, ih]

variable {Q : Type} [One Q] [Add Q] [Mul Q] (C : D.Ambient Q)

def extend (z : Q) := C.rep (C.head z) (D.forward L (C.tail z))

theorem respect (n m : Nat) (x y : R) :
    C.rep n (D.forward L x) = C.rep m (D.forward L y) ↔ C.rep n x = C.rep m y := by
  have hp : ∀ a z, D.forward L (z + times D.p a) = D.forward L z + times D.p a := by
    intro a z
    rw [D.forward_add, D.forward_times, D.forward_prime]
  rw [C.eq, C.eq]
  constructor
  · rintro ⟨a,b,h,e⟩
    exact ⟨a,b,h,(D.automorphism L).2.2.1 (((hp b x).trans e).trans (hp a y).symm)⟩
  · rintro ⟨a,b,h,e⟩
    exact ⟨a,b,h,(hp b x).symm.trans ((congrArg (D.forward L) e).trans (hp a y))⟩

theorem extend_rep (n : Nat) (x : R) :
    D.extend L C (C.rep n x) = C.rep n (D.forward L x) :=
  (D.respect L C _ _ _ _).mpr (C.cover _)

theorem unital :
    D.extend L C 1 = 1 ∧
    (∀ z w, D.extend L C (z+w) = D.extend L C z + D.extend L C w) ∧
    (∀ z w, D.extend L C (z*w) = D.extend L C z * D.extend L C w) ∧
    Function.Injective (D.extend L C) ∧ Function.Surjective (D.extend L C) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · exact (congrArg (D.extend L C) C.one.symm).trans
      ((D.extend_rep L C 1 0).trans (by rw [D.forward_zero, C.one]))
  · intro z w
    rw [← C.cover z, ← C.cover w, C.plus, D.extend_rep, D.extend_rep,
      D.extend_rep, C.plus, D.forward_add]
  · intro z w
    rw [← C.cover z, ← C.cover w, C.prod, D.extend_rep, D.extend_rep,
      D.extend_rep, C.prod, D.forward_add, D.forward_add, D.forward_times,
      D.forward_times, D.forward_mul]
  · intro z w h
    exact (C.cover z).symm.trans (((D.respect L C _ _ _ _).mp h).trans (C.cover w))
  · intro z
    refine ⟨C.rep (C.head z) (D.backward L (C.tail z)), ?_⟩
    rw [D.extend_rep, D.forward_backward, C.cover]

end Model
end Shear

#print axioms Shear.Plus.na
#print axioms Shear.Plus.undo
#print axioms Shear.Plus.redo
#print axioms Shear.Plus.exch
#print axioms Shear.Plus.shuffle
#print axioms Shear.Model.tan
#print axioms Shear.Model.image_annihilates_prime
#print axioms Shear.Model.killed_by_p
#print axioms Shear.Model.pair_zero
#print axioms Shear.Model.mul_add
#print axioms Shear.Model.tan_add
#print axioms Shear.Model.step
#print axioms Shear.Model.forward
#print axioms Shear.Model.backward
#print axioms Shear.Model.step_add
#print axioms Shear.Model.step_deep
#print axioms Shear.Model.forward_add
#print axioms Shear.Model.forward_fix
#print axioms Shear.Model.forward_prime
#print axioms Shear.Model.step_product
#print axioms Shear.Model.step_square
#print axioms Shear.Model.forward_mul
#print axioms Shear.Model.tan_forward
#print axioms Shear.Model.tan_backward
#print axioms Shear.Model.backward_forward
#print axioms Shear.Model.forward_backward
#print axioms Shear.Model.automorphism
#print axioms Shear.Model.down
#print axioms Shear.Model.project_forward
#print axioms Shear.Model.down_injective
#print axioms Shear.Model.graph
#print axioms Shear.Model.reparametrize
#print axioms Shear.Model.diagonal_onto
#print axioms Shear.Model.translate
#print axioms Shear.Model.graph_transport
#print axioms Shear.times
#print axioms Shear.Model.forward_zero
#print axioms Shear.Model.forward_times
#print axioms Shear.Model.extend
#print axioms Shear.Model.respect
#print axioms Shear.Model.extend_rep
#print axioms Shear.Model.unital

import Std
/- Abstract algebraic core of the Approximate relation lifts lemma,
2701.00272v1. B is the ring of polynomials in the current labels, A the
actual algebra and S its special algebra. Ring and homomorphism data,
the exact kernel generators, regular t, and recovery identities are
explicit inputs. No topology, completeness, normality or geometry
is used. -/
namespace RelationLifts
structure RingData (V : Type) where
  zero : V
  add : V → V → V
  neg : V → V
  mul : V → V → V
  assoc : ∀ a b c, add (add a b) c = add a (add b c)
  comm : ∀ a b, add a b = add b a
  add_zero : ∀ a, add a zero = a
  add_neg : ∀ a, add a (neg a) = zero
  neg_add : ∀ a b, neg (add a b) = add (neg a) (neg b)
  mul_assoc : ∀ a b c, mul (mul a b) c = mul a (mul b c)
  mul_comm : ∀ a b, mul a b = mul b a
  mul_zero : ∀ a, mul a zero = zero
  mul_add : ∀ a b c, mul a (add b c) = add (mul a b) (mul a c)
  mul_neg : ∀ a b, mul a (neg b) = neg (mul a b)
namespace RingData
variable {V : Type} (R : RingData V)
theorem zero_add (a : V) : R.add R.zero a = a := by rw [R.comm, R.add_zero]
theorem zero_mul (a : V) : R.mul R.zero a = R.zero := by rw [R.mul_comm, R.mul_zero]
theorem shuffle (a b c d : V) :
    R.add (R.add a b) (R.add c d) = R.add (R.add a c) (R.add b d) := by
  rw [R.assoc a b, ← R.assoc b c d, R.comm b c, R.assoc c b, ← R.assoc a c]
theorem mul_swap (a b c : V) : R.mul a (R.mul b c) = R.mul b (R.mul a c) := by
  rw [← R.mul_assoc, R.mul_comm a b, R.mul_assoc]
def scale (t : V) : Nat → V → V
  | 0, a => a
  | n+1, a => R.mul t (scale t n a)
theorem scale_right (t x : V) (n : Nat) :
    R.scale t n (R.mul t x) = R.scale t (n+1) x := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change R.mul t (R.scale t n (R.mul t x)) = R.mul t (R.scale t (n+1) x)
    rw [ih]
theorem scale_zero (t : V) (n : Nat) : R.scale t n R.zero = R.zero := by
  induction n with
  | zero => rfl
  | succ n ih => change R.mul t (R.scale t n R.zero) = R.zero; rw [ih,R.mul_zero]
theorem scale_add (t a b : V) (n : Nat) :
    R.scale t n (R.add a b) = R.add (R.scale t n a) (R.scale t n b) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change R.mul t (R.scale t n (R.add a b)) = _
    rw [ih,R.mul_add]
    rfl
theorem scale_neg (t a : V) (n : Nat) :
    R.scale t n (R.neg a) = R.neg (R.scale t n a) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change R.mul t (R.scale t n (R.neg a)) = _
    rw [ih,R.mul_neg]
    rfl
theorem scale_mul (t a b : V) (n : Nat) :
    R.mul a (R.scale t n b) = R.scale t n (R.mul a b) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change R.mul a (R.mul t (R.scale t n b)) = R.mul t (R.scale t n (R.mul a b))
    rw [R.mul_swap a t,ih]
end RingData

structure HomData {V W : Type} (R : RingData V) (S : RingData W) where
  f : V → W
  zero : f R.zero = S.zero
  add : ∀ a b, f (R.add a b) = S.add (f a) (f b)
  neg : ∀ a, f (R.neg a) = S.neg (f a)
  mul : ∀ a b, f (R.mul a b) = S.mul (f a) (f b)

-- Polynomial syntax: every ordinary t-polynomial is a finite Horner word.
inductive Poly (B : Type) where
  | coeff : B → Poly B
  | add : Poly B → Poly B → Poly B
  | neg : Poly B → Poly B
  | smul : B → Poly B → Poly B
  | shift : Poly B → Poly B

namespace Poly
variable {B A : Type} (RB : RingData B) (RA : RingData A) (e : HomData RB RA) (t : A)
def head : Poly B → B
  | .coeff b => b
  | .add p q => RB.add (head p) (head q)
  | .neg p => RB.neg (head p)
  | .smul b p => RB.mul b (head p)
  | .shift _ => RB.zero
def tail : Poly B → Poly B
  | .coeff _ => .coeff RB.zero
  | .add p q => .add (tail p) (tail q)
  | .neg p => .neg (tail p)
  | .smul b p => .smul b (tail p)
  | .shift p => p
def eval : Poly B → A
  | .coeff b => e.f b
  | .add p q => RA.add (eval p) (eval q)
  | .neg p => RA.neg (eval p)
  | .smul b p => RA.mul (e.f b) (eval p)
  | .shift p => RA.mul t (eval p)
theorem split_eval (p : Poly B) :
    eval RB RA e t p = RA.add (e.f (head RB p)) (RA.mul t (eval RB RA e t (tail RB p))) := by
  induction p with
  | coeff b => simp only [eval,head,tail,e.zero,RA.mul_zero,RA.add_zero]
  | add p q hp hq =>
    simp only [eval,head,tail,e.add]
    rw [hp,hq,RA.mul_add]
    exact RA.shuffle _ _ _ _
  | neg p hp =>
    simp only [eval,head,tail,e.neg]
    rw [hp,RA.neg_add,RA.mul_neg]
  | smul b p hp =>
    simp only [eval,head,tail,e.mul]
    rw [hp,RA.mul_add,RA.mul_swap (e.f b) t]
  | shift p => simp only [eval,head,tail,e.zero,RA.zero_add]
def combination {I : Type} (P : I → Poly B) : List (B × I) → Poly B
  | [] => .coeff RB.zero
  | (b,i)::xs => .add (.smul b (P i)) (combination P xs)
def relationSum {I : Type} (M : I → B) : List (B × I) → B
  | [] => RB.zero
  | (b,i)::xs => RB.add (RB.mul b (M i)) (relationSum M xs)
theorem head_combination {I : Type} (M : I → B) (P : I → Poly B)
    (hP : ∀ i, head RB (P i) = M i) (xs : List (B × I)) :
    head RB (combination RB P xs) = relationSum RB M xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    rcases x with ⟨b,i⟩
    simp only [combination,head,relationSum,hP,ih]
end Poly

variable {B A S : Type} (RB : RingData B) (RA : RingData A) (RS : RingData S)
    (e : HomData RB RA) (red : HomData RA RS) (t : A)
theorem residue_head (ht : red.f t = RS.zero) (p : Poly B) :
    red.f (Poly.eval RB RA e t p) = red.f (e.f (Poly.head RB p)) := by
  rw [Poly.split_eval,red.add,red.mul,ht,RS.zero_mul,RS.add_zero]
theorem combination_high {I : Type} (P : I → Poly B) (L : Nat)
    (hP : ∀ i, ∃ err, Poly.eval RB RA e t (P i) = RA.scale t L err)
    (xs : List (B × I)) :
    ∃ err, Poly.eval RB RA e t (Poly.combination RB P xs) = RA.scale t L err := by
  induction xs with
  | nil =>
    exact ⟨RA.zero, by simp only [Poly.combination,Poly.eval,e.zero,RA.scale_zero]⟩
  | cons x xs ih =>
    rcases x with ⟨b,i⟩
    obtain ⟨u,hu⟩ := hP i
    obtain ⟨v,hv⟩ := ih
    refine ⟨RA.add (RA.mul (e.f b) u) v, ?_⟩
    simp only [Poly.combination,Poly.eval]
    rw [hu,hv,RA.scale_mul,RA.scale_add]

theorem weaken_high {v : A} {m L : Nat} (hle : m ≤ L)
    (h : ∃ err, v = RA.scale t L err) :
    ∃ err, v = RA.scale t m err := by
  induction L with
  | zero =>
    have hm : m = 0 := by omega
    simpa [hm] using h
  | succ L ih =>
    by_cases eq : m = L+1
    · simpa [eq] using h
    · apply ih (by omega)
      obtain ⟨err,he⟩ := h
      exact ⟨RA.mul t err, he.trans (RA.scale_right t err L).symm⟩

-- Exact removal of the common constant coefficient, not an assumed
-- elimination rule. Its polynomial witness is explicitly the tail difference.
theorem subtract_heads {p q : Poly B} (h : Poly.head RB p = Poly.head RB q) :
    RA.add (Poly.eval RB RA e t p) (RA.neg (Poly.eval RB RA e t q)) =
      RA.mul t (Poly.eval RB RA e t (.add (Poly.tail RB p) (.neg (Poly.tail RB q)))) := by
  rw [Poly.split_eval RB RA e t p,Poly.split_eval RB RA e t q,h,RA.neg_add,
      RA.shuffle, RA.add_neg, RA.zero_add]
  simp only [Poly.eval]
  rw [RA.mul_add, RA.mul_neg]

theorem recover_residue {I : Type} (M : I → B) (P : I → Poly B)
    (hhead : ∀ i, Poly.head RB (P i) = M i)
    (hker : ∀ b, red.f (e.f b) = RS.zero →
      ∃ xs : List (B × I), Poly.relationSum RB M xs = b)
    (ht : red.f t = RS.zero)
    (regular : Function.Injective (RA.mul t))
    (L : Nat)
    (hP : ∀ i, ∃ err, Poly.eval RB RA e t (P i) = RA.scale t (L+1) err)
    (a : A) (p : Poly B)
    (recovery : ∃ err, Poly.eval RB RA e t p =
      RA.add (RA.scale t L a) (RA.scale t (L+1) err)) :
    ∃ b : B, red.f (e.f b) = red.f a := by
  have go : ∀ n : Nat, n ≤ L → ∀ p : Poly B,
      (∃ err, Poly.eval RB RA e t p =
        RA.add (RA.scale t n a) (RA.scale t (n+1) err)) →
      ∃ b : B, red.f (e.f b) = red.f a := by
    intro n
    induction n with
    | zero =>
      intro _ p h
      obtain ⟨err,he⟩ := h
      refine ⟨Poly.head RB p, ?_⟩
      rw [← residue_head RB RA RS e red t ht p,he]
      change red.f (RA.add a (RA.mul t err)) = red.f a
      rw [red.add,red.mul,ht,RS.zero_mul,RS.add_zero]
    | succ n ih =>
      intro hn p h
      obtain ⟨err,he⟩ := h
      have hz : red.f (e.f (Poly.head RB p)) = RS.zero := by
        rw [← residue_head RB RA RS e red t ht p,he]
        change red.f (RA.add (RA.mul t (RA.scale t n a))
          (RA.mul t (RA.scale t (n+1) err))) = RS.zero
        rw [red.add,red.mul,red.mul,ht,RS.zero_mul,RS.zero_mul,RS.add_zero]
      obtain ⟨xs,hxs⟩ := hker _ hz
      let q := Poly.combination RB P xs
      have hh : Poly.head RB p = Poly.head RB q :=
        ((Poly.head_combination RB M P hhead xs).trans hxs).symm
      obtain ⟨u,hu⟩ := weaken_high RA t (show n+2 ≤ L+1 by omega)
        (combination_high RB RA e t P (L+1) hP xs)
      let p' := Poly.add (Poly.tail RB p) (Poly.neg (Poly.tail RB q))
      apply ih (by omega) p'
      refine ⟨RA.add err (RA.neg u), ?_⟩
      apply regular
      rw [← subtract_heads RB RA e t hh,he]
      have hq : Poly.eval RB RA e t q = RA.scale t (n+2) u := hu
      rw [hq]
      change RA.add (RA.add (RA.mul t (RA.scale t n a))
          (RA.mul t (RA.scale t (n+1) err)))
          (RA.neg (RA.mul t (RA.scale t (n+1) u))) = _
      rw [← RA.mul_neg, ← RA.mul_add, ← RA.mul_add,
          RA.assoc, ← RA.scale_neg, ← RA.scale_add]
  exact go L (Nat.le_refl L) p recovery

-- Special generation is expressed by actual finite ring words. Coefficients
-- already in the special image may be included without changing generation.
inductive Word (B J : Type) where
  | coeff : B → Word B J
  | gen : J → Word B J
  | add : Word B J → Word B J → Word B J
  | neg : Word B J → Word B J
  | mul : Word B J → Word B J → Word B J

def Word.eval {J : Type} (g : J → A) : Word B J → S
  | .coeff b => red.f (e.f b)
  | .gen i => red.f (g i)
  | .add w v => RS.add (Word.eval g w) (Word.eval g v)
  | .neg w => RS.neg (Word.eval g w)
  | .mul w v => RS.mul (Word.eval g w) (Word.eval g v)

theorem word_in_image {J : Type} (g : J → A)
    (hg : ∀ i, ∃ b, red.f (e.f b) = red.f (g i)) (w : Word B J) :
    ∃ b, red.f (e.f b) = Word.eval RB RA RS e red g w := by
  induction w with
  | coeff b => exact ⟨b,rfl⟩
  | gen i => exact hg i
  | add w v hw hv =>
      obtain ⟨b,hb⟩ := hw
      obtain ⟨c,hc⟩ := hv
      exact ⟨RB.add b c, by rw [e.add,red.add,hb,hc]; rfl⟩
  | neg w hw =>
      obtain ⟨b,hb⟩ := hw
      exact ⟨RB.neg b, by rw [e.neg,red.neg,hb]; rfl⟩
  | mul w v hw hv =>
      obtain ⟨b,hb⟩ := hw
      obtain ⟨c,hc⟩ := hv
      exact ⟨RB.mul b c, by rw [e.mul,red.mul,hb,hc]; rfl⟩

/-- Full approximate-lift conclusion: the entire special algebra is the
    image of the current label coefficient ring. Actual recoveries are
    specialized from the more general modulo-error recovery lemma. -/
theorem approximate_relation_lifts {I J : Type} (M : I → B) (P : I → Poly B)
    (hhead : ∀ i, Poly.head RB (P i) = M i)
    (hker : ∀ b, red.f (e.f b) = RS.zero →
      ∃ xs : List (B × I), Poly.relationSum RB M xs = b)
    (ht : red.f t = RS.zero)
    (regular : Function.Injective (RA.mul t))
    (L : Nat)
    (hP : ∀ i, ∃ err, Poly.eval RB RA e t (P i) = RA.scale t (L+1) err)
    (g : J → A) (recover : J → Poly B)
    (actual : ∀ i, Poly.eval RB RA e t (recover i) = RA.scale t L (g i))
    (generates : ∀ s : S, ∃ w : Word B J, Word.eval RB RA RS e red g w = s) :
    Function.Surjective (fun b => red.f (e.f b)) := by
  have hg : ∀ i, ∃ b, red.f (e.f b) = red.f (g i) := by
    intro i
    apply recover_residue RB RA RS e red t M P hhead hker ht regular L hP (g i) (recover i)
    exact ⟨RA.zero, by rw [actual,RA.scale_zero,RA.add_zero]⟩
  intro s
  obtain ⟨w,hw⟩ := generates s
  obtain ⟨b,hb⟩ := word_in_image RB RA RS e red g hg w
  exact ⟨b,hb.trans hw⟩

-- Separate arithmetic component of the paper's finite tower termination.
-- Field-theoretic construction of a strict step remains an explicit input.
theorem bounded_degree_termination (D : Nat) (degree : Nat → Nat)
    (positive : 0 < degree 0) (bounded : ∀ j, degree j ≤ D)
    (step : ∀ j, degree j < D → degree j < degree (j+1)) :
    ∃ j, j ≤ D ∧ degree j = D := by
  classical
  by_cases h : ∃ j, j ≤ D ∧ degree j = D
  · exact h
  · have lower : ∀ j, j ≤ D → j+1 ≤ degree j := by
      intro j
      induction j with
      | zero => intro _; omega
      | succ j ih =>
          intro hj
          have hle : j ≤ D := by omega
          have hne : degree j ≠ D := fun hh => h ⟨j,hle,hh⟩
          have hlt : degree j < D := by have hb := bounded j; omega
          have hstep := step j hlt
          have hl := ih hle
          omega
    have hl := lower D (Nat.le_refl D)
    have hb := bounded D
    omega

#print axioms subtract_heads
#print axioms recover_residue
#print axioms word_in_image
#print axioms approximate_relation_lifts
#print axioms bounded_degree_termination
end RelationLifts

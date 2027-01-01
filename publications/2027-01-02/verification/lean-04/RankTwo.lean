import Std

/-!
Algebraic core of Hexagon 2612.13379v1, "A rank-two obstruction
to realizing coarse extensions with completed regular coefficients",
main.tex.

* Explicit finite-regular crossed-map and 2-cocycle identities (lines
  155--191 and 314--320). The identities do not require finiteness.
* The rank-two correction on a plane (lines 262--284):
  a diagonal-supported scalar function, additive along every line,
  its nonzero coboundary, symmetry, associativity, and unchanged powers.
* The integer-power cancellation at the end (lines 403--413).

Std has no full Mathlib ring/group hierarchy; ordinary operation laws
are expressed in records. Topological inverse limits, the realization
and descent of coarse objects, and the existence of actual commutator
extensions are not formalized.
-/
namespace RankTwo

structure AddGroupData (A : Type) where
  zero : A
  add : A → A → A
  neg : A → A
  assoc : ∀ a b c, add (add a b) c = add a (add b c)
  comm : ∀ a b, add a b = add b a
  add_zero : ∀ a, add a zero = a
  add_neg : ∀ a, add a (neg a) = zero

namespace AddGroupData
variable {A : Type} (R : AddGroupData A)

theorem zero_add (a : A) : R.add R.zero a = a := by rw [R.comm,R.add_zero]
theorem neg_add_self (a : A) : R.add (R.neg a) a = R.zero := by rw [R.comm,R.add_neg]
theorem cancel_left {a b c : A} (h : R.add a b = R.add a c) : b = c := by
  have hh := congrArg (fun z => R.add (R.neg a) z) h
  change R.add (R.neg a) (R.add a b) = R.add (R.neg a) (R.add a c) at hh
  simp only [← R.assoc,R.neg_add_self,R.zero_add] at hh
  exact hh

theorem cancel_right {a b c : A} (h : R.add a c = R.add b c) : a = b :=
  R.cancel_left (by rw [R.comm c a,R.comm c b]; exact h)

def sub (a b : A) : A := R.add a (R.neg b)

theorem sub_add (a b : A) : R.add (R.sub a b) b = a := by
  unfold sub
  rw [R.assoc,R.neg_add_self,R.add_zero]

theorem sub_self (a : A) : R.sub a a = R.zero := R.add_neg a

theorem add_sub (a b : A) : R.sub (R.add a b) b = a := by
  unfold sub
  rw [R.assoc,R.add_neg,R.add_zero]

theorem sub_unique {a b c : A} (h : R.add a b = c) : a = R.sub c b :=
  R.cancel_right (by rw [h,R.sub_add])

theorem sub_zero (a : A) : R.sub a R.zero = a :=
  R.cancel_right (by rw [R.sub_add,R.add_zero])

theorem neg_zero : R.neg R.zero = R.zero := by
  have hh := R.add_neg R.zero
  rwa [R.zero_add] at hh

theorem add_swap (a b c : A) : R.add a (R.add b c) = R.add b (R.add a c) := by
  rw [← R.assoc,R.comm a b,R.assoc]

theorem shuffle (a b c d : A) :
    R.add (R.add a b) (R.add c d) = R.add (R.add a c) (R.add b d) := by
  rw [R.assoc a b,← R.assoc b c d,R.comm b c,R.assoc c b,← R.assoc a c]

theorem sub_eq_zero_iff (a b : A) : R.sub a b = R.zero ↔ a = b := by
  constructor
  · intro h
    have hh := congrArg (fun z => R.add z b) h
    change R.add (R.sub a b) b = R.add R.zero b at hh
    rwa [R.sub_add,R.zero_add] at hh
  · intro h
    rw [h,R.sub_self]

theorem cocycle_of_function {V : Type} (G : AddGroupData V) (u : V → A)
    (v w z : V) :
    R.add (R.sub (R.add (u v) (u w)) (u (G.add v w)))
      (R.sub (R.add (u (G.add v w)) (u z)) (u (G.add (G.add v w) z))) =
    R.add (R.sub (R.add (u w) (u z)) (u (G.add w z)))
      (R.sub (R.add (u v) (u (G.add w z))) (u (G.add v (G.add w z)))) := by
  rw [G.assoc]
  unfold sub
  rw [R.assoc (R.add (u v) (u w)) (R.neg (u (G.add v w))),
      ← R.assoc (R.neg (u (G.add v w))) (R.add (u (G.add v w)) (u z)),
      ← R.assoc (R.neg (u (G.add v w))) (u (G.add v w)),
      R.neg_add_self,R.zero_add,R.assoc]
  -- The remaining side cancels the u(w+z) terms.
  rw [R.assoc (R.add (u w) (u z)) (R.neg (u (G.add w z))),
      ← R.assoc (R.neg (u (G.add w z))) (R.add (u v) (u (G.add w z))),
      R.add_swap (R.neg (u (G.add w z))) (u v) (u (G.add w z)),
      R.neg_add_self,R.add_zero,R.assoc]
  rw [R.add_swap (u v) (u w),R.add_swap (u v) (u z)]

end AddGroupData

section Regular
variable {G M : Type} (A : AddGroupData G) (R : AddGroupData M)

-- The regular action translates the coordinate t by -v.
def Crossed (c : G → G → M) : Prop :=
  ∀ v w t, c (A.add v w) t = R.add (c v t) (c w (A.sub t v))

def crossedPrimitive (c : G → G → M) (t : G) : M := c t t

theorem regular_crossed_coboundary (c : G → G → M) (hc : Crossed A R c)
    (q t : G) :
    c q t = R.sub (crossedPrimitive c t) (crossedPrimitive c (A.sub t q)) := by
  have h := hc q (A.sub t q) t
  rw [A.comm q (A.sub t q),A.sub_add] at h
  exact R.sub_unique h.symm

def Cocycle (f : G → G → G → M) : Prop :=
  ∀ v w z t,
    R.add (f v w t) (f (A.add v w) z t) =
    R.add (f w z (A.sub t v)) (f v (A.add w z) t)

def twoPrimitive (f : G → G → G → M) (v t : G) : M := f v (A.sub t v) t

theorem regular_two_coboundary (f : G → G → G → M) (hf : Cocycle A R f)
    (v w t : G) :
    f v w t = R.sub
      (R.add (twoPrimitive A f v t) (twoPrimitive A f w (A.sub t v)))
      (twoPrimitive A f (A.add v w) t) := by
  have h := hf v w (A.sub t (A.add v w)) t
  have he : A.sub t (A.add v w) = A.sub (A.sub t v) w := by
    apply A.cancel_right (c := A.add v w)
    rw [A.sub_add,A.comm v w,← A.assoc,A.sub_add,A.sub_add]
  have hw : A.add w (A.sub t (A.add v w)) = A.sub t v := by
    rw [he,A.comm w,A.sub_add]
  rw [hw,he] at h
  unfold twoPrimitive
  apply R.sub_unique
  rw [he,R.comm (f v (A.sub t v) t)]
  exact h
end Regular

-- The ring laws needed by the diagonal-supported plane function.
-- In particular multiplication by a nonzero scalar is left cancellative.
structure FieldData (K : Type) extends AddGroupData K where
  one : K
  one_ne_zero : one ≠ zero
  mul : K → K → K
  mul_zero : ∀ a, mul a zero = zero
  mul_one : ∀ a, mul a one = a
  mul_comm : ∀ a b, mul a b = mul b a
  right_distrib : ∀ a b c, mul (add a b) c = add (mul a c) (mul b c)
  nonzero_cancel : ∀ a b c, a ≠ zero → mul a b = mul a c → b = c

namespace Plane
variable {K : Type} (F : FieldData K)

def plus (x y : K × K) : K × K := (F.add x.1 y.1,F.add x.2 y.2)
def scale (a : K) (v : K × K) : K × K := (F.mul a v.1,F.mul a v.2)

def planeGroup : AddGroupData (K × K) where
  zero := (F.zero,F.zero)
  add := plus F
  neg := fun v => (F.neg v.1,F.neg v.2)
  assoc := by intro a b c; simp [plus,F.assoc]
  comm := by intro a b; simp [plus,F.comm]
  add_zero := by intro a; simp [plus,F.add_zero]
  add_neg := by intro a; simp [plus,F.add_neg]

-- u(iz)=i for z=(1,1), zero elsewhere.
def u [DecidableEq K] (v : K × K) : K := if v.1=v.2 then v.1 else F.zero

def correction [DecidableEq K] (v w : K × K) : K :=
  F.toAddGroupData.sub (F.add (u F v) (u F w)) (u F (plus F v w))

theorem scale_distrib (a b : K) (v : K × K) :
    plus F (scale F a v) (scale F b v) = scale F (F.add a b) v := by
  simp [plus,scale,F.right_distrib]

theorem u_diagonal [DecidableEq K] (a : K) : u F (a,a) = a := by simp [u]

theorem off_diagonal_scaled_zero [DecidableEq K] (v : K × K)
    (h : v.1 ≠ v.2) (a : K) : u F (scale F a v) = F.zero := by
  by_cases ha : a=F.zero
  · subst a
    simp [u,scale,F.mul_comm F.zero,F.mul_zero]
  · have hh : F.mul a v.1 ≠ F.mul a v.2 :=
      fun h' => h (F.nonzero_cancel a _ _ ha h')
    simp [u,scale,hh]

theorem u_on_line_additive [DecidableEq K] (v : K × K) (a b : K) :
    u F (plus F (scale F a v) (scale F b v)) =
      F.add (u F (scale F a v)) (u F (scale F b v)) := by
  rw [scale_distrib]
  by_cases h : v.1=v.2
  · simp [u,scale,h,F.right_distrib]
  · rw [off_diagonal_scaled_zero F v h,off_diagonal_scaled_zero F v h,
      off_diagonal_scaled_zero F v h,F.add_zero]

theorem correction_zero_on_line [DecidableEq K] (v : K × K) (a b : K) :
    correction F (scale F a v) (scale F b v) = F.zero := by
  unfold correction
  rw [u_on_line_additive,F.toAddGroupData.sub_self]

theorem correction_normalized [DecidableEq K] (v : K × K) :
    correction F (F.zero,F.zero) v = F.zero := by
  unfold correction
  have hz : plus F (F.zero,F.zero) v = v := (planeGroup F).zero_add v
  rw [hz,u_diagonal,F.toAddGroupData.zero_add,F.toAddGroupData.sub_self]

theorem correction_symmetric [DecidableEq K] (v w : K × K) :
    correction F v w = correction F w v := by
  unfold correction
  rw [F.comm (u F v) (u F w)]
  have h : plus F v w = plus F w v := (planeGroup F).comm v w
  rw [h]

theorem correction_cocycle [DecidableEq K] (v w z : K × K) :
    F.add (correction F v w) (correction F (plus F v w) z) =
    F.add (correction F w z) (correction F v (plus F w z)) :=
  F.toAddGroupData.cocycle_of_function (planeGroup F) (u F) v w z

def ex : K × K := (F.one,F.zero)
def ey : K × K := (F.zero,F.one)

theorem correction_basis [DecidableEq K] :
    correction F (ex F) (ey F) = F.neg F.one := by
  have hne := F.one_ne_zero
  have hne' := Ne.symm hne
  simp [correction, ex, ey, u, plus, AddGroupData.sub, hne,hne',
    F.add_zero,F.toAddGroupData.zero_add]

theorem correction_nonzero [DecidableEq K] :
    correction F (ex F) (ey F) ≠ F.zero := by
  rw [correction_basis]
  intro h
  have hh := F.add_neg F.one
  rw [h,F.add_zero] at hh
  exact F.one_ne_zero hh

-- Actual modification of the central product, with a scalar coefficient
-- (nontrivial additive homomorphisms transport the correction to M).
def law [DecidableEq K] (a b : K × (K × K)) : K × (K × K) :=
  (F.add (F.add a.1 b.1) (correction F a.2 b.2), plus F a.2 b.2)

theorem law_assoc [DecidableEq K] (a b c : K × (K × K)) :
    law F (law F a b) c = law F a (law F b c) := by
  apply Prod.ext
  · change F.add (F.add (F.add (F.add a.1 b.1) (correction F a.2 b.2)) c.1)
        (correction F (plus F a.2 b.2) c.2) =
      F.add (F.add a.1 (F.add (F.add b.1 c.1) (correction F b.2 c.2)))
        (correction F a.2 (plus F b.2 c.2))
    rw [F.assoc (F.add a.1 b.1) (correction F a.2 b.2),
      F.comm (correction F a.2 b.2) c.1, F.assoc,
      F.assoc c.1 (correction F a.2 b.2) (correction F (plus F a.2 b.2) c.2),
      correction_cocycle]
    simp only [F.assoc]
  · exact (planeGroup F).assoc a.2 b.2 c.2

theorem law_comm [DecidableEq K] (a b : K × (K × K)) :
    law F a b = law F b a := by
  apply Prod.ext
  · simp only [law, F.comm a.1 b.1, correction_symmetric F a.2 b.2]
  · exact (planeGroup F).comm a.2 b.2

theorem law_unchanged_on_line [DecidableEq K] (a b r s : K) (v : K × K) :
    law F (a,scale F r v) (b,scale F s v) =
      (F.add a b, scale F (F.add r s) v) := by
  simp [law,correction_zero_on_line,scale_distrib,F.add_zero]

end Plane

section PowerRigidity
variable {M : Type} (A : AddGroupData M)

-- Natural additive multiplication; iterate this p-multiplication.
def nsmul : Nat → M → M
  | 0, _ => A.zero
  | n+1, a => A.add a (nsmul n a)

def iter (f : M → M) : Nat → M → M
  | 0, a => a
  | n+1, a => f (iter f n a)

theorem iter_add (f : M → M) (n m : Nat) (a : M) :
    iter f (n+m) a = iter f n (iter f m a) := by
  induction n with
  | zero => simp [iter]
  | succ n ih =>
    rw [Nat.succ_add]
    change f (iter f (n+m) a) = f (iter f n (iter f m a))
    rw [ih]

theorem iter_injective (f : M → M) (h : Function.Injective f) (n : Nat) :
    Function.Injective (iter f n) := by
  induction n with
  | zero => intro a b he; exact he
  | succ n ih =>
    intro a b he
    exact ih (h he)

-- The equation p^n b = p^(2n) c implies b = p^n c, using no division.
theorem cancel_power (p n : Nat) (pFree : Function.Injective (nsmul A p))
    (b c : M)
    (h : iter (nsmul A p) n b = iter (nsmul A p) (n+n) c) :
    b = iter (nsmul A p) n c := by
  apply iter_injective _ pFree n
  rw [← iter_add]
  exact h

-- This encodes residual finite p-quotients by their separating maps and
-- their bounded p-power exponent; no compactness or topology is assumed.
theorem separated_defect_zero {J : Type} {Q : J → Type}
    (p : Nat) (pFree : Function.Injective (nsmul A p))
    (proj : ∀ j, M → Q j)
    (separate : ∀ b, (∀ j, proj j b = proj j A.zero) → b = A.zero)
    (kill : ∀ j, ∃ n, ∀ c, proj j (iter (nsmul A p) n c) = proj j A.zero)
    (b : M) (defect : ∀ n : Nat, 0 < n → ∃ c, iter (nsmul A p) n b =
      iter (nsmul A p) (n+n) c) : b = A.zero := by
  apply separate
  intro j
  obtain ⟨n,hn⟩ := kill j
  obtain ⟨c,hc⟩ := defect (n+1) (by omega)
  rw [cancel_power A p (n+1) pFree b c hc, iter_add]
  exact hn (iter (nsmul A p) 1 c)

end PowerRigidity

namespace Plane
variable {K : Type} (F : FieldData K) [DecidableEq K]

def powerLaw (x : K × (K × K)) : Nat → K × (K × K)
  | 0 => (F.zero,(F.zero,F.zero))
  | n+1 => law F x (powerLaw x n)

theorem power_on_line (a r : K) (v : K × K) (n : Nat) :
    powerLaw F (a,scale F r v) n =
      (nsmul F.toAddGroupData n a, scale F (nsmul F.toAddGroupData n r) v) := by
  induction n with
  | zero =>
    simp [powerLaw,nsmul,scale,F.mul_comm F.zero,F.mul_zero]
  | succ n ih =>
    simp only [powerLaw,ih,law_unchanged_on_line,nsmul]

-- Pushing the scalar correction to an additive coefficient group via
-- a homomorphism taking 1 to a nonzero class preserves nontriviality.
theorem coefficient_correction_nonzero {M : Type} (R : AddGroupData M) (j : K → M)
    (hzero : j F.zero = R.zero)
    (hadd : ∀ a b, j (F.add a b) = R.add (j a) (j b))
    (hn : j F.one ≠ R.zero) :
    j (correction F (ex F) (ey F)) ≠ R.zero := by
  rw [correction_basis]
  intro h
  have he : j (F.add F.one (F.neg F.one)) = j F.zero := congrArg j (F.add_neg F.one)
  rw [hadd,h,hzero,R.add_zero] at he
  exact hn he

end Plane

#print axioms regular_crossed_coboundary
#print axioms regular_two_coboundary
#print axioms Plane.u_on_line_additive
#print axioms Plane.correction_zero_on_line
#print axioms Plane.correction_cocycle
#print axioms Plane.correction_nonzero
#print axioms Plane.law_assoc
#print axioms Plane.law_unchanged_on_line
#print axioms cancel_power
#print axioms separated_defect_zero
#print axioms Plane.power_on_line
#print axioms Plane.coefficient_correction_nonzero
end RankTwo

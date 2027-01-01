import Std

/-!
Two strictly positive coefficients in a rational two-direction cone can be
chosen affine-linearly on any finite family of witnesses, with at most one
constant coordinate in the lift. The quotient-rank case distinction and the
existence of linear coordinate readouts for independent directions are explicit
linear-algebra inputs; the affine selection and preservation are proved below.

The geometric construction of the cone and its unit relations is not formalized.
-/

namespace ConeCost

structure Rule where
  leftSlope : Rat
  leftConstant : Rat
  rightSlope : Rat
  rightConstant : Rat

def Rule.left (R : Rule) (t : Rat) : Rat := R.leftSlope * t + R.leftConstant
def Rule.right (R : Rule) (t : Rat) : Rat := R.rightSlope * t + R.rightConstant

/-- A finite list of positive second coefficients has a strict positive
common upper bound. This is an existence argument, not a bound assumed on
the original witnesses. -/
theorem finite_bound (ps : List (Rat × Rat))
    (hp : ∀ p ∈ ps, 0 < p.2) :
    ∃ B : Rat, 0 < B ∧ ∀ p ∈ ps, p.2 < B := by
  induction ps with
  | nil => exact ⟨1, by decide, by simp⟩
  | cons p ps ih =>
      obtain ⟨B, hB, hps⟩ := ih (fun y hy => hp y (List.mem_cons_of_mem _ hy))
      have hp' := hp p (by simp)
      refine ⟨B + p.2, by grind, ?_⟩
      intro y hy
      rcases List.mem_cons.mp hy with rfl | hy
      · grind
      · have h := hps y hy
        grind

/-- Normalized rank-one relation: the nonzero first generator has coordinate
one and the second generator has coordinate c. One common affine rule gives
positive coefficients for every supplied witness and solves the relation on
ALL scalar inputs. For c >= 0 the rule is even homogeneous. -/
theorem rank_one_rule (c : Rat) (ps : List (Rat × Rat))
    (hp : ∀ p ∈ ps, 0 < p.1 ∧ 0 < p.2) :
    ∃ R : Rule, (∀ t, R.left t + c * R.right t = t) ∧
      (∀ p ∈ ps, 0 < R.left (p.1 + c*p.2) ∧ 0 < R.right (p.1 + c*p.2)) ∧
      (0 ≤ c → R.leftConstant = 0 ∧ R.rightConstant = 0) := by
  by_cases hc : 0 ≤ c
  · have hden : 0 < 1 + c := by grind
    have hcoef : 0 < (1+c)⁻¹ := Rat.inv_pos.mpr hden
    have hprod : (1+c) * (1+c)⁻¹ = 1 :=
      Rat.mul_inv_cancel _ (Rat.ne_of_gt hden)
    refine ⟨⟨(1+c)⁻¹, 0, (1+c)⁻¹, 0⟩, ?_, ?_, fun _ => ⟨rfl,rfl⟩⟩
    · intro t
      simp only [Rule.left, Rule.right, Rat.add_zero]
      calc
        (1+c)⁻¹*t + c*((1+c)⁻¹*t) = ((1+c)*(1+c)⁻¹)*t := by grind
        _ = t := by rw [hprod, Rat.one_mul]
    · intro p hmem
      obtain ⟨ha, hb⟩ := hp p hmem
      have hcb : 0 ≤ c*p.2 := Rat.mul_nonneg hc (Rat.le_of_lt hb)
      have ht : 0 < p.1 + c*p.2 := by grind
      have hpos := Rat.mul_pos hcoef ht
      simpa only [Rule.left, Rule.right, Rat.add_zero] using And.intro hpos hpos
  · have hc' : c < 0 := Rat.not_le.mp hc
    obtain ⟨B, hB, hbound⟩ := finite_bound ps (fun p hm => (hp p hm).2)
    refine ⟨⟨1, -(c*B), 0, B⟩, ?_, ?_, fun h => False.elim (hc h)⟩
    · intro t
      simp only [Rule.left, Rule.right, Rat.one_mul, Rat.zero_mul, Rat.zero_add]
      grind
    · intro p hm
      obtain ⟨ha, _⟩ := hp p hm
      have hdiff : 0 < B-p.2 := (Rat.lt_iff_sub_pos _ _).mp (hbound p hm)
      have hneg : 0 < -c := by simpa using Rat.neg_lt_neg hc'
      have hprod := Rat.mul_pos hneg hdiff
      have hpos : 0 < p.1 + (-c)*(B-p.2) := by grind
      constructor
      · have he : p.1+c*p.2 + -(c*B) = p.1 + (-c)*(B-p.2) := by grind
        simpa only [Rule.left, Rat.one_mul, he] using hpos
      · simpa only [Rule.right, Rat.zero_mul, Rat.zero_add] using hB

abbrev Vec (n : Nat) := Fin n → Rat

structure Form (n : Nat) where
  eval : Vec n → Rat
  add : ∀ x y, eval (fun j => x j + y j) = eval x + eval y
  smul : ∀ (a : Rat) x, eval (fun j => a * x j) = a * eval x

def Form.zero (n : Nat) : Form n where
  eval := fun _ => 0
  add := by intros; simp [Rat.add_zero]
  smul := by intros; simp

def Form.scale {n : Nat} (a : Rat) (F : Form n) : Form n where
  eval x := a * F.eval x
  add := by intro x y; rw [F.add, Rat.mul_add]
  smul := by intro b x; rw [F.smul]; grind

structure AffineForm (n : Nat) where
  linear : Form n
  constant : Rat

def AffineForm.eval {n : Nat} (F : AffineForm n) (x : Vec n) : Rat :=
  F.linear.eval x + F.constant

def AffineForm.ofRuleLeft {n : Nat} (R : Rule) (F : Form n) : AffineForm n :=
  ⟨F.scale R.leftSlope, R.leftConstant⟩

def AffineForm.ofRuleRight {n : Nat} (R : Rule) (F : Form n) : AffineForm n :=
  ⟨F.scale R.rightSlope, R.rightConstant⟩

/-- Readout data from the quotient by the local subspace. Rank one is
normalized after swapping generators if needed; rank two uses independent
linear coordinate readouts. Rank zero has no readout condition. -/
inductive RankModel (n : Nat)
  | zero : RankModel n
  | one (c : Rat) (F : Form n) : RankModel n
  | two (F G : Form n) : RankModel n

def RankModel.matches {n : Nat} : RankModel n → Vec n → Rat → Rat → Prop
  | .zero, _, _, _ => True
  | .one c F, x, a, b => a+c*b=F.eval x
  | .two F G, x, a, b => a=F.eval x ∧ b=G.eval x

abbrev Sample (n : Nat) := Vec n × (Rat × Rat)

/-- The old coefficients just certify each actual input is feasible. The
result replaces all of them simultaneously by one pair of affine-linear
functions, preserving the same quotient equation. -/
theorem affine_selection {n : Nat} (M : RankModel n) (xs : List (Sample n))
    (h : ∀ p ∈ xs, 0 < p.2.1 ∧ 0 < p.2.2 ∧ M.matches p.1 p.2.1 p.2.2) :
    ∃ A B : AffineForm n, ∀ p ∈ xs,
      0 < A.eval p.1 ∧ 0 < B.eval p.1 ∧ M.matches p.1 (A.eval p.1) (B.eval p.1) := by
  cases M with
  | zero =>
      refine ⟨⟨Form.zero n, 1⟩, ⟨Form.zero n, 1⟩, ?_⟩
      intro p _
      simp [AffineForm.eval, Form.zero, Rat.zero_add, RankModel.matches]
      decide
  | one c F =>
      obtain ⟨R, hR, hp, _⟩ := rank_one_rule c (xs.map Prod.snd) (by
        intro p hm
        obtain ⟨s, hs, rfl⟩ := List.mem_map.mp hm
        exact ⟨(h s hs).1, (h s hs).2.1⟩)
      refine ⟨AffineForm.ofRuleLeft R F, AffineForm.ofRuleRight R F, ?_⟩
      intro s hs
      have he : s.2.1+c*s.2.2=F.eval s.1 := (h s hs).2.2
      have hpos := hp s.2 (List.mem_map.mpr ⟨s, hs, rfl⟩)
      rw [he] at hpos
      change 0 < R.left (F.eval s.1) ∧ 0 < R.right (F.eval s.1) ∧
        R.left (F.eval s.1) + c * R.right (F.eval s.1) = F.eval s.1
      exact ⟨hpos.1, hpos.2, hR _⟩
  | two F G =>
      refine ⟨⟨F, 0⟩, ⟨G, 0⟩, ?_⟩
      intro s hs
      obtain ⟨ha,hb,he,hf⟩ := h s hs
      simp only [AffineForm.eval, Rat.add_zero, RankModel.matches]
      exact ⟨he ▸ ha, hf ▸ hb, by simp⟩

/-- Finite linear combination, used to verify that an affine map sends the
span of a finite generating family into the span of its linear images plus
a single fixed vector. -/
def combination {n : Nat} : List (Rat × Vec n) → Vec n
  | [] => fun _ => 0
  | (a,v) :: vs => fun j => a * v j + combination vs j

structure LinearMap (n m : Nat) where
  eval : Vec n → Vec m
  add : ∀ x y, eval (fun j => x j + y j) = fun j => eval x j + eval y j
  smul : ∀ (a : Rat) x, eval (fun j => a * x j) = fun j => a * eval x j

theorem LinearMap.zero {n m : Nat} (L : LinearMap n m) :
    L.eval (fun _ => 0) = (fun _ => 0) := by
  have h := L.smul 0 (fun _ => 0)
  simpa using h

theorem LinearMap.combination {n m : Nat} (L : LinearMap n m)
    (xs : List (Rat × Vec n)) :
    L.eval (ConeCost.combination xs) =
      ConeCost.combination (xs.map (fun p => (p.1, L.eval p.2))) := by
  induction xs with
  | nil => exact L.zero
  | cons p xs ih =>
      cases p with
      | mk a v =>
          simp only [ConeCost.combination, List.map_cons]
          rw [L.add, L.smul, ih]

structure AffineMap (n m : Nat) where
  linear : LinearMap n m
  constant : Vec m

def AffineMap.eval {n m : Nat} (A : AffineMap n m) (x : Vec n) : Vec m :=
  fun j => A.linear.eval x j + A.constant j

/-- A concrete linear combination of original generators becomes a linear
combination of their linear images plus exactly one fixed correction. Thus
dimension <= d+1 follows from the standard spanning-set dimension bound,
which is an external vector-space theorem, not a formalized dimension API. -/
theorem affine_span_bound {n m : Nat} (A : AffineMap n m)
    (xs : List (Rat × Vec n)) :
    A.eval (combination xs) =
      combination ((1,A.constant) :: xs.map (fun p => (p.1,A.linear.eval p.2))) := by
  funext j
  simp only [AffineMap.eval, combination, Rat.one_mul]
  rw [A.linear.combination, Rat.add_comm]


theorem LinearMap.sub {n m : Nat} (L : LinearMap n m) (x y : Vec n) :
    L.eval (fun j => x j - y j) = fun j => L.eval x j - L.eval y j := by
  have he : (fun j => x j - y j) = (fun j => x j + (-1)*y j) := by
    funext j
    grind
  rw [he, L.add, L.smul]
  funext j
  grind

/-- Given linear lifts of the residual local subspace (extended linearly to
the ambient space), the actual witness is the sum of its lifted residual and
the two branch contributions. -/
def residual {n : Nat} (x v w : Vec n) (a b : Rat) : Vec n :=
  fun j => (x j - a*v j) - b*w j

def rawLift {n m : Nat} (P : LinearMap n m) (phi : LinearMap m n)
    (d e : Vec m) (x : Vec n) (a b : Rat) : Vec m :=
  fun j => (a*d j+b*e j) +
    P.eval (residual x (phi.eval d) (phi.eval e) a b) j

def affineLift {n m : Nat} (P : LinearMap n m) (phi : LinearMap m n)
    (d e : Vec m) (A B : AffineForm n) : AffineMap n m :=
  let d' : Vec m := fun j => d j - P.eval (phi.eval d) j
  let e' : Vec m := fun j => e j - P.eval (phi.eval e) j
  { linear :=
      { eval := fun x j => P.eval x j + A.linear.eval x*d' j + B.linear.eval x*e' j
        add := by
          intro x y
          rw [P.add, A.linear.add, B.linear.add]
          funext j
          grind
        smul := by
          intro a x
          rw [P.smul, A.linear.smul, B.linear.smul]
          funext j
          grind }
    constant := fun j => A.constant*d' j + B.constant*e' j }

theorem affineLift_eq_rawLift {n m : Nat} (P : LinearMap n m) (phi : LinearMap m n)
    (d e : Vec m) (A B : AffineForm n) (x : Vec n) :
    (affineLift P phi d e A B).eval x =
      rawLift P phi d e x (A.eval x) (B.eval x) := by
  unfold rawLift residual
  rw [P.sub, P.sub, P.smul, P.smul]
  funext j
  simp only [affineLift, AffineMap.eval, AffineForm.eval]
  grind

theorem rawLift_projects {n m : Nat} (P : LinearMap n m) (phi : LinearMap m n)
    (d e : Vec m) (x : Vec n) (a b : Rat)
    (h : phi.eval (P.eval (residual x (phi.eval d) (phi.eval e) a b)) =
      residual x (phi.eval d) (phi.eval e) a b) :
    phi.eval (rawLift P phi d e x a b) = x := by
  unfold rawLift
  rw [phi.add, phi.add, phi.smul, phi.smul, h]
  funext j
  simp only [residual]
  grind

/-- Complete affine-lift step. The quotient coordinate model is assumed to
detect membership in the local subspace; a linear lift on that subspace is
extended linearly to the ambient space. Both are usual external linear-algebra
inputs. From them, the selected affine lift is an actual branch-positive
representative and projects to the intended witness. -/
theorem selected_lift {n m : Nat} (M : RankModel n)
    (xs : List (Sample n))
    (h : ∀ p ∈ xs, 0 < p.2.1 ∧ 0 < p.2.2 ∧ M.matches p.1 p.2.1 p.2.2)
    (L : Vec n → Prop) (P : LinearMap n m) (phi : LinearMap m n)
    (d e : Vec m)
    (detect : ∀ x a b, M.matches x a b →
      L (residual x (phi.eval d) (phi.eval e) a b))
    (liftSection : ∀ x, L x → phi.eval (P.eval x) = x) :
    ∃ A B : AffineForm n, ∃ Y : AffineMap n m, ∀ p ∈ xs,
      0 < A.eval p.1 ∧ 0 < B.eval p.1 ∧
      L (residual p.1 (phi.eval d) (phi.eval e) (A.eval p.1) (B.eval p.1)) ∧
      Y.eval p.1 = rawLift P phi d e p.1 (A.eval p.1) (B.eval p.1) ∧
      phi.eval (Y.eval p.1) = p.1 := by
  obtain ⟨A,B,hAB⟩ := affine_selection M xs h
  refine ⟨A,B,affineLift P phi d e A B,?_⟩
  intro p hp
  obtain ⟨ha,hb,hm⟩ := hAB p hp
  have hl := detect _ _ _ hm
  have he := affineLift_eq_rawLift P phi d e A B p.1
  refine ⟨ha,hb,hl,he,?_⟩
  rw [he]
  exact rawLift_projects P phi d e p.1 _ _ (liftSection _ hl)

/-- Numerical consequences of the standard linear-algebra dimension
inputs: local coordinate subspaces lose at most two columns, while affine
lifts add at most one constant column per node. The total number of nodes
is m (m = 2*n in the application). Natural subtraction expresses a
possibly negative lower bound without an artificial positivity assumption. -/
theorem lower_charge (m D sumd R : Nat)
    (local_lift_bound : sumd ≤ R+D+2*m) : sumd-D-2*m ≤ R := by
  omega

theorem upper_charge (m D sumd spanDim kernelDim : Nat)
    (hdim : spanDim ≤ sumd+m) (rankNullity : spanDim = D+kernelDim) :
    kernelDim ≤ sumd-D+m := by
  omega


/-- Equal projections really give a difference in the kernel, which can be
killed by an actual relation. Equality in a noninjective quotient is not
inferred merely from equal projected vectors. -/
theorem difference_in_kernel {n m : Nat} (phi : LinearMap m n)
    (x y : Vec m) (h : phi.eval x = phi.eval y) :
    phi.eval (fun j => x j-y j) = (fun _ => 0) := by
  rw [phi.sub, h]
  funext j
  simp [Rat.sub_self]

/-- Accumulate nonuniform local dimension losses. This aggregates the local
two-column estimate, rather than assuming the charged sum inequality. -/
theorem sum_local_bound (k : Nat) (dims : List (Nat × Nat))
    (h : ∀ p ∈ dims, p.1 ≤ p.2+k) :
    (dims.map Prod.fst).sum ≤ (dims.map Prod.snd).sum+k*dims.length := by
  induction dims with
  | nil => simp
  | cons p ps ih =>
      have hp := h p (by simp)
      have ht := ih (fun q hq => h q (List.mem_cons_of_mem _ hq))
      simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.mul_succ]
      omega

/-- Lower bound, with each pair storing (witness span dimension, local
coordinate lift dimension). Direct-sum independence and global preimage
dimension supply the external bound on the sum of the lift dimensions. -/
theorem lower_total (dims : List (Nat × Nat)) (R D : Nat)
    (localBound : ∀ p ∈ dims, p.1 ≤ p.2+2)
    (preimageBound : (dims.map Prod.snd).sum ≤ R+D) :
    (dims.map Prod.fst).sum ≤ R+D+2*dims.length := by
  have h := sum_local_bound 2 dims localBound
  omega

/-- Upper bound, with each pair storing (witness span dimension, span of
selected affine lifts). Rank-nullity is supplied for their combined span;
only differences of representatives need be erased, and their span is a
subspace of its kernel. The bound is left in additive (signed-safe) form. -/
theorem upper_total (dims : List (Nat × Nat)) (D S K relations : Nat)
    (localBound : ∀ p ∈ dims, p.2 ≤ p.1+1)
    (combinedBound : S ≤ (dims.map Prod.snd).sum)
    (rankNullity : S = D+K)
    (differenceBound : relations ≤ K) :
    D+relations ≤ (dims.map Prod.fst).sum+dims.length := by
  have hswap : ∀ p ∈ dims.map (fun p => (p.2,p.1)), p.1 ≤ p.2+1 := by
    intro p hp
    obtain ⟨q,hq,rfl⟩ := List.mem_map.mp hp
    exact localBound q hq
  have h := sum_local_bound 1 (dims.map (fun p => (p.2,p.1))) hswap
  simp [List.map_map, Function.comp_def] at h
  change (dims.map Prod.snd).sum ≤ (dims.map Prod.fst).sum+dims.length at h
  omega

end ConeCost

#print axioms ConeCost.finite_bound
#print axioms ConeCost.rank_one_rule
#print axioms ConeCost.affine_selection
#print axioms ConeCost.LinearMap.combination
#print axioms ConeCost.affine_span_bound
#print axioms ConeCost.LinearMap.sub
#print axioms ConeCost.affineLift_eq_rawLift
#print axioms ConeCost.rawLift_projects
#print axioms ConeCost.selected_lift
#print axioms ConeCost.lower_charge
#print axioms ConeCost.upper_charge
#print axioms ConeCost.difference_in_kernel
#print axioms ConeCost.sum_local_bound
#print axioms ConeCost.lower_total
#print axioms ConeCost.upper_total

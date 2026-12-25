import Std

/-!
Arithmetic core for the tilted-Gram and refined-square support estimates.
Support connectivity, integer maximal minors, numeric log certificates,
projection/inertia and eigenvalue comparisons are hypotheses and are not
formalized by this file. Nat statements use additive bounds to avoid
unintended truncation.
-/
namespace JointSupportCounts

/-- A uniform scalar loss is absorbed when a logarithmic minor credit pays it.
All resource values are scaled to a common integer denominator. -/
theorem paidLoss (w p b s κ gain loss : Nat)
    (spectrum : κ*s + gain ≤ w+b) (pay : loss ≤ gain)
    (connected : b ≤ p+loss) : κ*s ≤ w+p := by omega

/-- Combined support and surplus bounds sum over independent pieces. -/
structure Piece where
  support : Nat
  surplus : Nat
  high : Nat

def total (f : Piece → Nat) : List Piece → Nat
  | [] => 0
  | a :: as => f a + total f as

theorem sumJoint (x y k : Nat) (xs : List Piece)
    (piece : ∀ a ∈ xs, k*a.high ≤ x*a.support + y*a.surplus) :
    k*total Piece.high xs ≤ x*total Piece.support xs+y*total Piece.surplus xs := by
  induction xs with
  | nil => simp [total]
  | cons a as ih =>
    have h := piece a (by simp)
    have h' := ih (by intro b hb; exact piece b (by simp [hb]))
    simp only [total, Nat.mul_add]
    omega

/-- Passing a component bound to a weak block is valid with supplied
SCC rank, support and spectral comparisons. -/
theorem transferJoint (x y k s g p p' w w' : Nat)
    (bound : k*s ≤ x*p+y*w) (singularCount : g ≤ s)
    (support : p ≤ p') (surplus : w ≤ w') :
    k*g ≤ x*p'+y*w' := by
  exact Nat.le_trans (Nat.mul_le_mul_left k singularCount)
    (Nat.le_trans bound (Nat.add_le_add (Nat.mul_le_mul_left x support)
      (Nat.mul_le_mul_left y surplus)))

/-- Consequence of the lower bound on the number of nonzero maximal minors
in an active rectangular block of rank r. -/
theorem activeDimension (a b r P : Nat) (ra : r ≤ a) (rb : r ≤ b)
    (minorCount : (a-r+1)*(b-r+1) ≤ P) : a+b+1 ≤ 2*r+P := by
  simp only [Nat.mul_add, Nat.add_mul, Nat.one_mul, Nat.mul_one] at minorCount
  omega

/-- For a selected graph with p threshold eigenvalues, the connected
energy budget yields the excess/feedback inequality when h of them are lost. -/
theorem feedbackBudget (D s h η : Nat) (cut : h ≤ s)
    (packing : D*(s-h)+(s-h) ≤ D*s+η+1) :
    s ≤ η+(D+1)*h+1 := by
  have eq : D*(s-h)+D*h=D*s := by rw [←Nat.mul_add, Nat.sub_add_cancel cut]
  simp only [Nat.add_mul, Nat.one_mul]
  omega

/-- A nonexceptional high component at D=16 has enough excess to charge
its high count and six units per singular square in the middle band. -/
theorem costly_d4 (s η τ t L : Nat) (strict : 1 ≤ L)
    (slack : η+τ=L+1) (band : 8*t ≤ η) (forest : s ≤ η+17*τ+1) :
    s+210*t ≤ 35*L := by
  by_cases ht : t=0 <;> omega

/-- A zero-high component at D=16 pays six units per middle-band value. -/
theorem low_d4 (t e v : Nat) (nonempty : 1 ≤ e) (connected : v ≤ e+1)
    (band : 8*t ≤ e) : v+6*t ≤ 2*e := by omega

/-- Cross-multiplied general square improvement: given the coupled
misalignment inequality, retain a surplus of one unit per genuine kernel
dimension in units of 1/C. The coefficient B represents D*C. -/
theorem aggregateGap (B C W s g u n t : Nat) (split : s=u+n)
    (geometric : g ≤ s) (scale : 4*C ≤ B+1)
    (energy : B*s+u+4*C*t ≤ C*W+C*n)
    (align : (C+1)*n ≤ 4*C*((s-g)+t)) :
    (B+1)*g ≤ C*W := by
  have lift := Nat.mul_le_mul_right (s-g) scale
  have decomp : B*(s-g)+B*g=B*s := by rw [←Nat.mul_add, Nat.sub_add_cancel geometric]
  simp only [Nat.mul_add, Nat.add_mul, Nat.one_mul] at lift align ⊢
  omega

/-- D=16 specialization: the Bessel/energy assumptions suffice for
W≥(16+1/35)g, with W=2(e−m). -/
theorem square_d4 (W s g u n t : Nat) (split : s=u+n) (geometric : g ≤ s)
    (bessel : 1000*g ≤ 1000*(u+t)+723*n)
    (support : 560*s+u+140*t ≤ 35*W+35*n) : 561*g ≤ 35*W := by
  apply aggregateGap 560 35 W s g u n t split geometric (by decide) support
  omega

/-- The actual weak support p≥1+W/2 inherits the new square coefficient. -/
theorem weak_d4 (W g p : Nat) (square : 561*g ≤ 35*W)
    (support : W+2 ≤ 2*p) : 561*g+70 ≤ 70*p := by omega

/-- Stronger cost: a rank/feedback bound when the trace budget vanishes
allows the denominator 19 instead of 35. -/
theorem costly19_d4 (s η τ t L : Nat) (strict : 1 ≤ L)
    (slack : η+τ=L+1) (band : 8*t ≤ η) (forest : s ≤ η+17*τ+1)
    (atThreshold : η=0 → s ≤ τ+1) : s+76*t ≤ 19*L := by
  by_cases he : η=0
  · have h := atThreshold he; omega
  · by_cases ht : t=0 <;> omega

/-- With the sharper support accounting the same Bessel inequality gives
2(e−m)≥(16+1/19)g. -/
theorem square19_d4 (W s g u n t : Nat) (split : s=u+n) (geometric : g ≤ s)
    (bessel : 1000*g ≤ 1000*(u+t)+723*n)
    (support : 304*s+u+76*t ≤ 19*W+19*n) : 305*g ≤ 19*W := by
  apply aggregateGap 304 19 W s g u n t split geometric (by decide) support
  omega

theorem weak19_d4 (W g p : Nat) (square : 305*g ≤ 19*W)
    (support : W+2 ≤ 2*p) : 305*g+38 ≤ 38*p := by omega

/-- Given the two dimension inequalities after weighting by 7/3 and 4/5,
the exact polar debit budget yields the uniform 7/40 surplus. All inputs
are scaled counts supplied by the written graph and spectral proof. -/
theorem polarGap_d4 (W s g j L T : Nat)
    (geometric : g ≤ s)
    (support : 16*s+L+7*T ≤ W+j)
    (align : 47*j+7*(s-j) ≤ 126*(s-g)+40*L+280*T)
    (good : j ≤ s) : 647*g ≤ 40*W := by omega

/-- The weak-component integer form of the 7/40 support theorem. -/
theorem weakPolar (D p W g : Nat)
    (square : (40*D+7)*g ≤ 40*W)
    (support : W+2 ≤ 2*p) : (40*D+7)*g+80 ≤ 80*p := by omega

/-- Conditional quarter-unit ledger, retaining the excess term at d=4. -/
theorem quarterGap_d4 (W s g j R : Nat) (geometric : g ≤ s)
    (support : 16*s+R ≤ W+j)
    (ledger : 12*j+3*s ≤ 40*(s-g)+12*R) :
    195*g+155*(s-g) ≤ 12*W := by omega

/-- Conditional high-base ledger at d=16, with all factors cross multiplied. -/
theorem linearGap_d16 (W s g j R : Nat) (geometric : g ≤ s)
    (support : 256*s+R ≤ W+j)
    (ledger : 12*j+16*s ≤ 72*(s-g)+12*R) :
    3088*g+3016*(s-g) ≤ 12*W := by omega

/-- Arithmetic for the two alternative right bases, without adding them. -/
theorem cofactorPayment (K g u c r : Nat) (orientation : u ≤ r)
    (positive : 0 < c) (paid : 5*g+1+3*max c r ≤ K+u+c) :
    5*g+2 ≤ K := by
  have h₁ := Nat.le_max_left c r
  have h₂ := Nat.le_max_right c r
  omega

end JointSupportCounts

#print axioms JointSupportCounts.paidLoss
#print axioms JointSupportCounts.sumJoint
#print axioms JointSupportCounts.transferJoint
#print axioms JointSupportCounts.activeDimension
#print axioms JointSupportCounts.feedbackBudget
#print axioms JointSupportCounts.costly_d4
#print axioms JointSupportCounts.low_d4
#print axioms JointSupportCounts.aggregateGap
#print axioms JointSupportCounts.square_d4
#print axioms JointSupportCounts.weak_d4

#print axioms JointSupportCounts.costly19_d4
#print axioms JointSupportCounts.square19_d4
#print axioms JointSupportCounts.weak19_d4

#print axioms JointSupportCounts.polarGap_d4
#print axioms JointSupportCounts.weakPolar

#print axioms JointSupportCounts.quarterGap_d4
#print axioms JointSupportCounts.linearGap_d16
#print axioms JointSupportCounts.cofactorPayment

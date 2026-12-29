import Std

/-! Scoped certificates for the Klein-four fixed-residual calculation.
The rank-one pivot is an identity in the actual integral entries.
The support census computes sign transforms from each 8-bit truth table.
The infinite grid statements concern the indicated divisibility tests;
they do not formalize the group-algebra or secant arguments. -/

namespace KleinRankClassCertificates

theorem rankOne_congruence (m p u s x r c t : Int)
    (unit : u*p=1+m*s) (minor : p*x-r*c=m*t) :
    u*c*r-x = m*(s*x-u*t) := by grind

theorem rankOne_matrix_lift {n : Nat} (A : Fin n → Fin n → Int)
    (i j : Fin n) (m u s : Int) (unit : u*A i j=1+m*s)
    (minors : ∀ x y, m ∣ A i j*A x y-A x j*A i y) :
    ∃ v w : Fin n → Int, ∀ x y, m ∣ v x*w y-A x y := by
  refine ⟨fun x => u*A x j, fun y => A i y, ?_⟩
  intro x y
  obtain ⟨t, ht⟩ := minors x y
  refine ⟨s*A x y-u*t, ?_⟩
  have hh := rankOne_congruence m (A i j) u s (A x y) (A i y) (A x j) t unit (by grind)
  grind

def bit (n i : Nat) : Nat := (n / (2^i)) % 2

def phase (m i : Nat) : Int :=
  if (bit m 0 * bit i 0 + bit m 1 * bit i 1 + bit m 2 * bit i 2) % 2 = 0 then 1 else -1

def walsh (f m : Nat) : Int :=
  (List.range 8).foldl (fun z i => z + (if bit f i = 0 then 1 else -1) * phase m i) 0

-- 0 both cycle coefficients zero; 1 fixed-slot single; 2 exceptional
-- single; 3 both nonzero. The support test explicitly uses the
-- complementary Walsh indices and does not consult a precomputed table.
def profile (f : Nat) : Nat :=
  let a := walsh f 2
  let b := walsh f 5
  if a=0 then
    if b=0 then 0 else
    if walsh f 0 ≠ 0 ∧ walsh f 3 ≠ 0 ∧ walsh f 6 ≠ 0 then 2 else 1
  else if b=0 then
    if walsh f 1 ≠ 0 ∧ walsh f 4 ≠ 0 ∧ walsh f 7 ≠ 0 then 2 else 1
  else 3

def classes : List Nat := (List.range 256).map profile
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem boolean_census :
    (classes.count 0, classes.count 1, classes.count 2, classes.count 3) =
    (36,52,16,152) := by decide +kernel

theorem labeled_census
    (a b c d : Nat) (h : (a,b,c,d)=(36,52,16,152)) :
    (24*8*(a+b),24*8*(c+d))=(16896,32256) := by
  simp_all

def largeDivisorOK (q a : Nat) : Bool :=
  decide (q < 13 ∨ a % q ≠ 0 ∨ (q % 8 = 0 ∧ 0 < a/q ∧ a/q < 8))

set_option maxRecDepth 10000 in
theorem large_divisor_checked :
    ∀ q : Fin 65, largeDivisorOK q.val 16 = true ∧
                  largeDivisorOK q.val 48 = true ∧
                  largeDivisorOK q.val 64 = true := by decide +kernel

theorem large_grid_divisor (q a : Nat) (hq : 13 ≤ q)
   (ha : a=16 ∨ a=48 ∨ a=64) (hd : q ∣ a) :
    q%8=0 ∧ 0 < a/q ∧ a/q < 8 := by
  have hap : 0 < a := by omega
  have hqa := Nat.le_of_dvd hap hd
  have h65 : q < 65 := by omega
  have h := large_divisor_checked ⟨q,h65⟩
  have hz : a%q=0 := Nat.mod_eq_zero_of_dvd hd
  rcases ha with h16 | h48 | h64
  · subst a
    simpa [largeDivisorOK, Nat.not_lt.mpr hq, hz] using h.1
  · subst a
    simpa [largeDivisorOK, Nat.not_lt.mpr hq, hz] using h.2.1
  · subst a
    simpa [largeDivisorOK, Nat.not_lt.mpr hq, hz] using h.2.2

-- The determinant's linear coefficient divided by q is nonzero and
-- smaller in magnitude than eight. Every other summand lies in 8ℤ.
theorem second_order_excludes (small c₂ grad tail q : Int)
    (hs : small≠0 ∧ -8 < small ∧ small < 8)
    (h2 : 8∣c₂) (hg : 8∣grad) (hq : 8∣q) :
    small+c₂+grad+q*tail≠0 := by
  obtain ⟨a,ha⟩ := h2
  obtain ⟨b,hb⟩ := hg
  obtain ⟨d,hd⟩ := hq
  have hh : q*tail=8*(d*tail) := by grind
  omega

#print axioms rankOne_congruence
#print axioms rankOne_matrix_lift
#print axioms boolean_census
#print axioms labeled_census
#print axioms large_divisor_checked
#print axioms large_grid_divisor
#print axioms second_order_excludes

end KleinRankClassCertificates

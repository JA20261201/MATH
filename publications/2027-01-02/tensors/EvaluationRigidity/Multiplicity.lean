import Std

namespace Multiplicity

def total (xs : List Nat) : Nat := xs.sum

theorem sum_lower (xs : List Nat) (c : Nat) (h : ∀ x∈xs, c≤x) :
    xs.length*c≤total xs := by
  induction xs with
  | nil => simp [total]
  | cons x xs ih =>
    change (xs.length+1)*c≤x+total xs
    rw [Nat.add_mul,Nat.one_mul]
    have H := h x (by simp)
    have HH := ih (fun y hy=>h y (by simp [hy]))
    omega

/-- The actual list of exceptional flags is paired with target
multiplicities; nonexceptional targets contribute at least two. -/
def flagCount (xs : List (Nat × Bool)) : Nat :=
  (xs.filter (fun p=>p.2)).length
def targetWeight (xs : List (Nat × Bool)) : Nat :=
  (xs.map Prod.fst).sum

theorem target_lower (xs : List (Nat × Bool))
    (h : ∀ p∈xs, if p.2 then 1≤p.1 else 2≤p.1) :
    2*xs.length≤targetWeight xs+flagCount xs := by
  induction xs with
  | nil => simp [targetWeight,flagCount]
  | cons p ps ih =>
    have H := h p (by simp)
    have HH := ih (fun p hp=>h p (by simp [hp]))
    cases he : p.2 <;> simp [targetWeight,flagCount,he] at H HH ⊢ <;> omega

/-- A finite root multiplicity list with at most two exceptional targets
exceeds the minor's allowed degree under the interpolation inequality. -/
theorem double_zero_overflow (samples : List Nat) (targets : List (Nat × Bool))
    (d D m n : Nat) (hm : samples.length=m) (hn : targets.length=n)
    (hs : ∀ x∈samples, 1≤x)
    (ht : ∀ p∈targets, if p.2 then 1≤p.1 else 2≤p.1)
    (he : flagCount targets≤2)
    (hdeg : d+D+2=m+n) (hbound : m≤2*D+1) :
    m+2*n-2≤total samples+targetWeight targets ∧
    2*d<total samples+targetWeight targets := by
  have H := sum_lower samples 1 hs
  rw [Nat.mul_one,hm] at H
  have HH := target_lower targets ht
  rw [hn] at HH
  exact ⟨by omega,by omega⟩

/-- Root counting for a nonzero minor is explicitly an input:
the combined multiplicity sum must be at most its polynomial degree. -/
theorem nonzero_minor_impossible (samples : List Nat) (targets : List (Nat × Bool))
    (d D m n minorDegree : Nat) (hm : samples.length=m) (hn : targets.length=n)
    (hs : ∀ x∈samples, 1≤x)
    (ht : ∀ p∈targets, if p.2 then 1≤p.1 else 2≤p.1)
    (he : flagCount targets≤2)
    (hdeg : d+D+2=m+n) (hbound : m≤2*D+1)
    (hminor : minorDegree≤2*d)
    (hroot : total samples+targetWeight targets≤minorDegree) : False := by
  have H := (double_zero_overflow samples targets d D m n hm hn hs ht he hdeg hbound).2
  omega

/-- Exact lower-bound saturation forces every individual list entry
to meet its lower bound. -/
theorem sum_rigid (xs : List Nat) (c : Nat) (h : ∀ x∈xs, c≤x)
    (he : total xs=xs.length*c) : ∀ x∈xs, x=c := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    have ht : ∀ y∈xs, c≤y := fun y hy=>h y (by simp [hy])
    have HL := sum_lower xs c ht
    have H := h x (by simp)
    change x+total xs=(xs.length+1)*c at he
    rw [Nat.add_mul,Nat.one_mul] at he
    intro y hy
    rcases List.mem_cons.mp hy with hxy | htail
    · subst y
      omega
    · exact ih ht (by omega) y htail

/-- Equality in the factor degree budget fixes the number of samples,
eliminates the scalar degree and fixes each factor degree. -/
theorem factor_rigidity (degrees : List Nat) (a n m d D e : Nat)
    (_ha : 1≤a) (_hn : 2≤n)
    (hD : D=a*(n-1)) (hlen : degrees.length=a+1)
    (hmin : ∀ x∈degrees, n-1≤x)
    (hfactor : total degrees+e≤d)
    (hdeg : d+D+2=m+n) (hm : m≤2*D+1) :
    m=2*D+1 ∧ e=0 ∧ (∀ x∈degrees, x=n-1) := by
  have H := sum_lower degrees (n-1) hmin
  rw [hlen,Nat.add_mul,Nat.one_mul,← hD] at H
  have HE : total degrees=degrees.length*(n-1) := by
    rw [hlen,Nat.add_mul,Nat.one_mul,← hD]
    omega
  exact ⟨by omega,by omega,sum_rigid degrees (n-1) hmin HE⟩

#print axioms Multiplicity.sum_lower
#print axioms Multiplicity.target_lower
#print axioms Multiplicity.double_zero_overflow
#print axioms Multiplicity.nonzero_minor_impossible
#print axioms Multiplicity.sum_rigid
#print axioms Multiplicity.factor_rigidity
end Multiplicity

import Std

namespace Adaptive

def total {J : Type} (xs : List J) (f : J → Nat) : Nat :=
  (xs.map f).sum

def badModes {J : Type} (q c : Nat) (oddModes : List J) (v : J → Nat) : List J :=
  oddModes.filter (fun j => decide (q-1-c < v j))

def oddCount {J : Type} (modes : List J) (odd : J → Bool) : Nat :=
  (modes.filter odd).length

theorem total_mono {J : Type} (xs : List J) (f g : J → Nat)
    (h : ∀ j ∈ xs, f j≤g j) : total xs f≤total xs g := by
  induction xs with
  | nil => simp [total]
  | cons j rest ih =>
    exact Nat.add_le_add (h j (by simp)) (ih (fun i hi => h i (by simp [hi])))

theorem total_add {J : Type} (xs : List J) (f g : J → Nat) :
    total xs (fun j => f j+g j)=total xs f+total xs g := by
  induction xs with
  | nil => rfl
  | cons j rest ih =>
    change f j+g j+total rest (fun i => f i+g i)=
      f j+total rest f+(g j+total rest g)
    rw [ih]
    omega

theorem total_const {J : Type} (xs : List J) (a : Nat) :
    total xs (fun _=>a)=xs.length*a := by
  induction xs with
  | nil => simp [total]
  | cons j rest ih =>
    change a+total rest (fun _=>a)=(rest.length+1)*a
    rw [ih,Nat.add_mul,Nat.one_mul]
    omega

/-- Actual filtered count, including multiplicity in the supplied list. -/
theorem total_indicator {J : Type} (xs : List J) (select : J → Bool) (a : Nat) :
    total xs (fun j=>if select j then a else 0)=(xs.filter select).length*a := by
  induction xs with
  | nil => simp [total]
  | cons j rest ih =>
    cases hj : select j
    · change (if select j then a else 0)+total rest (fun i=>if select i then a else 0)=
        ((j::rest).filter select).length*a
      simp [hj,ih]
    · change (if select j then a else 0)+total rest (fun i=>if select i then a else 0)=
        ((j::rest).filter select).length*a
      simp [hj,ih,Nat.add_mul,Nat.add_comm]

/-- Every bad residual seed has weight at least q-c, so their actual
count times this threshold is bounded by the total residual weights. -/
theorem bad_count {J : Type} (q c : Nat) (oddModes : List J) (v : J → Nat)
    (hc : c<q) :
    (badModes q c oddModes v).length*(q-c)≤total oddModes v := by
  have H := total_mono oddModes
    (fun j=>if decide (q-1-c<v j) then q-c else 0) v (by
      intro j _
      by_cases hj : q-1-c<v j
      · simp [hj]; omega
      · simp [hj])
  rw [total_indicator] at H
  exact H

/-- The budget for completing the bad seeds is at most the residual
polynomial degree. This counts the actual bad-mode sublist. -/
theorem extension_budget {J : Type} (q c l epsilon : Nat)
    (oddModes : List J) (v : J → Nat)
    (hc : c<q) (hl : l≤q-c) (hres : total oddModes v≤epsilon) :
    (badModes q c oddModes v).length*l≤epsilon := by
  have H := bad_count q c oddModes v hc
  have H' := Nat.mul_le_mul_left (badModes q c oddModes v).length hl
  exact Nat.le_trans H' (Nat.le_trans H hres)

/-- At any step before all bad seeds have been extended, at least
pStar+l samples remain unused. With a positive extension length
this pool is larger than any proper pool of size at most pStar. -/
theorem extension_room {J : Type} (q c l epsilon K pStar m t : Nat)
    (oddModes : List J) (v : J → Nat)
    (hc : c<q) (hl : l≤q-c) (hlpos : 1≤l)
    (hres : total oddModes v≤epsilon) (hseed : q*oddModes.length≤K)
    (hm : m=pStar+K+epsilon) (ht : t<(badModes q c oddModes v).length) :
    pStar+l≤m-(q*oddModes.length+l*t) ∧
      pStar<m-(q*oddModes.length+l*t) := by
  have H := extension_budget q c l epsilon oddModes v hc hl hres
  have hb := Nat.mul_le_mul_right l (show t+1≤(badModes q c oddModes v).length by omega)
  rw [Nat.add_mul,Nat.one_mul,Nat.mul_comm t l] at hb
  omega

/-- A good seed pays the required loss from its residual weight.
For a bad seed, a spanning extension pays c, or the essential-sample
alternative pays l≥c. The alternatives are explicit hypotheses;
no existence of the geometric extensions is assumed here. -/
theorem loss_from_seed (q c l v delta : Nat)
    (hc : c<q) (hcl : c≤l)
    (hres : q-1-v≤delta)
    (hbad : q-1-c<v → c≤delta ∨ l≤delta) :
    c≤delta := by
  by_cases h : q-1-c<v
  · rcases hbad h with h | h <;> omega
  · omega

/-- Shift every odd contribution by n=bq+c: its loss c exactly
compensates the gap from the even capacity, so the shifted bound
is uniform. -/
theorem shifted_capacity (b q c n value loss : Nat) (odd : Bool)
    (hn : n=b*q+c)
    (hodd : odd=true → value+loss≤b*q*q)
    (hloss : odd=true → c≤loss)
    (heven : odd=false → value≤b*q*(q+1)) :
    value+(if odd then n else 0)≤b*q*(q+1) := by
  cases h : odd
  · simpa [h] using heven h
  · have hb := hodd h
    have hd := hloss h
    rw [Nat.mul_add,Nat.mul_one]
    simp
    omega

/-- Sum the actual per-mode losses, including precisely the modes
in the odd filter. This theorem does not replace its input values
by uniform hypothetical maxima. -/
theorem total_deficit {J : Type} (modes : List J) (odd : J → Bool)
    (value loss : J → Nat) (b q c n K : Nat)
    (hn : n=b*q+c)
    (hodd : ∀ j∈modes, odd j=true → value j+loss j≤b*q*q)
    (hloss : ∀ j∈modes, odd j=true → c≤loss j)
    (heven : ∀ j∈modes, odd j=false → value j≤b*q*(q+1))
    (hweight : n*K≤total modes value) :
    n*K+oddCount modes odd*n≤modes.length*(b*q*(q+1)) := by
  have H := total_mono modes (fun j=>value j+(if odd j then n else 0))
    (fun _=>b*q*(q+1)) (by
      intro j hj
      exact shifted_capacity b q c n (value j) (loss j) (odd j) hn
        (hodd j hj) (hloss j hj) (heven j hj))
  rw [total_add,total_indicator,total_const] at H
  unfold oddCount
  omega

/-- Combined final estimate under the individual residual weights
and the conditional adaptive alternatives in every odd mode. -/
theorem adaptive_total_deficit {J : Type} (modes : List J) (odd : J → Bool)
    (v value loss : J → Nat) (b q c n K l epsilon : Nat)
    (hc : c<q) (hcl : c≤l) (hl : l≤q-c) (hn : n=b*q+c)
    (hbudget : total (modes.filter odd) v≤epsilon)
    (hres : ∀ j∈modes, odd j=true → q-1-v j≤loss j)
    (hbad : ∀ j∈modes, odd j=true → q-1-c<v j →
      c≤loss j ∨ l≤loss j)
    (hodd : ∀ j∈modes, odd j=true → value j+loss j≤b*q*q)
    (heven : ∀ j∈modes, odd j=false → value j≤b*q*(q+1))
    (hweight : n*K≤total modes value) :
    (badModes q c (modes.filter odd) v).length*l≤epsilon ∧
      n*K+oddCount modes odd*n≤modes.length*(b*q*(q+1)) := by
  constructor
  · exact extension_budget q c l epsilon (modes.filter odd) v hc hl hbudget
  · apply total_deficit modes odd value loss b q c n K hn hodd _ heven hweight
    intro j hj ho
    exact loss_from_seed q c l (v j) (loss j) hc hcl (hres j hj ho) (hbad j hj ho)

/-- With A counted odd modes, their shift yields the final
cross-multiplied inequality after replacing A+m by 2qr. -/
theorem close_numeric (b q r n K A m : Nat)
    (hA : A+m=2*q*r)
    (H : n*K+A*n≤r*(b*q*(q+1))) :
    n*(K+2*q*r)≤n*m+r*(b*q*(q+1)) := by
  rw [← hA,Nat.mul_add,Nat.mul_add,Nat.mul_comm n A]
  omega

/-- The exact cross-multiplied rotating-interpolation expression.
Only q>=1 and c<=b are needed for this arithmetic identity. -/
theorem closing_identity (a b q c n r K : Nat)
    (hq : 1≤q) (hcb : c≤b) (hn : n=b*q+c) (hr : r=a*b) :
    n*(K+2*q*r)=n*(K+a*(n-b))+a*c*(b-c)+r*(b*q*(q+1)) := by
  obtain ⟨u,hu⟩ := Nat.exists_eq_add_of_le hq
  obtain ⟨t,ht⟩ := Nat.exists_eq_add_of_le hcb
  have hu' : q=u+1 := by omega
  have nb : n-b=b*u+c := by
    rw [hn,hu',Nat.mul_add,Nat.mul_one]
    omega
  have bc : b-c=t := by omega
  rw [nb,bc,hn,hr,hu',ht]
  simp only [Nat.mul_add,Nat.add_mul,Nat.mul_assoc,Nat.mul_comm,Nat.mul_left_comm,Nat.one_mul,Nat.mul_one]
  simp only [← Nat.mul_assoc]
  omega

/-- Convert a cross-multiplied lower bound to an integer ceiling. -/
theorem ceiling_lower (n B x m : Nat) (hn : 0<n) (H : n*B+x≤n*m) :
    B+(x+n-1)/n≤m := by
  have hB : B≤m := Nat.le_of_mul_le_mul_left (show n*B≤n*m by omega) hn
  obtain ⟨t,ht⟩ := Nat.exists_eq_add_of_le hB
  have hxt : x≤n*t := by
    rw [ht,Nat.mul_add] at H
    omega
  have hlt : x+n-1 < (t+1)*n := by
    rw [Nat.add_mul,Nat.one_mul,Nat.mul_comm t n]
    omega
  have hdiv : (x+n-1)/n<t+1 := (Nat.div_lt_iff_lt_mul hn).mpr hlt
  omega
/-- Finish the lower bound with actual natural-number rounding. -/
theorem close_ceil (a b q c n r K A m : Nat)
    (hq : 1≤q) (hb : 1≤b) (hcb : c≤b)
    (hn : n=b*q+c) (hr : r=a*b)
    (hA : A+m=2*q*r)
    (H : n*K+A*n≤r*(b*q*(q+1))) :
    K+a*(n-b)+(a*c*(b-c)+n-1)/n≤m := by
  have hpos : 0<n := by
    have hp := Nat.mul_pos (show 0<b by omega) (show 0<q by omega)
    omega
  have hnum := close_numeric b q r n K A m hA H
  rw [closing_identity a b q c n r K hq hcb hn hr] at hnum
  exact ceiling_lower n (K+a*(n-b)) (a*c*(b-c)) m hpos (by omega)

#print axioms Adaptive.total_mono
#print axioms Adaptive.total_add
#print axioms Adaptive.total_const
#print axioms Adaptive.total_indicator
#print axioms Adaptive.bad_count
#print axioms Adaptive.extension_budget
#print axioms Adaptive.extension_room
#print axioms Adaptive.loss_from_seed
#print axioms Adaptive.shifted_capacity
#print axioms Adaptive.total_deficit
#print axioms Adaptive.adaptive_total_deficit
#print axioms Adaptive.close_numeric
#print axioms Adaptive.closing_identity
#print axioms Adaptive.ceiling_lower
#print axioms Adaptive.close_ceil

end Adaptive

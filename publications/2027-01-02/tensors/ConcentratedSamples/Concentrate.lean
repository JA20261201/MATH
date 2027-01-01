import Std

namespace Concentrate

def ceilHalf (A : Nat) : Nat := (A+1)/2

def total {J : Type} (xs : List J) (f : J → Nat) : Nat :=
  (xs.map f).sum

theorem ceilHalf_bounds (A : Nat) : A≤2*ceilHalf A ∧ 2*ceilHalf A≤A+1 := by
  unfold ceilHalf
  omega

/-- When the residual dimension is large, all odd-mode seeds can
receive the additional l samples. -/
theorem large_epsilon_budget (q l A K epsilon : Nat)
    (hqA : q*A≤K) (hlA : l*A≤epsilon) : (q+l)*A≤K+epsilon := by
  rw [Nat.add_mul]
  omega

/-- When concentrating the budget into p=ceil(A/2) full odd
assignments, the sample reservation fits in K. The actual number
p and odd size 2q−1 are counted without a parity assumption on A. -/
theorem small_epsilon_seed_budget (q A r K : Nat)
    (hA : A+1≤r) (hK : q*r≤K) : ceilHalf A*(2*q-1)≤K := by
  have hhalf := (ceilHalf_bounds A).2
  have hp := Nat.mul_le_mul_left (ceilHalf A) (show 2*q-1≤2*q by omega)
  have hpr := Nat.mul_le_mul_right q (show 2*ceilHalf A≤r by omega)
  have he : ceilHalf A*(2*q)=(2*ceilHalf A)*q := by
    simp [Nat.mul_comm,Nat.mul_left_comm]
  rw [he] at hp
  have he' : r*q=q*r := Nat.mul_comm r q
  rw [he'] at hpr
  exact Nat.le_trans hp (Nat.le_trans hpr hK)

/-- Elementary square estimate on Nat, including both orders of the
two inputs; no division or Cauchy--Schwarz is assumed. -/
theorem square_pair (x y : Nat) : 2*(x*y)≤x*x+y*y := by
  have aux (u t : Nat) : 2*(u*(u+t))≤u*u+(u+t)*(u+t) := by
    simp only [Nat.mul_add,Nat.add_mul]
    rw [Nat.mul_comm t u]
    omega
  by_cases h : x≤y
  · obtain ⟨t,rfl⟩ := Nat.exists_eq_add_of_le h
    exact aux x t
  · obtain ⟨t,rfl⟩ := Nat.exists_eq_add_of_le (show y≤x by omega)
    simpa [Nat.mul_comm (y+t) y,Nat.add_comm] using aux y t

/-- The tangent-line lower bound for the truncated square. If v
exceeds q−1, the missing part is still covered by the linear term.
This is proved directly on Nat using x=(q−1−v)_+ and x+v≥q−1. -/
theorem pointwise_tangent (q l v : Nat) (h : 2*l≤q-1) :
    (q-1-v)*(q-1-v)+2*(q-1-2*l)*v≥
      (q-1-2*l)*(q-1-2*l)+4*l*(q-1-2*l) := by
  let d := q-1-2*l
  let x := q-1-v
  have hbound : d+2*l≤x+v := by dsimp [d,x]; omega
  have hp : 2*d*x≤d*d+x*x := by simpa [Nat.mul_assoc] using square_pair d x
  have hm := Nat.mul_le_mul_left (2*d) hbound
  have he : 2*d*(d+2*l)=2*(d*d)+4*l*d := by
    rw [Nat.mul_add,Nat.mul_assoc 2 d d]
    have hprod : 2*d*(2*l)=4*l*d := by
      simp only [Nat.mul_assoc,Nat.mul_comm,Nat.mul_left_comm]
      rw [← Nat.mul_assoc 2 2 d,show 2*2=4 by decide,Nat.mul_comm 4 d]
    rw [hprod]
  rw [he,Nat.mul_add] at hm
  change x*x+2*d*v≥d*d+4*l*d
  omega

theorem total_mono {J : Type} (xs : List J) (f g : J → Nat)
    (h : ∀ j ∈ xs, f j≤g j) : total xs f≤total xs g := by
  induction xs with
  | nil => simp [total]
  | cons j rest ih =>
    exact Nat.add_le_add (h j (by simp)) (ih (fun i hi => h i (by simp [hi])))

theorem total_add {J : Type} (xs : List J) (f g : J → Nat) :
    total xs (fun j=>f j+g j)=total xs f+total xs g := by
  induction xs with
  | nil => rfl
  | cons j rest ih =>
    change f j+g j+total rest (fun i=>f i+g i)=
      f j+total rest f+(g j+total rest g)
    rw [ih]
    omega

theorem total_scale {J : Type} (xs : List J) (f : J → Nat) (a : Nat) :
    total xs (fun j=>a*f j)=a*total xs f := by
  induction xs with
  | nil => simp [total]
  | cons j rest ih =>
    change a*f j+total rest (fun i=>a*f i)=a*(f j+total rest f)
    rw [ih,Nat.mul_add]

theorem total_const {J : Type} (xs : List J) (a : Nat) :
    total xs (fun _=>a)=xs.length*a := by
  induction xs with
  | nil => simp [total]
  | cons j rest ih =>
    change a+total rest (fun _=>a)=(rest.length+1)*a
    rw [ih,Nat.add_mul,Nat.one_mul]
    omega

/-- Aggregate the tangent bounds over the actual selected p-mode
list. No equal-weight or evenly distributed residual hypothesis
is needed. The integer lower bound is p*d² with d=q−1−2l. -/
theorem aggregate_tangent {J : Type} (modes : List J) (v delta : J → Nat)
    (q l : Nat) (h : 2*l≤q-1)
    (hres : total modes v≤2*l*modes.length)
    (hdelta : ∀ j ∈ modes, (q-1-v j)*(q-1-v j)≤delta j) :
    modes.length*(q-1-2*l)*(q-1-2*l)≤total modes delta := by
  let d := q-1-2*l
  have H := total_mono modes (fun _=>d*d+4*l*d)
    (fun j=>delta j+2*d*v j) (by
      intro j hj
      have hp := pointwise_tangent q l (v j) h
      change (q-1-v j)*(q-1-v j)+2*d*v j≥d*d+4*l*d at hp
      have hd := hdelta j hj
      omega)
  rw [total_const,total_add,total_scale] at H
  have hm := Nat.mul_le_mul_left (2*d) hres
  have he : 2*d*(2*l*modes.length)=modes.length*(4*l*d) := by
    simp only [Nat.mul_assoc,Nat.mul_comm,Nat.mul_left_comm]
    rw [← Nat.mul_assoc 2 2 d,show 2*2=4 by decide,Nat.mul_comm 4 d]
  rw [he] at hm
  rw [Nat.mul_add] at H
  -- The previous rewrite of the first identity is used to align
  -- the aggregate cost and the shared linear budget.
  change modes.length*d*d≤total modes delta
  rw [Nat.mul_assoc]
  omega

/-- Concentrate on p=ceil(A/2) full odd assignments. Their actual
residual weights sum to at most epsilon<l*A, hence at most 2*l*p.
The aggregate tangent inequality and d²≥2c give total deficit≥c*A. -/
theorem concentrated_loss {J : Type} (modes : List J) (v delta : J → Nat)
    (q c l A epsilon : Nat) (h : 2*l≤q-1)
    (hsquare : 2*c≤(q-1-2*l)*(q-1-2*l))
    (hlen : modes.length=ceilHalf A)
    (hepsilon : epsilon<l*A)
    (hres : total modes v≤epsilon)
    (hdelta : ∀ j ∈ modes, (q-1-v j)*(q-1-v j)≤delta j) :
    c*A≤total modes delta := by
  let d := q-1-2*l
  have hp : A≤2*modes.length := by rw [hlen]; exact (ceilHalf_bounds A).1
  have hmul := Nat.mul_le_mul_left l hp
  have he : l*(2*modes.length)=2*l*modes.length := by
    simp [Nat.mul_comm,Nat.mul_left_comm]
  rw [he] at hmul
  have hres' : total modes v≤2*l*modes.length := by omega
  have H := aggregate_tangent modes v delta q l h hres' hdelta
  change modes.length*d*d≤total modes delta at H
  rw [Nat.mul_assoc] at H
  have hs := Nat.mul_le_mul_left modes.length hsquare
  have hcp := Nat.mul_le_mul_left c hp
  have he' : c*(2*modes.length)=modes.length*(2*c) := by
    simp [Nat.mul_comm,Nat.mul_left_comm]
  rw [he'] at hcp
  exact Nat.le_trans hcp (Nat.le_trans hs H)

/-- Pure arithmetic two-way reservation, exposing both choices.
The geometric realization and individual square-loss bound remain
explicit inputs to the subsequent aggregate theorem. -/
theorem reservation_choice (q l A K epsilon r : Nat)
    (hqA : q*A≤K) (hA : A+1≤r) (hK : q*r≤K) :
    (l*A≤epsilon ∧ (q+l)*A≤K+epsilon) ∨
      (epsilon<l*A ∧ ceilHalf A*(2*q-1)≤K) := by
  by_cases h : l*A≤epsilon
  · exact Or.inl ⟨h,large_epsilon_budget q l A K epsilon hqA h⟩
  · exact Or.inr ⟨by omega,small_epsilon_seed_budget q A r K hA hK⟩

#print axioms Concentrate.ceilHalf_bounds
#print axioms Concentrate.large_epsilon_budget
#print axioms Concentrate.small_epsilon_seed_budget
#print axioms Concentrate.square_pair
#print axioms Concentrate.pointwise_tangent
#print axioms Concentrate.total_mono
#print axioms Concentrate.total_add
#print axioms Concentrate.total_scale
#print axioms Concentrate.total_const
#print axioms Concentrate.aggregate_tangent
#print axioms Concentrate.concentrated_loss
#print axioms Concentrate.reservation_choice

end Concentrate

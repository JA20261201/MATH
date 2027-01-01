import Std

namespace Weight

def total {I : Type} (xs : List I) (f : I → Nat) : Nat :=
  (xs.map f).sum

theorem total_mono {I : Type} (xs : List I) (f g : I → Nat)
    (h : ∀ i ∈ xs, f i ≤ g i) : total xs f ≤ total xs g := by
  induction xs with
  | nil => simp [total]
  | cons i rest ih =>
    exact Nat.add_le_add (h i (by simp)) (ih (fun j hj => h j (by simp [hj])))

theorem total_add {I : Type} (xs : List I) (f g : I → Nat) :
    total xs (fun i => f i+g i)=total xs f+total xs g := by
  induction xs with
  | nil => simp [total]
  | cons i rest ih =>
    change f i+g i+total rest (fun j => f j+g j) =
      f i+total rest f+(g i+total rest g)
    rw [ih]
    omega

theorem total_mul {I : Type} (xs : List I) (f : I → Nat) (a : Nat) :
    total xs (fun i => a*f i)=a*total xs f := by
  induction xs with
  | nil => simp [total]
  | cons i rest ih =>
    change a*f i+total rest (fun j => a*f j)=a*(f i+total rest f)
    rw [ih,Nat.mul_add]

theorem total_const {I : Type} (xs : List I) (a : Nat) :
    total xs (fun _ => a)=xs.length*a := by
  induction xs with
  | nil => simp [total]
  | cons i rest ih =>
    change a+total rest (fun _ => a)=(rest.length+1)*a
    rw [ih,Nat.add_mul,Nat.one_mul]
    omega

/-- Natural-number square inequality, proved without subtraction of
a possibly larger number or division by the number of bins. -/
theorem twice_product_le_squares (x y : Nat) : 2*(x*y) ≤ x*x+y*y := by
  have aux (u t : Nat) : 2*(u*(u+t)) ≤ u*u+(u+t)*(u+t) := by
    simp only [Nat.mul_add,Nat.add_mul]
    rw [Nat.mul_comm t u]
    omega
  by_cases h : x≤y
  · obtain ⟨t,rfl⟩ := Nat.exists_eq_add_of_le h
    exact aux x t
  · obtain ⟨t,rfl⟩ := Nat.exists_eq_add_of_le (show y≤x by omega)
    simpa [Nat.mul_comm (y+t) y,Nat.add_comm] using aux y t

/-- Sum the pairwise square inequality against every actual bin. -/
theorem cross_bound {I : Type} (xs : List I) (f : I → Nat) (x : Nat) :
    2*x*total xs f ≤ xs.length*(x*x)+total xs (fun i => f i*f i) := by
  have H := total_mono xs (fun i => (2*x)*f i) (fun i => x*x+f i*f i) (by
    intro i _
    simpa [Nat.mul_assoc] using twice_product_le_squares x (f i))
  rw [total_mul,total_add,total_const] at H
  exact H

/-- Finite Cauchy--Schwarz for actual natural loads. In the induction
step the preceding pairwise inequality bounds the new cross terms. -/
theorem sum_square_bound {I : Type} (xs : List I) (f : I → Nat) :
    total xs f * total xs f ≤ xs.length*total xs (fun i => f i*f i) := by
  induction xs with
  | nil => simp [total]
  | cons i rest ih =>
    have H := cross_bound rest f (f i)
    change (f i+total rest f)*(f i+total rest f) ≤
      (rest.length+1)*(f i*f i+total rest (fun j => f j*f j))
    simp only [Nat.mul_add,Nat.add_mul,Nat.one_mul]
    rw [Nat.mul_comm (total rest f) (f i)]
    rw [Nat.mul_assoc] at H
    omega

/-- If each bin of load k incurs per-item cost at least k−1, then
rho*(W+n)≥n². Both load totals and costs are genuine finite sums. -/
theorem load_bound {I : Type} (bins : List I) (load cost : I → Nat)
    (n rho W : Nat) (hn : total bins load = n) (hr : bins.length=rho)
    (hc : ∀ i ∈ bins, load i-1≤cost i)
    (hW : total bins (fun i => load i*cost i)≤W) :
    n*n≤rho*(W+n) := by
  have H := total_mono bins (fun i => load i*load i)
    (fun i => load i*cost i+load i) (by
      intro i hi
      have h := hc i hi
      have hm := Nat.mul_le_mul_left (load i) (show load i≤cost i+1 by omega)
      simpa [Nat.mul_add] using hm)
  rw [total_add,hn] at H
  have H' := Nat.mul_le_mul_left rho (show total bins (fun i => load i*load i) ≤ W+n by omega)
  have hsq := sum_square_bound bins load
  rw [hn,hr] at hsq
  exact Nat.le_trans hsq H'

/-- Eliminate the auxiliary rank rho. The first inequality forces b
positive when rho>0, so no separate positivity of a,b,d,m,n is needed. -/
theorem eliminate_rho (a b d m n D rho r : Nat)
    (hr : r=a*b) (hp : 0<rho)
    (h1 : rho*(D+1)≤b*m) (h2 : r*n≤rho*(d+r)) :
    a*n*(D+1)≤m*(d+r) := by
  have hb : 0<b := by
    by_cases he : b=0
    · have hh := Nat.mul_pos hp (show 0<D+1 by omega)
      simp [he] at h1
      omega
    · omega
  have H1 := Nat.mul_le_mul_right (d+r) h1
  have H2 := Nat.mul_le_mul_right (D+1) h2
  have he : rho*(d+r)*(D+1)=rho*(D+1)*(d+r) := by
    simp only [Nat.mul_assoc]
    rw [Nat.mul_comm (d+r) (D+1)]
  rw [he] at H2
  have H := Nat.le_trans H2 H1
  have hl : r*n*(D+1)=b*(a*n*(D+1)) := by
    rw [hr]
    simp [Nat.mul_comm,Nat.mul_left_comm,Nat.mul_assoc]
  have hr' : b*m*(d+r)=b*(m*(d+r)) := by rw [Nat.mul_assoc]
  rw [hl,hr'] at H
  exact Nat.le_of_mul_le_mul_left H hb

#print axioms Weight.total_mono
#print axioms Weight.total_add
#print axioms Weight.total_mul
#print axioms Weight.total_const
#print axioms Weight.twice_product_le_squares
#print axioms Weight.cross_bound
#print axioms Weight.sum_square_bound
#print axioms Weight.load_bound
#print axioms Weight.eliminate_rho

end Weight

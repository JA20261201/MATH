import Std
namespace WindowBound
-- Finite-sum helpers reproduced from SlotCount in Base291.lean.
def nsum {I : Type} (xs : List I) (f : I → Nat) : Nat :=
  (xs.map f).sum

theorem nsum_add {I : Type} (xs : List I) (f g : I → Nat) :
    nsum xs (fun i => f i+g i)=nsum xs f+nsum xs g := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    change f x+g x+nsum xs (fun i => f i+g i) = (f x+nsum xs f)+(g x+nsum xs g)
    rw [ih]
    omega

theorem nsum_mono {I : Type} (xs : List I) (f g : I → Nat)
    (h : ∀ i∈xs, f i≤g i) : nsum xs f≤nsum xs g := by
  induction xs with
  | nil => exact Nat.le_refl 0
  | cons x xs ih =>
    change f x+nsum xs f≤g x+nsum xs g
    exact Nat.add_le_add (h x (by simp)) (ih (fun i hi => h i (by simp [hi])))

theorem nsum_const {I : Type} (xs : List I) (a : Nat) :
    nsum xs (fun _ => a)=xs.length*a := by
  induction xs with
  | nil => simp [nsum]
  | cons x xs ih =>
    change a+nsum xs (fun _ => a) = (xs.length+1)*a
    rw [ih,Nat.add_mul,Nat.one_mul,Nat.add_comm]

theorem nsum_swap {I J : Type} (xs : List I) (ys : List J) (f : I → J → Nat) :
    nsum xs (fun i => nsum ys (f i)) = nsum ys (fun j => nsum xs (fun i => f i j)) := by
  induction xs with
  | nil =>
    change 0=nsum ys (fun _ => 0)
    rw [nsum_const,Nat.mul_zero]
  | cons x xs ih =>
    change nsum ys (f x)+nsum xs (fun i => nsum ys (f i)) =
      nsum ys (fun j => f x j+nsum xs (fun i => f i j))
    rw [nsum_add,ih]


def total (k : Nat) (f : Nat → Nat) : Nat := nsum (List.range k) f

def window (a j : Nat) (delta : Nat → Nat) : Nat :=
  total a (fun l => delta (j+l+1))

theorem nsum_append {I : Type} (xs ys : List I) (f : I → Nat) :
    nsum (xs++ys) f = nsum xs f+nsum ys f := by
  simp [nsum,List.sum_append]

theorem nsum_mul {I : Type} (xs : List I) (f : I → Nat) (a : Nat) :
    nsum xs (fun i => a*f i)=a*nsum xs f := by
  induction xs with
  | nil => simp [nsum]
  | cons x xs ih =>
    change a*f x + nsum xs (fun i => a*f i)=a*(f x + nsum xs f)
    rw [ih,Nat.mul_add]

theorem total_shift (r l k : Nat) (f : Nat → Nat) (h : l+r≤k) :
    total r (fun j => f (j+l)) ≤ total k f := by
  have hsplit : total (l+r) f = total l f + total r (fun j => f (j+l)) := by
    unfold total
    rw [List.range_add,nsum_append]
    simp [nsum,List.map_map,Function.comp_def,Nat.add_comm]
  have hk : k=l+r+(k-(l+r)) := by omega
  have hsplit' : total k f = total (l+r) f +
      total (k-(l+r)) (fun j => f (j+(l+r))) := by
    calc
      total k f = total (l+r+(k-(l+r))) f := congrArg (fun z => total z f) hk
      _ = _ := by
        unfold total
        rw [List.range_add,nsum_append]
        simp [nsum,List.map_map,Function.comp_def,Nat.add_comm]
  omega

/-- The total forward-window mass is bounded by a copies of the full mass.
The proof swaps the two actual finite summations, then bounds each shift. -/
theorem window_total (a r k : Nat) (delta : Nat → Nat) (hk : r+a≤k) :
    total r (fun j => window a j delta) ≤ a*total k delta := by
  unfold window total
  rw [nsum_swap]
  have h := nsum_mono (List.range a)
    (fun l => nsum (List.range r) (fun j => delta (j+l+1)))
    (fun _ => total k delta) (by
      intro l hl
      have hl' := List.mem_range.mp hl
      have H := total_shift r (l+1) k delta (by omega)
      simpa [total,Nat.add_assoc] using H)
  rw [nsum_const,List.length_range] at h
  exact h

theorem total_decomp (k : Nat) (u delta : Nat → Nat)
    (hd : ∀ j<k, delta j≤u j) :
    total k (fun j => u j-delta j)+total k delta=total k u := by
  unfold total
  rw [← nsum_add]
  apply Nat.le_antisymm <;> apply nsum_mono <;> intro j hj <;>
    have hh := hd j (List.mem_range.mp hj) <;> omega

theorem window_bound (a b m d E e : Nat) (ha : 0<a) (_hb : 0<b)
    (p f u delta : Nat → Nat)
    (hlocal : ∀ j < b*a, m≤d+p j+f j+(u j-delta j)+window a j delta)
    (hdelta : ∀ j<(b+1)*a, delta j≤u j)
    (hp : total ((b+1)*a) p≤E)
    (hf : total ((b+1)*a) f=a*e+E)
    (hu : total ((b+1)*a) u+E=a*d)
    (he : e≤E) : b*m≤(b+a+2)*d := by
  let k := (b+1)*a
  let r := b*a
  change total k p≤E at hp
  change total k f=a*e+E at hf
  change total k u+E=a*d at hu
  have hk : k=r+a := by simp [k,r,Nat.add_mul]
  have H := nsum_mono (List.range r) (fun _ => m)
    (fun j => d+p j+f j+(u j-delta j)+window a j delta)
    (fun j hj => hlocal j (List.mem_range.mp hj))
  rw [nsum_const,List.length_range,nsum_add,nsum_add,nsum_add,nsum_add,
    nsum_const,List.length_range] at H
  change r*m≤r*d+total r p+total r f+total r (fun j=>u j-delta j)+
    total r (fun j=>window a j delta) at H
  have HP : total r p ≤ total k p := by simpa using total_shift r 0 k p (by omega)
  have HF : total r f ≤ total k f := by simpa using total_shift r 0 k f (by omega)
  have HU : total r (fun j=>u j-delta j) ≤ total k (fun j=>u j-delta j) := by
    simpa using total_shift r 0 k (fun j=>u j-delta j) (by omega)
  have HW := window_total a r k delta (by omega)
  have HD := total_decomp k u delta hdelta
  have HM := Nat.mul_le_mul_right (total k (fun j=>u j-delta j)) ha
  have Hsum : total k (fun j=>u j-delta j)+a*total k delta ≤ a*total k u := by
    rw [← HD,Nat.mul_add]
    omega
  have Hmain : r*m≤r*d+a*e+2*E+a*total k u := by omega
  have HE := Nat.mul_le_mul_left a he
  have Hcost : a*E+a*total k u=a*(a*d) := by
    rw [← Nat.mul_add]
    congr 1
    omega
  have HH : r*m ≤ r*d+a*(a*d)+2*(a*d) := by omega
  have HH' : a*(b*m) ≤ a*((b+a+2)*d) := by
    simpa [r,Nat.add_mul,Nat.mul_add,Nat.mul_comm,Nat.mul_left_comm,Nat.mul_assoc] using HH
  exact Nat.le_of_mul_le_mul_left HH' ha

#print axioms WindowBound.window_total
#print axioms WindowBound.window_bound
end WindowBound

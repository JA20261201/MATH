import Std

namespace PatternLeaf

def total {I : Type} (xs : List I) (f : I → Nat) : Nat := (xs.map f).sum

private theorem total_mono {I : Type} (xs : List I) (f g : I → Nat)
    (h : ∀ i∈xs, f i≤g i) : total xs f≤total xs g := by
  induction xs with
  | nil => exact Nat.le_refl 0
  | cons i is ih =>
    change f i+total is f≤g i+total is g
    exact Nat.add_le_add (h i (by simp)) (ih (fun j hj=>h j (by simp [hj])))

private theorem total_add {I : Type} (xs : List I) (f g : I → Nat) :
    total xs (fun i=>f i+g i)=total xs f+total xs g := by
  induction xs with
  | nil => rfl
  | cons i is ih =>
    change f i+g i+total is (fun j=>f j+g j)=f i+total is f+(g i+total is g)
    rw [ih]
    omega

private theorem total_const {I : Type} (xs : List I) (a : Nat) :
    total xs (fun _=>a)=xs.length*a := by
  induction xs with
  | nil => simp [total]
  | cons i is ih =>
    change a+total is (fun _=>a)=(is.length+1)*a
    rw [ih,Nat.add_mul,Nat.one_mul]
    omega

private theorem total_mul {I : Type} (xs : List I) (f : I → Nat) (a : Nat) :
    total xs (fun i=>a*f i)=a*total xs f := by
  induction xs with
  | nil => simp [total]
  | cons i is ih =>
    change a*f i+total is (fun j=>a*f j)=a*(f i+total is f)
    rw [ih,Nat.mul_add]

/-- The shared incidence contribution plus two per label is bounded by
twice the actual degree sum whenever each degree is positive. -/
theorem shared_budget {H : Type} (labels : List H) (d : H → Nat)
    (hd : ∀ h∈labels, 1≤d h) :
    total labels (fun h=>if 2≤d h then d h else 0)+2*labels.length
      ≤2*total labels d := by
  have H := total_mono labels
    (fun h=>(if 2≤d h then d h else 0)+2) (fun h=>2*d h) (by
      intro h hh
      have HP := hd h hh
      by_cases he : 2≤d h
      · simp [he]; omega
      · simp [he]; omega)
  rw [total_add,total_const,total_mul,Nat.mul_comm labels.length 2] at H
  exact H

/-- A full component of degree b+1 with at most one shared incidence exists
when the number of positive-degree labels exceeds b times the number of
components. Totals are genuine list sums, not assumed component bounds. -/
theorem leaf {I H : Type} (comps : List I) (labels : List H) (b : Nat)
    (D S : I → Nat) (d : H → Nat)
    (hD : ∀ i∈comps, D i≤b+1)
    (hd : ∀ h∈labels, 1≤d h)
    (hdeg : total comps D=total labels d)
    (hshared : total comps S=total labels (fun h=>if 2≤d h then d h else 0))
    (hexcess : b*comps.length<labels.length) :
    ∃ i∈comps, D i=b+1 ∧ S i≤1 := by
  apply Classical.byContradiction
  intro hn
  have H := total_mono comps (fun i=>2*D i) (fun i=>2*b+S i) (by
    intro i hi
    have H := hD i hi
    by_cases he : D i=b+1
    · have HS : 2≤S i := by
        apply Nat.le_of_not_gt
        intro hs
        exact hn ⟨i,hi,he,by omega⟩
      omega
    · omega)
  rw [total_mul,total_add,total_const,hdeg,hshared] at H
  have HS := shared_budget labels d hd
  have HM : comps.length*(2*b)=2*(b*comps.length) := by
    simp [Nat.mul_assoc,Nat.mul_comm,Nat.mul_left_comm]
  rw [HM] at H
  omega

/-- Deleting one component and at most b labels preserves strict excess. -/
theorem prune_excess (n b m : Nat) (hm : 1≤m) (h : b*m<n) :
    b*(m-1)<n-b := by
  have HE : b*m=b*(m-1)+b := by
    calc
      b*m=b*((m-1)+1) := by congr 1; omega
      _ = _ := by rw [Nat.mul_add,Nat.mul_one]
  omega

#print axioms PatternLeaf.shared_budget
#print axioms PatternLeaf.leaf
#print axioms PatternLeaf.prune_excess
end PatternLeaf

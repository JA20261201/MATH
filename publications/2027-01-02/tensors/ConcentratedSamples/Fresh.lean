import Std
namespace Fresh
def total {I : Type} (xs : List I) (f : I → Nat) : Nat := (xs.map f).sum

private theorem total_add {I : Type} (xs : List I) (f g : I → Nat) :
    total xs (fun i=>f i+g i)=total xs f+total xs g := by
  induction xs with
  | nil => rfl
  | cons i is ih =>
    change f i+g i+total is (fun j=>f j+g j)=f i+total is f+(g i+total is g)
    rw [ih]
    omega

private theorem total_mono {I : Type} (xs : List I) (f g : I → Nat)
    (h : ∀ i∈xs, f i≤g i) : total xs f≤total xs g := by
  induction xs with
  | nil => exact Nat.le_refl 0
  | cons i is ih =>
    change f i+total is f≤g i+total is g
    exact Nat.add_le_add (h i (by simp)) (ih (fun j hj=>h j (by simp [hj])))

private theorem total_const {I : Type} (xs : List I) (a : Nat) :
    total xs (fun _=>a)=xs.length*a := by
  induction xs with
  | nil => simp [total]
  | cons i is ih =>
    change a+total is (fun _=>a)=(is.length+1)*a
    rw [ih,Nat.add_mul,Nat.one_mul]
    omega

theorem total_swap {I J : Type} (xs : List I) (ys : List J) (f : I → J → Nat) :
    total xs (fun i=>total ys (f i))=total ys (fun j=>total xs (fun i=>f i j)) := by
  induction xs with
  | nil =>
    change 0=total ys (fun _=>0)
    rw [total_const,Nat.mul_zero]
  | cons i is ih =>
    change total ys (f i)+total is (fun x=>total ys (f x)) =
      total ys (fun j=>f i j+total is (fun x=>f x j))
    rw [total_add,ih]

theorem threshold_sum (L w c : Nat) :
    total (List.range L) (fun t=>if w≤t then c else 0)=(L-w)*c := by
  induction L with
  | zero => simp [total]
  | succ L ih =>
    rw [List.range_succ]
    unfold total at *
    rw [List.map_append,List.sum_append,ih]
    simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Nat.add_zero]
    by_cases h : w≤L
    · have he : L+1-w=(L-w)+1 := by omega
      rw [ite_eq_left h,he,Nat.add_mul,Nat.one_mul]
    · have he : L+1-w=0 := by omega
      have hh : L-w=0 := by omega
      rw [ite_eq_right h,he,hh,Nat.zero_mul,Nat.add_zero]


def L (q : Nat) : Nat := 2*q-1
def dist (x y : Nat) : Nat := (x-y)+(y-x)
def primaryLoss (q d : Nat) : Nat :=
  if d<L q then dist (d+1) q * dist (d+1) q else q*q
def extraLoss (q d : Nat) : Nat :=
  if d<L q then (L q-d-1)*(L q-d) else 0
def extraMargin (q d t : Nat) : Nat :=
  if d≤t then L q-d-1 else 0

private theorem total_append {I : Type} (xs ys : List I) (f : I→Nat) :
    total (xs++ys) f=total xs f+total ys f := by
  simp [total,List.sum_append]

private theorem member_le (xs : List Nat) (f : Nat→Nat) (d : Nat) (hd : d∈xs) :
    f d≤total xs f := by
  induction xs with
  | nil => simp at hd
  | cons i is ih =>
    change f d≤f i+total is f
    rcases List.mem_cons.mp hd with he|ht
    · subst i; omega
    · have H := ih ht; omega

/-- Sum over a genuine interval within the full threshold range. -/
theorem interval_le (start len top : Nat) (f : Nat→Nat) (h : start+len≤top) :
    total (List.range' start len) f≤total (List.range top) f := by
  have H1 : List.range' 0 start ++ List.range' start len = List.range' 0 (start+len) := by
    simpa using (List.range'_append_1 (s:=0) (m:=start) (n:=len))
  have H2 : List.range' 0 (start+len) ++ List.range' (start+len) (top-(start+len)) =
      List.range' 0 top := by
    have H := List.range'_append_1 (s:=0) (m:=start+len) (n:=top-(start+len))
    have he : start+len+(top-(start+len))=top := by omega
    simpa [he] using H
  have A := congrArg (fun xs=>total xs f) H1
  have B := congrArg (fun xs=>total xs f) H2
  rw [total_append] at A B
  rw [List.range_eq_range']
  omega

/-- Each extra column pays exactly its full margin weight, even
if it is omitted at every threshold. -/
theorem extra_margin_sum (q d : Nat) :
    total (List.range (L q)) (extraMargin q d)=extraLoss q d := by
  unfold extraMargin extraLoss
  rw [threshold_sum]
  by_cases h : d<L q
  · rw [ite_eq_left h,Nat.mul_comm]
  · rw [ite_eq_right h]
    have he : L q-d=0 := by omega
    simp [he]

/-- All extra columns and all threshold slack are charged at most
once, by summing over the actual chosen interval. -/
theorem interval_budget (q start len : Nat) (extra : List Nat) (tau : Nat→Nat)
    (h : start+len≤L q) :
    total (List.range' start len)
      (fun t=>total extra (fun d=>extraMargin q d t)+tau t)≤
      total extra (extraLoss q)+total (List.range (L q)) tau := by
  have H := interval_le start len (L q)
    (fun t=>total extra (fun d=>extraMargin q d t)+tau t) h
  have Hfull : total (List.range (L q)) (fun t=>total extra (fun d=>extraMargin q d t)+tau t)=
      total extra (fun d=>total (List.range (L q)) (extraMargin q d))+total (List.range (L q)) tau := by
    rw [total_add,total_swap]
  rw [Hfull] at H
  have H' : total extra (fun d=>total (List.range (L q)) (extraMargin q d)) =
      total extra (extraLoss q) := by
    apply Nat.le_antisymm <;> apply total_mono <;> intro d hd <;>
      rw [extra_margin_sum] <;> exact Nat.le_refl _
  rw [H'] at H
  exact H

private theorem primary_high (q ell d : Nat) (hell : ell≤q)
    (hd : q+ell-1≤d) (hp : 1≤ell) :
    ell*ell≤primaryLoss q d := by
  unfold primaryLoss
  by_cases H : d<L q
  · rw [ite_eq_left H]
    have hx : ell≤dist (d+1) q := by unfold dist; omega
    exact Nat.mul_le_mul hx hx
  · rw [ite_eq_right H]
    exact Nat.mul_le_mul hell hell

private theorem primary_offset (q d : Nat) (hd : d<L q) :
    (d+1-q)*(d+1-q)≤primaryLoss q d := by
  unfold primaryLoss
  rw [ite_eq_left hd]
  have hx : d+1-q≤dist (d+1) q := by unfold dist; omega
  exact Nat.mul_le_mul hx hx

/-- Arithmetic completion: h=q+ell and ell≤q give enough
remaining threshold charge to finish the squared loss. -/
theorem square_completion (q ell x : Nat) (hx : x≤ell) (hell : ell≤q) :
    ell*ell≤x*x+(ell-x)*(q+ell) := by
  have hh : x+(ell-x)=ell := by omega
  have H := Nat.mul_le_mul_left (ell-x) (show ell+x≤q+ell by omega)
  have H' : ell*ell=x*x+(ell-x)*(ell+x) := by
    have H1 : ell*ell=(x+(ell-x))*(x+(ell-x)) := by rw [hh]
    have H2 : (ell-x)*(ell+x)=(ell-x)*((x+(ell-x))+x) := by rw [hh]
    rw [H2,Nat.mul_add,Nat.mul_add] 
    rw [H1,Nat.add_mul,Nat.mul_add,Nat.mul_add]
    have HC : x*(ell-x)=(ell-x)*x := Nat.mul_comm _ _
    omega
  omega

/-- Numerical form of the fresh essential-subset argument.  The
proper-span/rank proof is supplied by the all-threshold hypothesis:
each threshold including every primary and below h-1 has charge
at least h.  The square losses and all finite sums are actual. -/
theorem fresh_rank (q ell delta db : Nat) (prim extra : List Nat) (tau : Nat→Nat)
    (hq : 2≤q) (he1 : 1≤ell) (he2 : ell≤q-1)
    (hdb : db∈prim) (hmax : ∀ d∈prim, d≤db)
    (hdelta : delta=total prim (primaryLoss q)+total extra (extraLoss q)+
      total (List.range (L q)) tau)
    (hthreshold : ∀ t, (∀ d∈prim, d≤t) → t<q+ell-1 →
      q+ell≤total extra (fun d=>extraMargin q d t)+tau t) :
    ell*ell≤delta := by
  by_cases hd : q+ell-1≤db
  · have HP := primary_high q ell db (by omega) hd he1
    have HM := member_le prim (primaryLoss q) db hdb
    omega
  · let x := db+1-q
    have hx : x<ell := by dsimp [x]; omega
    have HD : db<L q := by unfold L; omega
    have HP := primary_offset q db HD
    change x*x≤primaryLoss q db at HP
    have HM := member_le prim (primaryLoss q) db hdb
    let start := q-1+x
    let len := ell-x
    have HB : start+len≤L q := by dsimp [start,len]; unfold L; omega
    have HT := total_mono (List.range' start len) (fun _=>q+ell)
      (fun t=>total extra (fun d=>extraMargin q d t)+tau t) (by
        intro t ht
        have HM := List.mem_range'_1.mp ht
        apply hthreshold t
        · intro d hd'
          have H := hmax d hd'
          dsimp [start,x] at HM
          omega
        · dsimp [start,len] at HM
          omega)
    rw [total_const,List.length_range'] at HT
    have Hsum := interval_budget q start len extra tau HB
    have Hsq := square_completion q ell x (by omega) (by omega)
    dsimp [len] at HT Hsum
    omega

#print axioms Fresh.total_swap
#print axioms Fresh.threshold_sum
#print axioms Fresh.interval_le
#print axioms Fresh.extra_margin_sum
#print axioms Fresh.interval_budget
#print axioms Fresh.square_completion
#print axioms Fresh.fresh_rank
end Fresh

import Std
namespace SeedRank

def L (q : Nat) : Nat := 2*q-1
def cutoff (q : Nat) : Nat := (3*q-3)/2

def dist (x y : Nat) : Nat := (x-y)+(y-x)
def primaryLoss (q d : Nat) : Nat :=
  if d<L q then dist (d+1) q * dist (d+1) q else q*q
def extraLoss (q d : Nat) : Nat :=
  if d<L q then (L q-d-1)*(L q-d) else 0
def included (q d : Nat) : Nat :=
  if d≤cutoff q then min q (d+1) else 0
def primaryCharge (q d : Nat) : Nat := q-included q d
def extraCharge (q d : Nat) : Nat :=
  if d≤cutoff q then L q-min q (d+1) else 0

def total (xs : List Nat) (f : Nat→Nat) : Nat := (xs.map f).sum

private theorem total_mono (xs : List Nat) (f g : Nat→Nat)
    (h : ∀ d∈xs, f d≤g d) : total xs f≤total xs g := by
  induction xs with
  | nil => exact Nat.le_refl 0
  | cons d ds ih =>
    change f d+total ds f≤g d+total ds g
    exact Nat.add_le_add (h d (by simp)) (ih (fun x hx=>h x (by simp [hx])))

private theorem total_add (xs : List Nat) (f g : Nat→Nat) :
    total xs (fun d=>f d+g d)=total xs f+total xs g := by
  induction xs with
  | nil => rfl
  | cons d ds ih =>
    change f d+g d+total ds (fun x=>f x+g x)=f d+total ds f+(g d+total ds g)
    rw [ih]
    omega

private theorem total_const (xs : List Nat) (a : Nat) :
    total xs (fun _=>a)=xs.length*a := by
  induction xs with
  | nil => simp [total]
  | cons d ds ih =>
    change a+total ds (fun _=>a)=(ds.length+1)*a
    rw [ih,Nat.add_mul,Nat.one_mul]
    omega

theorem primary_charge_le (q d : Nat) (hq : 3≤q) :
    primaryCharge q d≤primaryLoss q d := by
  have ht : cutoff q < L q := by unfold cutoff L; omega
  by_cases h : d≤cutoff q
  · have hd : d<L q := by omega
    unfold primaryCharge included primaryLoss
    rw [ite_eq_left h,ite_eq_left hd]
    by_cases he : d+1≤q
    · rw [Nat.min_eq_right he]
      have H : q-(d+1)=dist (d+1) q := by unfold dist; omega
      rw [H]
      let x := dist (d+1) q
      change x≤x*x
      by_cases HX : x=0
      · simp [HX]
      · have HH := Nat.mul_le_mul_right x (show 1≤x by omega)
        simpa using HH
    · rw [Nat.min_eq_left (by omega),Nat.sub_self]
      exact Nat.zero_le _
  · unfold primaryCharge included primaryLoss
    rw [ite_eq_right h,Nat.sub_zero]
    by_cases hd : d<L q
    · rw [ite_eq_left hd]
      let x := dist (d+1) q
      have HX : 2≤x ∧ q≤2*x := by
        unfold cutoff at h
        dsimp [x,dist]
        omega
      have HH := Nat.mul_le_mul_right x HX.1
      exact Nat.le_trans HX.2 HH
    · rw [ite_eq_right hd]
      have HH := Nat.mul_le_mul_right q (show 1≤q by omega)
      simpa using HH

theorem extra_charge_le (q d : Nat) (hq : 3≤q) :
    extraCharge q d≤extraLoss q d := by
  have ht : cutoff q < L q := by unfold cutoff L; omega
  by_cases h : d≤cutoff q
  · have hd : d<L q := by omega
    unfold extraCharge extraLoss
    rw [ite_eq_left h,ite_eq_left hd]
    by_cases he : d+1≤q
    · rw [Nat.min_eq_right he]
      have H : L q-(d+1)=L q-d-1 := by omega
      rw [H]
      have HH := Nat.mul_le_mul_left (L q-d-1) (show 1≤L q-d by omega)
      simpa using HH
    · rw [Nat.min_eq_left (by omega)]
      let y := L q-d-1
      have HY : 1≤y ∧ q-1≤2*y := by
        unfold cutoff at h
        dsimp [y,L]
        omega
      have HH := Nat.mul_le_mul_left y (show 2≤L q-d by omega)
      have HE : L q-q=q-1 := by unfold L; omega
      rw [HE]
      change q-1≤y*(L q-d)
      have H2 : 2*y≤y*(L q-d) := by simpa [Nat.mul_comm] using HH
      exact Nat.le_trans HY.2 H2
  · unfold extraCharge
    rw [ite_eq_right h]
    exact Nat.zero_le _

theorem primary_account (q : Nat) (ds : List Nat) :
    total ds (included q)+total ds (primaryCharge q)=ds.length*q := by
  rw [← total_add,← total_const ds q]
  apply Nat.le_antisymm <;> apply total_mono <;> intro d hd <;>
    have H : included q d≤q := by unfold included; split <;> omega
  all_goals unfold primaryCharge; omega

/-- Exact local q-seed rank deficit from (4) and the additive form of
(6). Polynomial and coefficient-span rank facts giving (6) are inputs;
the per-column charge inequalities and their finite sum are proved here. -/
theorem rank_loss (q b R delta tau tauCut : Nat) (prim extra : List Nat)
    (hq : 3≤q) (hprim : prim.length=b)
    (h6 : total prim (included q)≤R+total extra (extraCharge q)+tauCut)
    (h4 : delta=total prim (primaryLoss q)+total extra (extraLoss q)+tau)
    (htau : tauCut≤tau) : b*q-R≤delta := by
  have HA := primary_account q prim
  rw [hprim] at HA
  have H1 := total_mono prim (primaryCharge q) (primaryLoss q)
    (fun d _=>primary_charge_le q d hq)
  have H2 := total_mono extra (extraCharge q) (extraLoss q)
    (fun d _=>extra_charge_le q d hq)
  omega

#print axioms SeedRank.primary_charge_le
#print axioms SeedRank.extra_charge_le
#print axioms SeedRank.primary_account
#print axioms SeedRank.rank_loss
end SeedRank

import Std

/-!
Essential-sample inequality for an odd assignment of size L = 2q - 1.
The rank estimates using saturation and interpolation are external inputs.
The arithmetic proof below combines them without subtracting in Nat.
-/
namespace Essential

def L (q : Nat) : Nat := 2*q-1

def primaryLoss (q d : Nat) : Nat :=
  let diff := (d+1-q)+(q-(d+1))
  if d<L q then diff*diff else q*q

def extraLoss (q d : Nat) : Nat :=
  if d<L q then (L q-d-1)*(L q-d) else 0

def missing (h d : Nat) : Nat := if d≤h-2 then 0 else h

def margin (q h d : Nat) : Nat := if d≤h-2 then L q-d-1 else 0

def total (xs : List Nat) (f : Nat → Nat) : Nat := (xs.map f).sum

private theorem total_mono (xs : List Nat) (f g : Nat → Nat)
    (H : ∀ d, f d≤g d) : total xs f≤total xs g := by
  induction xs with
  | nil => exact Nat.le_refl 0
  | cons d ds ih => exact Nat.add_le_add (H d) ih

theorem missing_le (q l h d : Nat)
    (hh : h=q+l) (hl : l≤q-1) (hs : h≤l*l) :
    missing h d≤primaryLoss q d := by
  unfold missing
  split
  · exact Nat.zero_le _
  · rename_i hd
    unfold primaryLoss
    dsimp only
    split
    · have le : l≤(d+1-q)+(q-(d+1)) := by omega
      exact Nat.le_trans hs (Nat.mul_le_mul le le)
    · have le : l≤q := by omega
      exact Nat.le_trans hs (Nat.mul_le_mul le le)

theorem margin_le (q h d : Nat) (hh : 2≤h) (hL : h≤L q) :
    margin q h d≤extraLoss q d := by
  unfold margin
  split
  · rename_i hd
    have hx : d<L q := by omega
    unfold extraLoss
    rw [ite_eq_left hx]
    have H := Nat.mul_le_mul_left (L q-d-1) (show 1≤L q-d by omega)
    simpa using H
  · exact Nat.zero_le _

/-- D is the span dimension, N the threshold count, B the primary
coefficient capacity and P the sum of the essential quotient dimensions. -/
theorem essential_loss (q l h D N B P delta tau tauCut : Nat)
    (prim extra : List Nat) (hq : 3≤q) (hh : h=q+l)
    (hl : l≤q-1) (hs : h≤l*l)
    (hspan : D≤B+total prim (missing h))
    (hprefix : B≤N+total extra (margin q h)+tauCut)
    (hinterp : N+P≤D)
    (hdecomp : delta=total prim (primaryLoss q)+total extra (extraLoss q)+tau)
    (htau : tauCut≤tau) : P≤delta := by
  have hL : h≤L q := by unfold L; omega
  have H1 := total_mono prim (missing h) (primaryLoss q)
    (fun d => missing_le q l h d hh hl hs)
  have H2 := total_mono extra (margin q h) (extraLoss q)
    (fun d => margin_le q h d (by omega) hL)
  omega

#print axioms Essential.missing_le
#print axioms Essential.margin_le
#print axioms Essential.essential_loss
end Essential

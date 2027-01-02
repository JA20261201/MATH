import Std

namespace Packing

/- The optional increments are spent before enlarging the two spaces.
   We choose a maximum available old rank, then allocate the remaining
   forward arrows across the three permissible types of new pairs. -/
theorem extend (a b m p0 t w P : Nat)
    (ha : p0+t+m ≤ a) (hb : p0+t+m ≤ b)
    (wa : a ≤ w) (wb : b ≤ w) (low : p0 ≤ P)
    (cap : P+m ≤ w) (sum : a+b+P ≤ 2*w+p0+t) :
    ∃ p k i j l : Nat,
      p = min P (p0+t) ∧ p0 ≤ p ∧ p ≤ p0+t ∧
      p+k=P ∧ i+j+l=k ∧
      i≤a-p-m ∧ j≤b-p-m ∧ j+l≤w-a ∧ i+l≤w-b := by
  by_cases h : P ≤ p0+t
  · exact ⟨P,0,0,0,0,by simp [Nat.min_eq_left h],low,h,by simp,by simp,
      Nat.zero_le _,Nat.zero_le _,by simp,by simp⟩
  · let p := p0+t
    let k := P-p
    let i := min k (min (a-p-m) (w-b))
    let j := min (k-i) (min (b-p-m) (w-a))
    let l := k-i-j
    have pk : p+k=P := by dsimp [p,k]; omega
    have ia : i ≤ a-p-m := by
      dsimp [i]
      exact Nat.le_trans (Nat.min_le_right ..) (Nat.min_le_left ..)
    have ib : i ≤ w-b := by
      dsimp [i]
      exact Nat.le_trans (Nat.min_le_right ..) (Nat.min_le_right ..)
    have ik : i ≤ k := Nat.min_le_left ..
    have jb : j ≤ b-p-m := by
      dsimp [j]
      exact Nat.le_trans (Nat.min_le_right ..) (Nat.min_le_left ..)
    have ja : j ≤ w-a := by
      dsimp [j]
      exact Nat.le_trans (Nat.min_le_right ..) (Nat.min_le_right ..)
    have jk : j ≤ k-i := Nat.min_le_left ..
    have il : i+l≤w-b := by
      have h1 : k-j ≤ w-b := by
        dsimp [j]
        omega
      dsimp [l]
      omega
    have jl : j+l≤w-a := by
      have h1 : k-i ≤ w-a := by
        dsimp [i]
        omega
      dsimp [l]
      omega
    exact ⟨p,k,i,j,l,by dsimp [p];omega,by dsimp [p];omega,
      Nat.le_refl _,pk,by dsimp [l];omega,ia,jb,jl,il⟩

theorem necessary (a b m p0 t w P p k i j l : Nat)
    (_ha : p0+t+m ≤ a) (hb : p0+t+m ≤ b)
    (wa : a ≤ w) (wb : b ≤ w)
    (pmin : p0≤p) (pmax : p≤p0+t)
    (pk : p+k=P) (count : i+j+l=k)
    (_ia : i≤a-p-m) (jb : j≤b-p-m)
    (ja : j+l≤w-a) (ib : i+l≤w-b) :
    p0≤P ∧ P+m≤w ∧ a+b+P≤2*w+p0+t := by
  omega

end Packing
#print axioms Packing.extend
#print axioms Packing.necessary

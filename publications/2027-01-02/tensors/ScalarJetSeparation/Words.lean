import Std
namespace SeparationWords

def letter (d : Nat) : Nat := d%2
def baseBlock (g d : Nat) : Nat := letter (if d<g then d else d+1)
def base (a g p : Nat) : Nat := baseBlock g (p/a)

/-- Block-coordinate description of the near word: insert one copy of
the deleted block letter and remove one from block l. For g<l the
displaced position is the first of each intervening output block; for
l<g it is the last. Other coordinates retain the base block letter. -/
def exceptional (a g l d o : Nat) : Prop :=
  (g<l ∧ g≤d ∧ d<l ∧ o=0) ∨ (l<g ∧ l≤d ∧ d<g ∧ o=a-1)

def nearBlock (a g l d o : Nat) : Nat :=
  if g<l ∧ g≤d ∧ d<l ∧ o=0 then letter d
  else if l<g ∧ l≤d ∧ d<g ∧ o=a-1 then letter (d+1)
  else baseBlock g d

def near (a g l p : Nat) : Nat := nearBlock a g l (p/a) (p%a)

theorem letter_adjacent (d : Nat) : letter d ≠ letter (d+1) := by
  unfold letter
  omega

theorem block_change (a g l d o : Nat) :
    nearBlock a g l d o ≠ baseBlock g d ↔ exceptional a g l d o := by
  unfold nearBlock exceptional
  by_cases h : g<l ∧ g≤d ∧ d<l ∧ o=0
  · have hd : ¬d<g := by omega
    simp [h,baseBlock,hd,letter_adjacent]
  · by_cases hh : l<g ∧ l≤d ∧ d<g ∧ o=a-1
    · have hd : d<g := hh.2.2.1
      rw [ite_eq_right h,ite_eq_left hh,baseBlock,ite_eq_left hd]
      exact ⟨fun _=>Or.inr hh,fun _=>Ne.symm (letter_adjacent d)⟩
    · simp [h,hh]

theorem one_per_block (a g l d x y : Nat)
    (hx : nearBlock a g l d x ≠ baseBlock g d)
    (hy : nearBlock a g l d y ≠ baseBlock g d) : x=y := by
  have H := (block_change a g l d x).mp hx
  have HH := (block_change a g l d y).mp hy
  unfold exceptional at H HH
  rcases H with H|H <;> rcases HH with HH|HH <;> omega

theorem coords (a d o : Nat) (ha : 0<a) (ho : o<a) :
    (d*a+o)/a=d ∧ (d*a+o)%a=o := by
  rw [Nat.mul_comm d a,Nat.mul_add_div ha,Nat.mul_add_mod,Nat.div_eq_of_lt ho,Nat.mod_eq_of_lt ho]
  simp

theorem near_coord (a g l d o : Nat) (ha : 0<a) (ho : o<a) :
    near a g l (d*a+o)=nearBlock a g l d o := by
  obtain ⟨H,HH⟩ := coords a d o ha ho
  simp [near,H,HH]

theorem base_coord (a g d o : Nat) (ha : 0<a) (ho : o<a) :
    base a g (d*a+o)=baseBlock g d := by
  simp [base,(coords a d o ha ho).1]

theorem exact_change (a g l d o : Nat) (ha : 0<a) (ho : o<a) :
    near a g l (d*a+o) ≠ base a g (d*a+o) ↔ exceptional a g l d o := by
  rw [near_coord a g l d o ha ho,base_coord a g d o ha ho,block_change]

theorem different_base_block (g t : Nat) (hne : g≠t) :
    baseBlock g (min g t) ≠ baseBlock t (min g t) := by
  by_cases h : g<t
  · rw [Nat.min_eq_left (by omega)]
    simp [baseBlock,h,Ne.symm (letter_adjacent g)]
  · have ht : t<g := by omega
    rw [Nat.min_eq_right (by omega)]
    simp [baseBlock,ht,letter_adjacent t]

private theorem position_lt (a b d o : Nat) (hd : d<b) (ho : o<a) :
    d*a+o<a*b := by
  have H := Nat.mul_le_mul_right a (show d+1≤b by omega)
  rw [Nat.add_mul,Nat.one_mul] at H
  rw [Nat.mul_comm a b]
  omega

/-- Against any different deletion word, there are two distinct valid
coordinates in a single output block where the near word differs. -/
theorem different_deletion (a b g l t : Nat) (ha : 3≤a)
    (hg : g≤b) (ht : t≤b) (hne : g≠t) :
    ∃ p q : Nat, p<a*b ∧ q<a*b ∧ p≠q ∧
      near a g l p ≠ base a t p ∧ near a g l q ≠ base a t q := by
  let d := min g t
  have hd : d<b := by
    unfold d
    by_cases h : g<t
    · rw [Nat.min_eq_left (by omega)]; omega
    · rw [Nat.min_eq_right (by omega)]; omega
  have HB := different_base_block g t hne
  change baseBlock g d ≠ baseBlock t d at HB
  let x := if g<l then 1 else 0
  let y := x+1
  have hx : x<a := by dsimp [x]; split <;> omega
  have hy : y<a := by dsimp [y,x]; split <;> omega
  have hnotx : ¬ exceptional a g l d x := by
    unfold exceptional x
    split <;> omega
  have hnoty : ¬ exceptional a g l d y := by
    unfold exceptional y x
    split <;> omega
  have Hx : nearBlock a g l d x = baseBlock g d :=
    Classical.byContradiction (fun h=>hnotx ((block_change a g l d x).mp h))
  have Hy : nearBlock a g l d y = baseBlock g d :=
    Classical.byContradiction (fun h=>hnoty ((block_change a g l d y).mp h))
  refine ⟨d*a+x,d*a+y,position_lt a b d x hd hx,position_lt a b d y hd hy,by dsimp [y]; omega,?_,?_⟩
  · rw [near_coord a g l d x (by omega) hx,base_coord a t d x (by omega) hx,Hx]
    exact HB
  · rw [near_coord a g l d y (by omega) hy,base_coord a t d y (by omega) hy,Hy]
    exact HB

/-- Against its own deletion word, a nonadjacent transfer differs at
the exceptional position of each of two distinct intervening blocks. -/
theorem nonadjacent (a b g l : Nat) (ha : 1≤a) (hg : g≤b) (hl : l≤b)
    (hs : g+1<l ∨ l+1<g) :
    ∃ p q : Nat, p<a*b ∧ q<a*b ∧ p≠q ∧
      near a g l p ≠ base a g p ∧ near a g l q ≠ base a g q := by
  have hapos : 0<a := by omega
  rcases hs with H|H
  · refine ⟨g*a+0,(g+1)*a+0,position_lt a b g 0 (by omega) hapos,
      position_lt a b (g+1) 0 (by omega) hapos,?_,?_,?_⟩
    · rw [Nat.add_mul,Nat.one_mul]; omega
    · exact (exact_change a g l g 0 hapos hapos).mpr (by unfold exceptional; omega)
    · exact (exact_change a g l (g+1) 0 hapos hapos).mpr (by unfold exceptional; omega)
  · have ho : a-1<a := by omega
    refine ⟨l*a+(a-1),(l+1)*a+(a-1),position_lt a b l (a-1) (by omega) ho,
      position_lt a b (l+1) (a-1) (by omega) ho,?_,?_,?_⟩
    · rw [Nat.add_mul,Nat.one_mul]; omega
    · exact (exact_change a g l l (a-1) hapos ho).mpr (by unfold exceptional; omega)
    · exact (exact_change a g l (l+1) (a-1) hapos ho).mpr (by unfold exceptional; omega)

#print axioms SeparationWords.block_change
#print axioms SeparationWords.one_per_block
#print axioms SeparationWords.exact_change
#print axioms SeparationWords.different_deletion
#print axioms SeparationWords.nonadjacent
end SeparationWords

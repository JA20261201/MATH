import CHCutTest

/-!
# Exclusions for seven pairs of interior orders

The parameters of each test are the two interior degrees followed by
the degrees inside the fibers. At orders 40 and 35 the two test rows
are each feasible separately, but give incompatible bounds on T.
-/

namespace CH.Remainder

theorem reject_40_35 : ¬ CutTest 13 11 1 1 := by
  rintro ⟨T,top,_,⟨b,d,x,y,sink⟩,⟨e,B,D,X,Y,row,avg⟩⟩
  have low : 82 ≤ T := by
    clear row avg
    dsimp only [CutRow] at sink
    omega
  clear sink
  dsimp only [CutRow] at row
  have small : D ≤ 5 := by omega
  omega

theorem reject_28_50 : ¬ CutTest 9 16 1 1 := by
  rintro ⟨T,top,_,⟨b,d,x,y,row⟩,_⟩
  dsimp only [CutRow] at row
  omega

theorem reject_40_44 : ¬ CutTest 13 14 1 3 := by
  rintro ⟨T,top,lower,_⟩
  have := lower (by omega)
  omega

theorem reject_52_32 : ¬ CutTest 17 10 1 2 := by
  rintro ⟨T,top,lower,_,⟨e,b,d,x,y,row,avg⟩⟩
  have := lower (by omega)
  clear lower
  dsimp only [CutRow] at row
  omega

theorem reject_52_35 : ¬ CutTest 17 11 1 1 := by
  rintro ⟨T,top,_,⟨b,d,x,y,row⟩,_⟩
  dsimp only [CutRow] at row
  omega

theorem reject_40_50 : ¬ CutTest 13 16 1 1 := by
  rintro ⟨T,top,_,⟨b,d,x,y,row⟩,_⟩
  dsimp only [CutRow] at row
  omega

theorem reject_40_32 : ¬ CutTest 13 10 1 2 := by
  rintro ⟨T,top,lower,_,⟨e,b,d,x,y,row,avg⟩⟩
  have := lower (by omega)
  clear lower
  dsimp only [CutRow] at row
  by_cases small : b ≤ 12
  · have lo : 11 ≤ d := by omega
    have strict : d+y ≤ 23 := by omega
    omega
  omega

end CH.Remainder

#print axioms CH.Remainder.reject_40_35
#print axioms CH.Remainder.reject_28_50
#print axioms CH.Remainder.reject_40_44
#print axioms CH.Remainder.reject_52_32
#print axioms CH.Remainder.reject_52_35
#print axioms CH.Remainder.reject_40_50
#print axioms CH.Remainder.reject_40_32

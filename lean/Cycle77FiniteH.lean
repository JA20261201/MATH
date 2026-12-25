import Lean
-- Conditional arithmetic from the N20 and finite-residual cover premises.
namespace Cycle77FiniteH

theorem exclude_26_27 (H R d : Int)
    (hd : 0<d) (hR : R=16*H-d) (hp : 20*d<H) (hH : 26≤H)
    (h26 : H=26 → R≠415) (h27 : H=27 → R≠431) : 28≤H := by
  by_cases h : H=26
  · have hne := h26 h
    omega
  · by_cases h' : H=27
    · have hne := h27 h'
      omega
    · omega

theorem high_floor (h g H d : Int) (hd : 0<d) (hh : h=g+H)
    (hH : 28≤H)
    (ha : 15823069338*d≤41992313600*g-10591534669*h) :
    38≤h ∧ 10≤g := by omega

theorem exact_thirty_seven (k h e : Int) (hk : 0≤k) (hmax : k≤37)
    (hcount : k≤h) (hfloor : 1596330*h≤100000*e)
    (hpos : e<16*h → 38≤h) : 16*k≤e := by
  by_cases he : e<16*h
  · have h38 := hpos he
    omega
  · omega

theorem first_profile (h g H d v : Int) (hd : 0<d) (hv : 0≤v)
    (hh : h=g+H) (hH : 28≤H) (h38 : h=38)
    (hp : 660*d+319*v<33*H)
    (ha : 15823069338*d≤41992313600*g-10591534669*h) :
    g=10 ∧ H=28 ∧ d=1 ∧ v=0 := by omega

theorem residual_floor (H R d : Int) (hd : 0<d) (hH : 28≤H)
    (hR : R=16*H-d) (hp : 20*d<H) : 447≤R := by omega

end Cycle77FiniteH
#print axioms Cycle77FiniteH.exclude_26_27
#print axioms Cycle77FiniteH.high_floor
#print axioms Cycle77FiniteH.exact_thirty_seven
#print axioms Cycle77FiniteH.first_profile
#print axioms Cycle77FiniteH.residual_floor

import Lean
-- Conditional arithmetic from prior N20 analytic transfer and exact finite
-- H=23,24,25 exclusion receipts, not a Lean replay of those interval predicates.
namespace Cycle76FiniteH

theorem exclude_23 (H R d : Int)
    (hd : 0<d) (hR : R=16*H-d) (hp : 20*d<H) (hH : 23≤H)
    (h23 : H=23 → R≠367) : 24≤H := by
  by_cases h : H=23
  · have hne := h23 h
    omega
  · omega

theorem exclude_24_25 (H R d : Int)
    (hd : 0<d) (hR : R=16*H-d) (hp : 20*d<H) (hH : 24≤H)
    (h24 : H=24 → R≠383) (h25 : H=25 → R≠399) : 26≤H := by
  by_cases h : H=24
  · have hne := h24 h
    omega
  · by_cases h' : H=25
    · have hne := h25 h'
      omega
    · omega

theorem high_floor (h g H d : Int) (hd : 0<d) (hh : h=g+H)
    (hH : 26≤H)
    (ha : 15823069338*d≤41992313600*g-10591534669*h) :
    36≤h ∧ 10≤g := by omega

theorem exact_thirty_five (k h e : Int) (hk : 0≤k) (hmax : k≤35)
    (hcount : k≤h) (hfloor : 1596330*h≤100000*e)
    (hpos : e<16*h → 36≤h) : 16*k≤e := by
  by_cases he : e<16*h
  · have h36 := hpos he
    omega
  · omega

theorem first_profile (h g H d v : Int) (hd : 0<d) (hv : 0≤v)
    (hh : h=g+H) (hH : 26≤H) (h36 : h=36)
    (hp : 660*d+319*v<33*H)
    (ha : 15823069338*d≤41992313600*g-10591534669*h) :
    g=10 ∧ H=26 ∧ d=1 ∧ v=0 := by omega

theorem residual_floor (H R d : Int) (hd : 0<d) (hH : 26≤H)
    (hR : R=16*H-d) (hp : 20*d<H) : 415≤R := by omega

end Cycle76FiniteH
#print axioms Cycle76FiniteH.exclude_23
#print axioms Cycle76FiniteH.exclude_24_25
#print axioms Cycle76FiniteH.high_floor
#print axioms Cycle76FiniteH.exact_thirty_five
#print axioms Cycle76FiniteH.first_profile
#print axioms Cycle76FiniteH.residual_floor

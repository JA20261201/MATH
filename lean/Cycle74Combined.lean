import Lean

-- Conditional arithmetic from the continuous N20 inequality and discrete
-- H=21,D=1 exclusion. The interval predicates are not formalized here.
namespace Cycle74Combined

theorem gap21_excluded (H R d v : Int) (hd : 0<d) (hv : 0≤v)
    (hR : R=16*H-d) (hp : 660*d+319*v<33*H)
    (hex : H=21 → R≠335) : 22≤H ∧ 351≤R := by
  by_cases he : H=21
  · have hne := hex he
    omega
  · omega

theorem high_floor (h g H d : Int) (hd : 0<d) (hh : h=g+H)
    (hH : 22≤H)
    (ha : 15823069338*d≤41992313600*g-10591534669*h) :
    30≤h ∧ 8≤g := by omega

theorem exact_twenty_nine (k h e : Int) (hk : 0≤k) (hmax : k≤29)
    (hcount : k≤h) (hfloor : 1596330*h≤100000*e)
    (hpos : e<16*h → 30≤h) : 16*k≤e := by
  by_cases he : e<16*h
  · have h30 := hpos he
    omega
  · omega

theorem first_profile (h g H d v : Int) (hd : 0<d) (hv : 0≤v)
    (hh : h=g+H) (hH : 22≤H) (h30 : h=30)
    (hp : 660*d+319*v<33*H)
    (ha : 15823069338*d≤41992313600*g-10591534669*h) :
    g=8 ∧ H=22 ∧ d=1 ∧ v=0 := by omega

theorem nullity_eight_only (h g d : Int) (hd : 0<d)
    (hg : g=8) (hh : 30≤h)
    (ha : 15823069338*d≤41992313600*g-10591534669*h) : h=30 := by omega

theorem first_residual_profile (H R d v : Int) (hd : 0<d) (hv : 0≤v)
    (hH : 22≤H) (hR : R=16*H-d) (hRmax : R≤351)
    (hp : 660*d+319*v<33*H) : R=351 ∧ H=22 ∧ d=1 ∧ v=0 := by omega

end Cycle74Combined

#print axioms Cycle74Combined.gap21_excluded
#print axioms Cycle74Combined.high_floor
#print axioms Cycle74Combined.exact_twenty_nine
#print axioms Cycle74Combined.first_profile
#print axioms Cycle74Combined.nullity_eight_only
#print axioms Cycle74Combined.first_residual_profile

import Lean

-- Only integer deductions conditional on imported mathematical/computational
-- inequalities and the excluded discrete profile; no analytic proof is asserted.
namespace Cycle75Finite22

theorem exclude_first (H R d v : Int) (hd : 0<d) (hv : 0≤v)
    (hH : 22≤H) (hR : R=16*H-d) (hp : 660*d+319*v<33*H)
    (hex : H=22 → R≠351) : 23≤H ∧ 367≤R := by
  by_cases he : H=22
  · have hn := hex he
    omega
  · omega

theorem high_floor (h g H d : Int) (hd : 0<d) (hh : h=g+H) (hH : 23≤H)
    (ha : 15823069338*d≤41992313600*g-10591534669*h) : 32≤h ∧ 9≤g := by omega

theorem exact_thirty_one (k h e : Int) (hk : 0≤k) (hm : k≤31)
    (hc : k≤h) (hf : 1596330*h≤100000*e)
    (hp : e<16*h → 32≤h) : 16*k≤e := by
  by_cases he : e<16*h
  · have hn := hp he
    omega
  · omega

theorem first_profile (h g H d v : Int) (hd : 0<d) (hv : 0≤v)
    (hh : h=g+H) (hH : 23≤H) (hn : h=32) (hp : 660*d+319*v<33*H)
    (ha : 15823069338*d≤41992313600*g-10591534669*h) :
    g=9 ∧ H=23 ∧ d=1 ∧ v=0 := by omega

theorem first_residual_profile (H R d v : Int) (hd : 0<d) (hv : 0≤v)
    (hH : 23≤H) (hR : R=16*H-d) (hm : R≤367) (hp : 660*d+319*v<33*H) :
    R=367 ∧ H=23 ∧ d=1 ∧ v=0 := by omega

theorem nullity_nine_band (h g H d v : Int) (hd : 0<d) (hv : 0≤v)
    (hh : h=g+H) (hH : 23≤H) (hg : g=9) (hp : 660*d+319*v<33*H)
    (ha : 15823069338*d≤41992313600*g-10591534669*h) :
    32≤h ∧ h≤34 ∧ d=1 ∧ v=0 := by omega

end Cycle75Finite22

#print axioms Cycle75Finite22.exclude_first
#print axioms Cycle75Finite22.high_floor
#print axioms Cycle75Finite22.exact_thirty_one
#print axioms Cycle75Finite22.first_profile
#print axioms Cycle75Finite22.first_residual_profile
#print axioms Cycle75Finite22.nullity_nine_band

import Lean

-- Only integer consequences of the independently checked transfer exclusion.
-- The real interval forest, Smith transfer maps and previous spectral
-- reductions are written/computational inputs, not proved by this module.
namespace Yeo74Transfer20

theorem either_transfer (H R v x y d : Int) (hv : 0 ≤ v)
    (hd : d=16*H-R) (hx : 33*H+v ≤ x) (hy : 31*H+v ≤ y)
    (gap : 319*x<660*R ∨ 319*y<620*R) :
    660*d+319*v<33*H := by
  rcases gap with ha|hb <;> omega

theorem integer_profile (H d v : Int) (hv : 0 ≤ v)
    (hg : 660*d+319*v<33*H) : 20*d+1≤H := by omega

theorem quotient_rebate (H d v z : Int) (hz : 33*z≤319*v)
    (h : 660*d+319*v<33*H) : 20*d+z+1≤H := by omega

theorem energy_floor (g h d : Int)
    (hp : g+20*d+1≤h)
    (ha : 15823069338*d ≤ 41992313600*g-10591534669*h) :
    855669341338*d ≤ 31400778931*h-41992313600 := by omega

theorem scaled_floor (h e d : Int) (hh : 0 ≤ h) (hd : d=16*h-e)
    (hgap : 0<d → 855669341338*d≤31400778931*h-41992313600) :
    1596330*h≤100000*e := by
  by_cases hp : 0 < d
  · have hc := hgap hp
    omega
  · omega

theorem first_deficit (h d : Int) (hd : 0 < d)
    (ha : 855669341338*d≤31400778931*h-41992313600) : 29≤h := by omega

theorem exact_range (k h e : Int) (h1 : 0≤k) (h2 : k≤28) (hk : k≤h)
    (hn : e<16*h → 29≤h) (hf : 1596330*h≤100000*e) : 16*k≤e := by
  by_cases hz : e<16*h
  · have hmin := hn hz
    omega
  · omega

theorem first_residual (H R d v : Int) (hd : 0<d) (hv : 0≤v)
    (hr : R=16*H-d) (hp : 660*d+319*v<33*H) : 335≤R := by omega

theorem first_residual_profile (H R d v : Int) (hd : 0<d) (hv : 0≤v)
    (hr : R=16*H-d) (hR : R≤335)
    (hp : 660*d+319*v<33*H) : R=335 ∧ H=21 ∧ d=1 ∧ v=0 := by omega


theorem nullity_floor (g h d : Int) (hd : 0<d)
    (hp : g+20*d+1≤h)
    (ha : 15823069338*d≤41992313600*g-10591534669*h) : 8≤g := by omega
theorem first_profile (g h H d v : Int) (hh : h=29) (hg : H=h-g)
    (hd : 0<d) (hv : 0≤v) (hp : 660*d+319*v<33*H)
    (ha : 15823069338*d≤41992313600*g-10591534669*h) :
    d=1 ∧ g=8 ∧ H=21 ∧ v=0 := by omega
theorem positive_rebate_barriers (g h H d v R : Int) (hv : 0<v) (hd : 0<d)
    (hH : H=h-g) (hR : R=16*H-d)
    (gap : 660*d+319*v<33*H)
    (aff : 15823069338*d≤41992313600*g-10591534669*h) :
    41≤h ∧ 11≤g ∧ 479≤R := by omega
end Yeo74Transfer20
#print axioms Yeo74Transfer20.either_transfer
#print axioms Yeo74Transfer20.integer_profile
#print axioms Yeo74Transfer20.quotient_rebate
#print axioms Yeo74Transfer20.energy_floor
#print axioms Yeo74Transfer20.scaled_floor
#print axioms Yeo74Transfer20.first_deficit
#print axioms Yeo74Transfer20.exact_range
#print axioms Yeo74Transfer20.first_residual
#print axioms Yeo74Transfer20.first_residual_profile
#print axioms Yeo74Transfer20.nullity_floor
#print axioms Yeo74Transfer20.first_profile
#print axioms Yeo74Transfer20.positive_rebate_barriers

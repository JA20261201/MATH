import Lean

-- Only integer consequences of the independently checked transfer exclusion.
-- The real interval forest, Smith transfer maps and previous spectral
-- reductions are written/computational inputs, not proved by this module.
namespace YeoCycle72Continuous

theorem either_transfer (H R v x y d : Int) (hv : 0 ≤ v)
    (hd : d=16*H-R) (hx : 33*H+v ≤ x) (hy : 31*H+v ≤ y)
    (gap : 127*x<264*R ∨ 127*y<248*R) :
    264*d+127*v<33*H := by
  rcases gap with ha|hb <;> omega

theorem integer_profile (H d v : Int) (hv : 0 ≤ v)
    (hg : 264*d+127*v<33*H) : 8*d+1≤H := by omega

theorem quotient_rebate (H d v z : Int) (hz : 33*z≤127*v)
    (h : 264*d+127*v<33*H) : 8*d+z+1≤H := by omega

theorem energy_floor (g h d : Int)
    (hp : g+8*d+1≤h)
    (ha : 15823069338*d ≤ 41992313600*g-10591534669*h) :
    351761578138*d ≤ 31400778931*h-41992313600 := by omega

theorem scaled_floor (h e d : Int) (hh : 0 ≤ h) (hd : d=16*h-e)
    (hgap : 0<d → 351761578138*d≤31400778931*h-41992313600) :
    1591073*h≤100000*e := by
  by_cases hp : 0 < d
  · have hc := hgap hp
    omega
  · omega

theorem first_deficit (h d : Int) (hd : 0 < d)
    (ha : 351761578138*d≤31400778931*h-41992313600) : 13≤h := by omega

theorem twelve (k h e : Int) (h1 : 0≤k) (h2 : k≤12) (hk : k≤h)
    (hn : e<16*h → 13≤h) (hf : 1591073*h≤100000*e) : 16*k≤e := by
  by_cases hz : e<16*h
  · have hmin := hn hz
    omega
  · omega

theorem nullity_three (g h d : Int) (hg : g≤3) (hd : 0<d)
    (hp : g+8*d+1≤h)
    (ha : 15823069338*d ≤ 41992313600*g-10591534669*h) : False := by omega

end YeoCycle72Continuous

#print axioms YeoCycle72Continuous.either_transfer
#print axioms YeoCycle72Continuous.integer_profile
#print axioms YeoCycle72Continuous.quotient_rebate
#print axioms YeoCycle72Continuous.energy_floor
#print axioms YeoCycle72Continuous.scaled_floor
#print axioms YeoCycle72Continuous.first_deficit
#print axioms YeoCycle72Continuous.twelve
#print axioms YeoCycle72Continuous.nullity_three

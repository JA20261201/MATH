import Lean

-- Only integer consequences of the independently checked transfer exclusion.
-- The real interval forest, Smith transfer maps and previous spectral
-- reductions are written/computational inputs, not proved by this module.
namespace Yeo74Transfer16

theorem either_transfer (H R v x y d : Int) (hv : 0 ≤ v)
    (hd : d=16*H-R) (hx : 33*H+v ≤ x) (hy : 31*H+v ≤ y)
    (gap : 255*x<528*R ∨ 255*y<496*R) :
    528*d+255*v<33*H := by
  rcases gap with ha|hb <;> omega

theorem integer_profile (H d v : Int) (hv : 0 ≤ v)
    (hg : 528*d+255*v<33*H) : 16*d+1≤H := by omega

theorem quotient_rebate (H d v z : Int) (hz : 33*z≤255*v)
    (h : 528*d+255*v<33*H) : 16*d+z+1≤H := by omega

theorem energy_floor (g h d : Int)
    (hp : g+16*d+1≤h)
    (ha : 15823069338*d ≤ 41992313600*g-10591534669*h) :
    687700086938*d ≤ 31400778931*h-41992313600 := by omega

theorem scaled_floor (h e d : Int) (hh : 0 ≤ h) (hd : d=16*h-e)
    (hgap : 0<d → 687700086938*d≤31400778931*h-41992313600) :
    1595433*h≤100000*e := by
  by_cases hp : 0 < d
  · have hc := hgap hp
    omega
  · omega

theorem first_deficit (h d : Int) (hd : 0 < d)
    (ha : 687700086938*d≤31400778931*h-41992313600) : 24≤h := by omega

theorem exact_range (k h e : Int) (h1 : 0≤k) (h2 : k≤23) (hk : k≤h)
    (hn : e<16*h → 24≤h) (hf : 1595433*h≤100000*e) : 16*k≤e := by
  by_cases hz : e<16*h
  · have hmin := hn hz
    omega
  · omega

theorem first_residual (H R d v : Int) (hd : 0<d) (hv : 0≤v)
    (hr : R=16*H-d) (hp : 528*d+255*v<33*H) : 271≤R := by omega

theorem first_residual_profile (H R d v : Int) (hd : 0<d) (hv : 0≤v)
    (hr : R=16*H-d) (hR : R≤271)
    (hp : 528*d+255*v<33*H) : R=271 ∧ H=17 ∧ d=1 ∧ v=0 := by omega


theorem nullity_floor (g h d : Int) (hd : 0<d)
    (hp : g+16*d+1≤h)
    (ha : 15823069338*d≤41992313600*g-10591534669*h) : 7≤g := by omega
theorem first_profile (g h H d v : Int) (hh : h=24) (hg : H=h-g)
    (hd : 0<d) (hv : 0≤v) (hp : 528*d+255*v<33*H)
    (ha : 15823069338*d≤41992313600*g-10591534669*h) :
    d=1 ∧ g=7 ∧ H=17 ∧ v=0 := by omega
theorem positive_rebate_barriers (g h H d v R : Int) (hv : 0<v) (hd : 0<d)
    (hH : H=h-g) (hR : R=16*H-d)
    (gap : 528*d+255*v<33*H)
    (aff : 15823069338*d≤41992313600*g-10591534669*h) :
    33≤h ∧ 9≤g ∧ 383≤R := by omega
end Yeo74Transfer16
#print axioms Yeo74Transfer16.either_transfer
#print axioms Yeo74Transfer16.integer_profile
#print axioms Yeo74Transfer16.quotient_rebate
#print axioms Yeo74Transfer16.energy_floor
#print axioms Yeo74Transfer16.scaled_floor
#print axioms Yeo74Transfer16.first_deficit
#print axioms Yeo74Transfer16.exact_range
#print axioms Yeo74Transfer16.first_residual
#print axioms Yeo74Transfer16.first_residual_profile
#print axioms Yeo74Transfer16.nullity_floor
#print axioms Yeo74Transfer16.first_profile
#print axioms Yeo74Transfer16.positive_rebate_barriers

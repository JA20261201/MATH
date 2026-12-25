import Lean

-- Only integer consequences of the independently checked transfer exclusion.
-- The real interval forest, Smith transfer maps and previous spectral
-- reductions are written/computational inputs, not proved by this module.
namespace YeoCycle73Twelve

theorem either_transfer (H R v x y d : Int) (hv : 0 ≤ v)
    (hd : d=16*H-R) (hx : 33*H+v ≤ x) (hy : 31*H+v ≤ y)
    (gap : 191*x<396*R ∨ 191*y<372*R) :
    396*d+191*v<33*H := by
  rcases gap with ha|hb <;> omega

theorem integer_profile (H d v : Int) (hv : 0 ≤ v)
    (hg : 396*d+191*v<33*H) : 12*d+1≤H := by omega

theorem quotient_rebate (H d v z : Int) (hz : 33*z≤191*v)
    (h : 396*d+191*v<33*H) : 12*d+z+1≤H := by omega

theorem energy_floor (g h d : Int)
    (hp : g+12*d+1≤h)
    (ha : 15823069338*d ≤ 41992313600*g-10591534669*h) :
    519730832538*d ≤ 31400778931*h-41992313600 := by omega

theorem scaled_floor (h e d : Int) (hh : 0 ≤ h) (hd : d=16*h-e)
    (hgap : 0<d → 519730832538*d≤31400778931*h-41992313600) :
    1593958*h≤100000*e := by
  by_cases hp : 0 < d
  · have hc := hgap hp
    omega
  · omega

theorem first_deficit (h d : Int) (hd : 0 < d)
    (ha : 519730832538*d≤31400778931*h-41992313600) : 18≤h := by omega

theorem seventeen (k h e : Int) (h1 : 0≤k) (h2 : k≤17) (hk : k≤h)
    (hn : e<16*h → 18≤h) (hf : 1593958*h≤100000*e) : 16*k≤e := by
  by_cases hz : e<16*h
  · have hmin := hn hz
    omega
  · omega

theorem nullity_four (g h d : Int) (hg : g≤4) (hd : 0<d)
    (hp : g+12*d+1≤h)
    (ha : 15823069338*d ≤ 41992313600*g-10591534669*h) : False := by omega

theorem first_profile (g h H d v : Int) (hh : h=18) (hg : H=h-g)
    (hd : 0<d) (hv : 0≤v) (hp : 396*d+191*v<33*H)
    (ha : 15823069338*d≤41992313600*g-10591534669*h) :
    d=1 ∧ g=5 ∧ H=13 ∧ v=0 := by omega

theorem nullity_five_only_profile (h H d v : Int) (hg : H=h-5)
    (hd : 0<d) (hv : 0≤v) (hp : 396*d+191*v<33*H)
    (ha : 15823069338*d≤41992313600*5-10591534669*h) :
    h=18 ∧ d=1 ∧ H=13 ∧ v=0 := by omega

theorem first_residual (H R d v : Int) (hd : 0<d) (hv : 0≤v)
    (hr : R=16*H-d) (hp : 396*d+191*v<33*H) : 207≤R := by omega

theorem residual_207_profile (H R d v : Int) (hd : 0<d) (hv : 0≤v)
    (hr : R=16*H-d) (hR : R≤207)
    (hp : 396*d+191*v<33*H) : R=207 ∧ H=13 ∧ d=1 ∧ v=0 := by omega

end YeoCycle73Twelve

#print axioms YeoCycle73Twelve.either_transfer
#print axioms YeoCycle73Twelve.integer_profile
#print axioms YeoCycle73Twelve.quotient_rebate
#print axioms YeoCycle73Twelve.energy_floor
#print axioms YeoCycle73Twelve.scaled_floor
#print axioms YeoCycle73Twelve.first_deficit
#print axioms YeoCycle73Twelve.seventeen
#print axioms YeoCycle73Twelve.nullity_four
#print axioms YeoCycle73Twelve.first_profile
#print axioms YeoCycle73Twelve.nullity_five_only_profile

#print axioms YeoCycle73Twelve.first_residual
#print axioms YeoCycle73Twelve.residual_207_profile

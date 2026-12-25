import Lean

-- Conditional integer deductions; no formalization of the analytic envelope,
-- q34 resources, or the group-theoretic subcritical reserve is claimed.
namespace YeoCycle72Deficit

theorem positive_profile (g h m s l delta : Int)
    (hh : h = g + s + m) (hm : 2 * delta + l < m) :
    g + s + l + 2 * delta + 1 ≤ h := by omega

theorem uniform_deficit (g h s l delta : Int)
    (hp : g + s + l + 2 * delta + 1 ≤ h)
    (ha : 15823069338 * delta ≤ 41992313600 * g - 10591534669 * h) :
    99807696538 * delta ≤ 31400778931 * h - 41992313600 * (s+l+1) := by omega

theorem scaled_uniform_floor (h e delta s l : Int)
    (hh : 0 ≤ h) (hs : 0 ≤ s) (hl : 0 ≤ l) (hd : delta = 16*h-e)
    (hu : 0 < delta →
      99807696538 * delta ≤ 31400778931 * h - 41992313600 * (s+l+1)) :
    1568538 * h ≤ 100000 * e := by
  by_cases hpos : 0 < delta
  · have hh' := hu hpos
    omega
  · omega

theorem small_nullity (g h m delta : Int)
    (hg : 0 ≤ g) (hg1 : g ≤ 1) (hm : m ≤ h-g)
    (hpos : 0 < delta) (hreserve : 2*delta < m)
    (hco : 15823069338 * delta ≤ 41992313600 * g - 10591534669 * h) :
    False := by omega

theorem nullity_two (h m delta : Int)
    (hm : m ≤ h-2) (hpos : 0 < delta) (hreserve : 2*delta < m)
    (hco : 15823069338 * delta ≤ 41992313600 * 2 - 10591534669 * h) :
    (h = 5 ∨ h = 6) ∧ delta = 1 := by omega

end YeoCycle72Deficit

#print axioms YeoCycle72Deficit.positive_profile
#print axioms YeoCycle72Deficit.uniform_deficit
#print axioms YeoCycle72Deficit.scaled_uniform_floor
#print axioms YeoCycle72Deficit.small_nullity
#print axioms YeoCycle72Deficit.nullity_two

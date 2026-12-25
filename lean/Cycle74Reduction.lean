import Lean

-- Conditional integer bookkeeping for the independently reviewed
-- minimal-representative, local clearing and all-block matching arguments.
namespace Cycle74Reduction

theorem boundary_budget (n D B U : Int)
    (hn : 12*n ≤ 12*D+11*B) (hb : B ≤ 3*D+U) :
    12*n ≤ 45*D+11*U := by omega

theorem sharpened_dimension (n D R U : Int)
    (hR : 0<R) (hu : 0≤U) (hs : 1000*D+12000*U < 28381*R)
    (hn : 12*n ≤ 45*D+11*U) : 100*n < 10643*R := by omega

theorem local_clearing (e e' h h' g g' : Int)
    (he : e'≤e) (hh : h≤h') (hg : g≤g') :
    e'-16*g'≤e-16*g ∧ 16*h-e≤16*h'-e' := by omega

theorem all_block_payment_bound (r saving paired overlap : Int)
    (hr : 0<r) (ho : 0≤overlap)
    (hp : paired≤15*r) (hs : saving≤paired-overlap) :
    saving<16*r := by omega

-- Transfer-gap and exact discrete R=271 exclusion are inputs.
theorem gap17_excluded (H d R : Int) (hd : 0<d) (hR : R=16*H-d)
    (hp : 16*d<H) (hn : H=17 → R≠271) :
    18≤H ∧ 287≤R := by
  by_cases he : H=17
  · have hne := hn he
    omega
  · omega

theorem next_high_count (h g H d : Int) (hd : 0<d) (hh : h=g+H)
    (hH : 18≤H)
    (ha : 15823069338*d≤41992313600*g-10591534669*h) :
    25≤h := by omega

theorem exact_twenty_four (k h e : Int) (hk : 0≤k) (hmax : k≤24)
    (hcount : k≤h) (hfloor : 1595433*h≤100000*e)
    (hpos : e<16*h → 25≤h) : 16*k≤e := by
  by_cases he : e<16*h
  · have h25 := hpos he
    omega
  · omega

end Cycle74Reduction

#print axioms Cycle74Reduction.boundary_budget
#print axioms Cycle74Reduction.sharpened_dimension
#print axioms Cycle74Reduction.local_clearing
#print axioms Cycle74Reduction.all_block_payment_bound
#print axioms Cycle74Reduction.gap17_excluded
#print axioms Cycle74Reduction.next_high_count
#print axioms Cycle74Reduction.exact_twenty_four

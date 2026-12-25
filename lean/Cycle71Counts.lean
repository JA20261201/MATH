import Std.Tactic
namespace Cycle71Counts

-- All spectral, graph and cofactor estimates are INPUTS, not proved here.
theorem forest_repayment (H c u g : Int) (hc : c ≤ H) (hu : u ≤ H)
    (hb : 11*g + 8 ≤ 24*H + 24*c + 19*u) : 11*g + 8 ≤ 67*H := by omega

theorem forest_size (K H c u g : Int) (hk : K = 5*g+1+H) (hc : c ≤ H)
    (hu : u ≤ H) (hb : 11*g+8 ≤ 24*H+24*c+19*u) :
    346*g+8 ≤ 67*(K-1) := by
  have := forest_repayment H c u g hc hu hb
  omega

theorem pure_forest_size (K g : Int) (hg : 1 ≤ g) (hk : 16*g ≤ K) :
    346*g+8 ≤ 67*(K-1) := by omega

theorem joint_cycle_budget (e h P : Int)
    (hj : 38577*h ≤ 2338*e+400*P) (he : e ≤ 16*h) :
    1169*h ≤ 400*P := by omega

theorem affine_envelope (e h g P K1 : Int)
    (hj : 38577*h ≤ 2338*e+400*P)
    (hc : 1750000*h+83903*P+16096*K1 ≤ 100000*e+1650000*g)
    (hk : 346*g ≤ 67*K1) :
    263760644077*h ≤ 15823069338*e + 41992313600*g := by omega

theorem strict_ratio (e h g : Int)
    (ha : 263760644077*h ≤ 15823069338*e + 41992313600*g)
    (hr : 3965*g ≤ 1000*h) (hh : 0 < h) : 16*h < e := by omega

theorem sum_envelopes (e h g e' h' g' : Int)
    (ha : 263760644077*h ≤ 15823069338*e + 41992313600*g)
    (hb : 263760644077*h' ≤ 15823069338*e' + 41992313600*g') :
    263760644077*(h+h') ≤ 15823069338*(e+e') + 41992313600*(g+g') := by omega

-- x = 10^6 B for integer-scaled applications; theta replaced by the lower bound 0.8.
theorem localized_cancellation (H J2 V a x : Int)
    (hx : 0 ≤ x)
    (h1 : 33*H ≤ J2+V)
    (h2 : 66*H ≤ 33*a+2*J2)
    (h3 : 1000000000*V + 800000000*a ≤ 2074*x) :
    33000000*H ≤ 1000000*J2+2*x := by omega

#print axioms forest_repayment
#print axioms forest_size
#print axioms pure_forest_size
#print axioms joint_cycle_budget
#print axioms affine_envelope
#print axioms strict_ratio
#print axioms sum_envelopes
#print axioms localized_cancellation
end Cycle71Counts

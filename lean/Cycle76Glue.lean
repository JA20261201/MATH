import Lean
-- Conditional integer bookkeeping for the independently reviewed two-sided
-- glue pairing, not a formalization of the determinant or lattice theorem.
namespace Cycle76Glue

theorem combined_budget (S O bJ bg I B I0 I0' D : Int)
    (hs : S+O=bJ+bg-I-B)
    (hl : bg-B≤I0) (hr : bg-B≤I0')
    (hp : I0+I0'≤I+D) :
    S+O≤bJ-bg+B+D := by omega

theorem exponent_cap (z c G : Nat)
    (hc : 1≤c) (hG : G<96)
    (hb : (2^z*(c+1))^2≤G) :
    z≤2 := by
  by_cases h : z≤2
  · exact h
  have hz : 3≤z := by omega
  have hp := Nat.pow_le_pow_right (by decide : 0<(2:Nat)) hz
  have ht : 2≤c+1 := by omega
  have hm := Nat.mul_le_mul hp ht
  have hm' : 16≤2^z*(c+1) := by simpa using hm
  have hs := Nat.pow_le_pow_left hm' 2
  have hs' : 256≤(2^z*(c+1))^2 := by simpa using hs
  omega

theorem w29_contradiction (R J S O x z : Int)
    (hJ : J=R+1) (hO : 0≤O) (hx : 0<x) (hz : z≤2)
    (hS : 2*R+x≤S) (hb : S+O≤2*J-4+z) : False := by omega

end Cycle76Glue
#print axioms Cycle76Glue.combined_budget
#print axioms Cycle76Glue.exponent_cap
#print axioms Cycle76Glue.w29_contradiction

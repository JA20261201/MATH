import Lean

-- Conditional arithmetic accompanying the multi-layer bordered Smith argument.
-- No claim of formalization of the Z₂ matrix elimination, cokernel lengths,
-- or spectral and cofactor inequalities.
namespace Cycle78Borders

theorem multilayer_bookkeeping (sg sc T V B Bsmall loss border L : Int)
    (hlen : sg+T≤sc+V+loss+border)
    (hbudget : B=Bsmall+loss+border) (hL : L=B+V) :
    sg+T+Bsmall≤sc+L := by omega

theorem two_layer (g c j j2 L : Int)
    (h : 2*g+j+j2≤2*c+L) :
    2*(g-c)+j+j2≤L := by omega

theorem packet_count_32 (R x j j2 : Int)
    (hS : 2*R+x≤j+31*j2) :
    2*R+x-j≤31*j2 := by omega

theorem packet_count_33 (R x j j2 : Int)
    (hS : 2*R+x≤j+32*j2) :
    2*R+x-j≤32*j2 := by omega

theorem triple_cofactor_window (w j x : Int)
    (hj : 1≤j) (hx : 1≤x)
    (h : 839*w+161*(20+j)≤48000-500*x) :
    w≤52 := by omega

theorem triple_semisimple_window (w a : Int)
    (hw : w≤52) (ha : 3≤a) (h : 13*a+2≤w) :
    a=3 ∧ 41≤w := by omega

theorem block_nullity_bound (n ni rank ranki : Int)
    (h : rank≤n-ni+ranki) :
    ni-ranki≤n-rank := by omega

theorem paying_deletion (q E E' l l' : Int)
    (hq : 32≤q) (he : E'+16≤E)
    (hcomp : l≤q+l') (hminor : 16*l'≤q*E') :
    16*l≤q*E := by
  have h : 0≤q*(E-E'-16) := Int.mul_nonneg (by omega) (by omega)
  have hpay : q*(E-E'-16)=q*E-q*E'-16*q := by
    simp [Int.mul_sub, Int.mul_comm]
  omega

-- Lower bound for the unrestricted fourth drop from the low-nullity case.
theorem fourth_drop (g h E : Int)
    (hh : 4≤h) (hker : 16*g≤E)
    (hlow : g≤3 → 16*h≤E) : 64≤E := by
  by_cases hg : g≤3
  · have := hlow hg
    omega
  · omega

-- Coarse integer domain obtained using α<161/1000 in the scalar premises.
theorem fixed_nullity_domain (g R E n p j : Int)
    (hg : 1≤g)
    (hR : R<16*j) (hE : E=16*g+R)
    (hp : 8*(p-1)≥65*g) (hn : n=E+1-p)
    (hJ : 8000*j≤59025*g-4000) :
    n<126*g ∧ E<135*g := by omega

end Cycle78Borders

#print axioms Cycle78Borders.multilayer_bookkeeping
#print axioms Cycle78Borders.two_layer
#print axioms Cycle78Borders.packet_count_32
#print axioms Cycle78Borders.packet_count_33
#print axioms Cycle78Borders.triple_cofactor_window
#print axioms Cycle78Borders.triple_semisimple_window
#print axioms Cycle78Borders.block_nullity_bound
#print axioms Cycle78Borders.paying_deletion
#print axioms Cycle78Borders.fourth_drop
#print axioms Cycle78Borders.fixed_nullity_domain

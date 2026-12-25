import Lean
-- Conditional integer consequences of the written matrix proof and exact cover.
namespace Cycle81Final

theorem eighth_exact (E h s R : Int)
    (hh : 8≤h) (hE : E=16*s+R)
    (hs : E<16*h → 4≤s)
    (hH : E<16*h → 3≤h-s)
    (hR : E<16*h → 15*(h-s)<R)
    (h61 : ¬(s=4∧R=61)) (h62 : ¬(s=4∧R=62))
    (h63 : ¬(s=4∧R=63)) (h46 : ¬(s=5∧R=46))
    (h47 : ¬(s=5∧R=47)) : 128≤E := by
  by_cases hx : E<16*h
  · have := hs hx
    have := hH hx
    have := hR hx
    omega
  · omega

theorem local_slack (Ecore Eother S L h : Int)
    (hS : S≤2*(Ecore-64)+1)
    (hcomp : L≤128+S+2*Eother)
    (hE : Ecore+Eother <16*h) : L<32*h := by omega

theorem local_domain (w p z j R : Int)
    (hp : 34≤p) (hz : z=w+1-p) (hz0 : 0≤z)
    (hR : 2*R+2≤32*j)
    (hc : 1000*(3+p+j)+161*(22-p)<63000)
    (hc2 : 1000*(3+p+z-4)+161*(22-p)<63000) :
    w≤71 ∧ j≤30 ∧ R≤479 := by omega

theorem ninth_boundary (E h s R : Int)
    (hh : 9≤h) (hs : 4≤s) (hH : 3≤h-s)
    (hE : E=16*s+R) (hR : 15*(h-s)<R)
    (hmax : E≤143) :
    h=9 ∧ ((s=4 ∧ 76≤R ∧ R≤79)∨
           (s=5 ∧ 61≤R ∧ R≤63)∨
           (s=6 ∧ 46≤R ∧ R≤47)) := by omega

end Cycle81Final
#print axioms Cycle81Final.eighth_exact
#print axioms Cycle81Final.local_slack
#print axioms Cycle81Final.local_domain
#print axioms Cycle81Final.ninth_boundary

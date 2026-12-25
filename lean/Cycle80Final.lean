import Lean
-- Integer consequences of cited analytic and exact-cover implications, not a formal matrix proof.
namespace Cycle80Final

theorem seventh_exact (E h s R : Int)
    (hh : 7≤h) (hE : E=16*s+R)
    (hs : E<16*h → 4≤s)
    (hH : E<16*h → 3≤h-s)
    (hr : E<16*h → 15*(h-s)<R)
    (hc46 : ¬(E=110 ∧ h=7 ∧ s=4 ∧ R=46))
    (hc47 : ¬(E=111 ∧ h=7 ∧ s=4 ∧ R=47)) :
    112≤E := by
  by_cases hx : E<16*h
  · have := hs hx
    have := hH hx
    have := hr hx
    omega
  · omega

theorem local_slack_composition (Ecore Eother S L : Int)
    (hE : Ecore+Eother≤111) (hS : S≤2*(Ecore-64)+1)
    (hcomp : L≤128+S+2*Eother) :
    L<224 := by omega

theorem shared_glue_bound (L c j j2 : Int)
    (hj : 3≤j) (hj2 : 3≤j2)
    (hs1 : 4+j-c≤L) (hs2 : 2*(4-c)+j+j2≤L) :
    7-c≤L ∧ 14-2*c≤L := by omega

theorem capped_nil_glue (S J V L : Int)
    (hS : 96≤S) (h : S≤2*J+V-8+L) :
    104-2*J-V≤L := by omega

theorem eighth_boundary (E h s R : Int)
    (hh : 8≤h) (hs : 4≤s) (hH : 3≤h-s)
    (hE : E=16*s+R) (hR : 15*(h-s)<R)
    (hmax : E≤127) :
    h=8 ∧ ((s=4 ∧ (R=61∨R=62∨R=63))∨
           (s=5 ∧ (R=46∨R=47))) := by omega

theorem eighth_near (E h s R : Int)
    (hh : 8≤h) (hE : E=16*s+R)
    (hs : E<16*h → 4≤s) (hH : E<16*h → 3≤h-s)
    (hR : E<16*h → 15*(h-s)<R)
    (h61 : ¬(s=4∧R=61)) (h62 : ¬(s=4∧R=62))
    (h46 : ¬(s=5∧R=46)) :
    127≤E := by
  by_cases hx : E<16*h
  · have := hs hx
    have := hH hx
    have := hR hx
    omega
  · omega
end Cycle80Final

#print axioms Cycle80Final.seventh_exact
#print axioms Cycle80Final.local_slack_composition
#print axioms Cycle80Final.shared_glue_bound
#print axioms Cycle80Final.capped_nil_glue
#print axioms Cycle80Final.eighth_boundary
#print axioms Cycle80Final.eighth_near

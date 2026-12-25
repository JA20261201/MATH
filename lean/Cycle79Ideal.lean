import Lean

namespace Cycle79Ideal

theorem ideal_lower (h s R E k : Int)
    (hk : k≤h) (hE : E=16*s+R)
    (hsmall : E<16*h → 4≤s)
    (hsim : E<16*h → 15*(h-s)<R) :
    min (16*k) (15*k+5)≤E := by
  by_cases h : E<16*h
  · have hs := hsmall h
    have hr := hsim h
    omega
  · omega

theorem fifth_drop (h s R E : Int)
    (hh : 5≤h) (hE : E=16*s+R)
    (hsmall : E<16*h → 4≤s)
    (hsim : E<16*h → 15*(h-s)<R) :
    80≤E := by
  have h := ideal_lower h s R E 5 hh hE hsmall hsim
  omega

theorem sixth_boundary (h s R E : Int)
    (hh : 6≤h) (hs : 4≤s) (hE : E=16*s+R)
    (hker : 16*s≤E) (hr : 15*(h-s)<R) (hmax : E≤95) :
    E=95 ∧ h=6 ∧ s=4 ∧ R=31 := by omega

theorem local_integer_slack (E Ecore Eother S L Lcore : Int)
    (hE : E=Ecore+Eother) (hmax : E≤79)
    (hcore : Lcore=128+S) (hS : S≤2*(Ecore-64)+1)
    (hcomp : L≤Lcore+2*Eother) : L<160 := by omega

theorem two_finite_gap (H R : Int)
    (hH : 0≤H) (hsim : 15*H<R) (hfail : R<16*H)
    (hcert : ¬ (H=2 ∧ R=31)) :
    3≤H ∧ 46≤R := by omega

theorem sixth_after_gap (h s R E : Int)
    (hh : 6≤h) (hE : E=16*s+R)
    (hs : E<16*h → 4≤s)
    (hH : E<16*h → 3≤h-s)
    (hr : E<16*h → 15*(h-s)<R) :
    96≤E := by
  by_cases hbad : E<16*h
  · have := hs hbad
    have := hH hbad
    have := hr hbad
    omega
  · omega

theorem seventh_boundary (h s R E : Int)
    (hh : 7≤h) (hs : 4≤s) (hH : 3≤h-s)
    (hE : E=16*s+R) (hr : 15*(h-s)<R) (hmax : E≤111) :
    h=7 ∧ s=4 ∧ (R=46 ∨ R=47) ∧ (E=110 ∨ E=111) := by omega

theorem seventh_near (E h s R : Int)
    (hh : 7≤h)
    (hE : E=16*s+R)
    (hs : E<16*h → 4≤s)
    (hH : E<16*h → 3≤h-s)
    (hr : E<16*h → 15*(h-s)<R)
    (hcert : ¬ (E=110 ∧ h=7 ∧ s=4 ∧ R=46)) :
    111≤E := by
  by_cases hnear : 111≤E
  · exact hnear
  · have hbad : E<16*h := by omega
    have hb := seventh_boundary h s R E hh (hs hbad) (hH hbad) hE (hr hbad) (by omega)
    omega

end Cycle79Ideal

#print axioms Cycle79Ideal.ideal_lower
#print axioms Cycle79Ideal.fifth_drop
#print axioms Cycle79Ideal.sixth_boundary
#print axioms Cycle79Ideal.local_integer_slack
#print axioms Cycle79Ideal.two_finite_gap
#print axioms Cycle79Ideal.sixth_after_gap
#print axioms Cycle79Ideal.seventh_boundary
#print axioms Cycle79Ideal.seventh_near

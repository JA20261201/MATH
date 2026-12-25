import Lean
-- Written matrix arguments and exact certificates supply the hypotheses here.
namespace Cycle83Final

theorem ninth_exact (E h s R : Int)
    (hh : 9≤h) (hE : E=16*s+R)
    (hs : E<16*h → 4≤s)
    (hH : E<16*h → 3≤h-s)
    (hR : E<16*h → 15*(h-s)<R)
    (h4 : ¬(s=4 ∧ 76≤R ∧ R≤79))
    (h5 : ¬(s=5 ∧ 61≤R ∧ R≤63))
    (h6 : ¬(s=6 ∧ 46≤R ∧ R≤47)) : 144≤E := by
  by_cases hx : E<16*h
  · have := hs hx
    have := hH hx
    have := hR hx
    omega
  · omega

theorem five_core_composition (E Ecore Eother S L h : Int)
    (hE : E=Ecore+Eother) (hS : S≤2*(Ecore-80)+1)
    (hcomp : L≤160+S+2*Eother) (hh : 32*h≤L) :
    16*h≤E := by omega

theorem tenth_boundary (E h s R : Int)
    (hh : 10≤h) (hs : 4≤s) (hH : 3≤h-s)
    (hE : E=16*s+R) (hR : 15*(h-s)<R)
    (hmax : E≤159) :
    h=10 ∧ ((s=4 ∧ 91≤R ∧ R≤95)∨
           (s=5 ∧ 76≤R ∧ R≤79)∨
           (s=6 ∧ 61≤R ∧ R≤63)∨
           (s=7 ∧ 46≤R ∧ R≤47)) := by omega

theorem defective_at_least_five (h s R : Int)
    (hH : 3≤h-s) (hlo : 15*(h-s)<R) (hhi : R<16*(h-s))
    (h3 : ¬(h-s=3 ∧ (R=46∨R=47)))
    (h4 : ¬(h-s=4 ∧ 61≤R ∧ R≤63)) :
    5≤h-s := by omega

theorem defective_five_last (h s R : Int)
    (hH : h-s=5) (hlo : 15*(h-s)<R) (hhi : R<16*(h-s))
    (hex : ¬(76≤R ∧ R≤78)) : R=79 := by omega

theorem defective_at_least_six (h s R : Int)
    (hH : 5≤h-s) (hlo : 15*(h-s)<R) (hhi : R<16*(h-s))
    (hex : ¬(h-s=5 ∧ 76≤R ∧ R≤79)) : 6≤h-s := by omega

theorem defective_six_reserve (h s R : Int)
    (hH : h-s=6) (hlo : 15*(h-s)<R) (hhi : R<16*(h-s))
    (hex : ¬(91≤R ∧ R≤92)) : 93≤R ∧ R≤95 := by omega

end Cycle83Final
#print axioms Cycle83Final.ninth_exact
#print axioms Cycle83Final.five_core_composition
#print axioms Cycle83Final.tenth_boundary
#print axioms Cycle83Final.defective_at_least_five
#print axioms Cycle83Final.defective_five_last
#print axioms Cycle83Final.defective_at_least_six
#print axioms Cycle83Final.defective_six_reserve

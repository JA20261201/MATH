import Lean
-- Conditional integer consequences only; matrix and analytic premises are in the written proof.
namespace Cycle82Local

theorem all_four_local_length (E R S L : Int)
    (hE : E=64+R) (hS : S≤2*R+1) (hL : L=128+S) :
    L≤2*E+1 := by omega

theorem one_four_block_ideal (E L h t : Int)
    (hT : t≤1) (hL : L≤2*E+t) (hh : 32*h≤L) :
    16*h≤E := by omega

theorem large_four_no_slack (E R S L : Int)
    (hE : E=64+R) (hS : S≤2*R) (hL : L=128+S) :
    L≤2*E := by omega

theorem ninth_near (E h s R : Int)
    (hh : 9≤h) (hE : E=16*s+R)
    (hs : E<16*h → 4≤s)
    (hH : E<16*h → 3≤h-s)
    (hR : E<16*h → 15*(h-s)<R)
    (h4 : ¬(s=4 ∧ 76≤R ∧ R≤79))
    (h5 : ¬(s=5 ∧ 61≤R ∧ R≤62))
    (h6 : ¬(s=6 ∧ 46≤R ∧ R≤47)) : 143≤E := by
  by_cases hx : E<16*h
  · have := hs hx
    have := hH hx
    have := hR hx
    omega
  · omega

theorem ninth_last (E h s R : Int)
    (hh : 9≤h) (hE : E=16*s+R)
    (hs : E<16*h → 4≤s)
    (hH : E<16*h → 3≤h-s)
    (hR : E<16*h → 15*(h-s)<R)
    (h4 : ¬(s=4 ∧ 76≤R ∧ R≤79))
    (h5 : ¬(s=5 ∧ 61≤R ∧ R≤62))
    (h6 : ¬(s=6 ∧ 46≤R ∧ R≤47))
    (hmax : E≤143) : E=143 ∧ h=9 ∧ s=5 ∧ R=63 := by
  have hx : E<16*h := by omega
  have := hs hx
  have := hH hx
  have := hR hx
  omega
end Cycle82Local
#print axioms Cycle82Local.all_four_local_length
#print axioms Cycle82Local.one_four_block_ideal
#print axioms Cycle82Local.large_four_no_slack
#print axioms Cycle82Local.ninth_near
#print axioms Cycle82Local.ninth_last

import Lean
-- The matrix inequalities and finite certificates supply the hypotheses.
namespace Cycle84Bounds

theorem tenth_semisimple_reduction (E h s R : Int)
    (hh : 10≤h) (hs : 4≤s) (hH : 3≤h-s)
    (hE : E=16*s+R) (hR : 15*(h-s)<R) (hmax : E≤159)
    (h4 : s ≠ 4) :
    h=10 ∧ 156≤E ∧ ((s=5 ∧ 76≤R ∧ R≤79)∨
      (s=6 ∧ 61≤R ∧ R≤63)∨(s=7 ∧ 46≤R ∧ R≤47)) := by omega

theorem four_null_multiple_core_rank (R a w r : Int)
    (ha : 8≤a) (hw : 13*a<w) (hr : r=R+60-w) : r≤R-45 := by omega

theorem four_null_one_core_impossible (E L h : Int)
    (hE : E≤159) (hh : 10≤h) (hc : L≤2*E+1) (ht : 32*h≤L) : False := by omega

theorem defect_forces_four_null (h s : Int)
    (hh : h=10) (hs : 4≤s) (hd : 6≤h-s) : s=4 := by omega

theorem six_three_padding (s H R h s' h' R' : Int)
    (hh : h=s+H) (_hs : s≤s') (hr : R≤R')
    (hh' : h'=h+(s'-s)) : h'-s'=H ∧ R≤R' := by omega

theorem tenth_near (E h s R : Int)
    (hmax : E≤159) (hh : h=10) (hE : E=16*s+R)
    (hr : 15*(h-s)<R) (hs : 5≤s) (hh3 : 4≤h-s)
    (h5 : ¬(s=5 ∧ 76≤R ∧ R≤78))
    (h6 : ¬(s=6 ∧ 61≤R ∧ R≤62)) :
    E=159 ∧ ((s=5 ∧ R=79)∨(s=6 ∧ R=63)) := by omega

theorem multi_defective_affine (R H ell : Int)
    (hd : 32000*H<2532*R-37387*ell) (hr : R<16*H) :
    1216*H>5341*ell ∧ 76*R>5341*ell := by omega

theorem four_finite_high (H R : Int)
    (hh : 3≤H) (hlo : 15*H<R) (hhi : R<16*H)
    (h3 : ¬(H=3 ∧ (R=46∨R=47))) : 4≤H ∧ 61≤R := by omega

theorem dense_gap (t H : Int) (hh : 4≤H)
    (hg : 14635*H<1000*t) : 59≤t := by omega

theorem high_precision_gap (H H32 R : Int)
    (hh : 4≤H32) (hr : 15*H32<R) (hd : R<16*H) : 4≤H := by omega

end Cycle84Bounds
#print axioms Cycle84Bounds.tenth_semisimple_reduction
#print axioms Cycle84Bounds.four_null_multiple_core_rank
#print axioms Cycle84Bounds.four_null_one_core_impossible
#print axioms Cycle84Bounds.defect_forces_four_null
#print axioms Cycle84Bounds.six_three_padding

#print axioms Cycle84Bounds.tenth_near
#print axioms Cycle84Bounds.multi_defective_affine
#print axioms Cycle84Bounds.four_finite_high
#print axioms Cycle84Bounds.dense_gap
#print axioms Cycle84Bounds.high_precision_gap

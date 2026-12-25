import Lean

-- These are only conditional integer consequences. The pointwise Smith
-- identities and the real interval forest are not formally derived here.
namespace Yeo75LowSurplus

theorem first_transfer_forced (H R u v x y d : Int)
    (hd : 0<d) (hr : R=16*H-d) (hv : 0≤v)
    (hx : x=33*H+u) (hy : y=31*H+v)
    (outside : 64*x<133*R ∨ 16*y<31*R) :
    133*d+64*u<16*H := by rcases outside with a|b <;> omega

theorem outlier_mass (H u count d : Int) (hd : 0<d) (hc : count≤u)
    (h : 133*d+64*u<16*H) : 4*count+9≤H := by omega

theorem midsize_low (H u count d : Int) (hd : 0<d) (hc : 2*count≤u)
    (h : 133*d+64*u<16*H) : 8*count+9≤H := by omega

theorem uniform_saturation (e h H u : Int) (hu : H≤4*u+8)
    (conditional : 0<16*h-e → 133*(16*h-e)+64*u<16*H) :
    16*h≤e := by omega

end Yeo75LowSurplus
#print axioms Yeo75LowSurplus.first_transfer_forced
#print axioms Yeo75LowSurplus.outlier_mass
#print axioms Yeo75LowSurplus.midsize_low
#print axioms Yeo75LowSurplus.uniform_saturation

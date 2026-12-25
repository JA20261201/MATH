import Lean

-- These are only conditional integer consequences. The pointwise Smith
-- identities and the real interval forest are not formally derived here.
namespace Yeo76LowSurplus8

theorem first_transfer_forced (H R u v x y d : Int)
    (hd : 0<d) (hr : R=16*H-d) (hv : 0≤v)
    (hx : x=33*H+u) (hy : y=31*H+v)
    (outside : 128*x<265*R ∨ 16*y<31*R) :
    265*d+128*u<16*H := by rcases outside with a|b <;> omega

theorem outlier_mass (H u count d : Int) (hd : 0<d) (hc : count≤u)
    (h : 265*d+128*u<16*H) : 8*count+17≤H := by omega

theorem midsize_low (H u count d : Int) (hd : 0<d) (hc : 2*count≤u)
    (h : 265*d+128*u<16*H) : 16*count+17≤H := by omega

theorem uniform_saturation (e h H u : Int) (hu : H≤8*u+16)
    (conditional : 0<16*h-e → 265*(16*h-e)+128*u<16*H) :
    16*h≤e := by omega

end Yeo76LowSurplus8
#print axioms Yeo76LowSurplus8.first_transfer_forced
#print axioms Yeo76LowSurplus8.outlier_mass
#print axioms Yeo76LowSurplus8.midsize_low
#print axioms Yeo76LowSurplus8.uniform_saturation

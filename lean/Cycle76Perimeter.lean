import Lean
-- Integer-cleared conditional arithmetic, not the geometric proof.
namespace Cycle76Perimeter

theorem perimeter (n D B N R Ra : Int)
    (ho : 6*n≤6*D+5*B+6*N) (hb : B≤3*D+Ra)
    (hc : N≤2*R+2*Ra) :
    6*n≤21*D+12*R+17*Ra := by omega

theorem dimension (n D R R0 R1 Ra : Int)
    (_h0 : 0≤R0) (h1 : 0≤R1) (ha : 0≤Ra) (hp : 0<R)
    (hR : R=R0+R1+Ra)
    (hD : 1020*D≤25335*R0+25309*R1+21580*Ra)
    (hn : 6*n≤21*D+12*R+17*Ra) :
    1000*n<88934*R := by omega

end Cycle76Perimeter
#print axioms Cycle76Perimeter.perimeter
#print axioms Cycle76Perimeter.dimension

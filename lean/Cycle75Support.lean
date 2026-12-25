import Lean

-- Conditional arithmetic; R0,R1,Ra,D,n can be scaled by a common denominator.
namespace Cycle75Support

theorem stratified_support (D N0 N1 M R0 R1 Ra : Int)
    (hD : D=N0+N1+M)
    (h0 : 1020*N0≤25335*R0+7000*R1+17500*Ra)
    (h1 : 20*N1≤359*R1) (hm : M≤4*Ra) :
    1020*D≤25335*R0+25309*R1+21580*Ra := by omega

theorem dimension (D n R0 R1 Ra R : Int)
    (_h0 : 0≤R0) (h1 : 0≤R1) (ha : 0≤Ra)
    (hR : R=R0+R1+Ra) (hp : 0<R)
    (hD : 1020*D≤25335*R0+25309*R1+21580*Ra)
    (hn : 12*n≤45*D+11*Ra) :
    1000*n<93144*R := by omega

end Cycle75Support

#print axioms Cycle75Support.stratified_support
#print axioms Cycle75Support.dimension

import Std

/-! Integer identities behind the five-node full-support model.
They establish the cross-multiplied annihilation, reverse polynomial
inverse and the node and denominator certificates. The passage to
a complex decomposition, the root limit and the error bound are written. -/
namespace Critical.Hankel

def nodePoly (z : Int) : Int := z*(z^2-13*z+36)*(z^2-39*z+108)
def remPoly (z : Int) : Int := 133*z^4-3458*z^3+14364*z^2-46656
def ell (n z : Int) : Int := (n-13)*z-n^2+36
def large (n z : Int) : Int := n^6+remPoly z

def m3 (n : Int) : Int := n-39
def m2 (n : Int) : Int := n^2-26*n+277
def m1 (n : Int) : Int := n^3-13*n^2+72*n-936
def m0 (n : Int) : Int := n^4+36*n^2+1296
def kernel (n z : Int) : Int := z^4+m3 n*z^3+m2 n*z^2+m1 n*z+m0 n

def c1 (n : Int) : Int := 39-n
def c2 (n : Int) : Int := 1244-52*n
def c3 (n : Int) : Int := 38649-2053*n
def c4 (n : Int) : Int := 1197931-75712*n

theorem splitNodes (z : Int) :
    nodePoly z = z*(z-3)*(z-4)*(z-9)*(z-36) := by
  unfold nodePoly
  grind

theorem kernelIdentity (n z : Int) :
    ell n z * kernel n z + large n z = (n-13)*nodePoly z := by
  unfold ell kernel m3 m2 m1 m0 large nodePoly remPoly
  grind

theorem reverseInverse (n : Int) :
    m3 n + c1 n = 0 ∧
    m2 n + m3 n*c1 n + c2 n = 0 ∧
    m1 n + m2 n*c1 n + m3 n*c2 n + c3 n = 0 ∧
    m0 n + m1 n*c1 n + m2 n*c2 n + m3 n*c3 n + c4 n = 0 := by
  unfold m0 m1 m2 m3 c1 c2 c3 c4
  grind

/-- Polynomial part at infinity of C(1/z) m(z) g(z) / z^4.
Only the first five reverse coefficients can enter for deg(g) ≤ 4. -/
def polyPart (n z b0 b1 b2 b3 b4 : Int) : Int :=
  let a1 := m3 n + c1 n
  let a2 := m2 n + m3 n*c1 n + c2 n
  let a3 := m1 n + m2 n*c1 n + m3 n*c2 n + c3 n
  let a4 := m0 n + m1 n*c1 n + m2 n*c2 n + m3 n*c3 n + c4 n
  b4*z^4 + (b3+a1*b4)*z^3 + (b2+a1*b3+a2*b4)*z^2 +
    (b1+a1*b2+a2*b3+a3*b4)*z + (b0+a1*b1+a2*b2+a3*b3+a4*b4)

def eval4 (z b0 b1 b2 b3 b4 : Int) : Int :=
  b4*z^4 + b3*z^3 + b2*z^2 + b1*z + b0

theorem recoversMultiplier (n z b0 b1 b2 b3 b4 : Int) :
    polyPart n z b0 b1 b2 b3 b4 = eval4 z b0 b1 b2 b3 b4 := by
  obtain ⟨h1,h2,h3,h4⟩ := reverseInverse n
  unfold polyPart eval4
  simp [h1,h2,h3,h4]

theorem annihilatesMultiples (n z b0 b1 b2 b3 b4 : Int)
    (hz : nodePoly z = 0) :
    ell n z * (kernel n z * eval4 z b0 b1 b2 b3 b4)
      + large n z * polyPart n z b0 b1 b2 b3 b4 = 0 := by
  rw [recoversMultiplier, ← Int.mul_assoc, ← Int.add_mul, kernelIdentity, hz]
  simp

theorem lowRemainder (n z f r : Int) :
    ell n z*f + large n z*r - (-n^2*f+n^6*r) =
       ((n-13)*z+36)*f + remPoly z*r := by
  unfold ell large
  grind

def deriv (z : Int) : Int := 5*z^4-208*z^3+1953*z^2-5616*z+3888

theorem clearingFactors :
    deriv 0 * 1320 = 5132160 ∧
    deriv 3 * (-8640) = 5132160 ∧
    deriv 4 * 8019 = 5132160 ∧
    deriv 9 * (-704) = 5132160 ∧
    deriv 36 * 5 = 5132160 := by decide

#print axioms splitNodes
#print axioms kernelIdentity
#print axioms reverseInverse
#print axioms recoversMultiplier
#print axioms annihilatesMultiples
#print axioms lowRemainder
#print axioms clearingFactors
end Critical.Hankel

import Std
namespace YeoNormTransfer
/-- Quarter-grid cancellation. X is the scaled integer upper budget
  1000000*(E-J)-14236451*a; real Gram and Fourier theorems are not assumed
  formally verified, but their integer consequences are explicit hypotheses. -/
theorem norm_transfer_33 (e h j a v alpha n x : Nat)
    (energy : 14236451*a + 1000000*j + x ≤ 1000000*e)
    (degree : 1000000*n ≤ x)
    (torsion : 33*h ≤ 2*j+v)
    (norm : 66*h ≤ 33*alpha+4*j)
    (angular : 1000000000*v + 800000000*alpha ≤ 2000*x+74000000*n) :
    33000000*h + 28472902*a ≤ 2000000*e := by
  omega
#print axioms norm_transfer_33

/-- Here h is high Smith count, not the residual H of norm_transfer_33. -/
theorem algebraic_q33_counts (e h a : Nat) (pos : 0 < h)
    (orbit : 16500000*h ≤ 1000000*e+2263549*a)
    (ratio : 45271*a ≤ 10000*h) : 16*h<e := by
  omega
#print axioms algebraic_q33_counts

/-- Numerical composition only: both spectral estimates are hypotheses. -/
theorem unrestricted_q33_counts (e h g a : Nat) (pos : 0 < h)
    (orbit : 1650000 * h ≤ 100000 * e + 226355 * a)
    (geometry : 1700000 * h + 993500 * a ≤ 100000 * e + 1569520 * g)
    (ratio : 4914 * g ≤ 1000 * h) : 16 * h < e := by
  omega
#print axioms unrestricted_q33_counts
end YeoNormTransfer

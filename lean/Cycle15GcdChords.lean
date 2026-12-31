import Std

/-! Multiplicative log-convexity for the actual integer moduli of the
two-exponent QR criterion. This uses only elementary gcd identities. -/
namespace Cycle15.GcdChords

def residual (N u : Nat) := N / Nat.gcd N u
def modAt (N d p : Nat) := residual N (d^p)

theorem gcd_step (N x y : Nat) (hN : 0 < N) :
    Nat.gcd N (x*y) = Nat.gcd N x * Nat.gcd (residual N x) y := by
  let g := Nat.gcd N x
  let n := N/g
  let z := x/g
  have hn : g*n=N := by
    rw [Nat.mul_comm]; exact Nat.div_mul_cancel (Nat.gcd_dvd_left N x)
  have hz : g*z=x := by
    rw [Nat.mul_comm]; exact Nat.div_mul_cancel (Nat.gcd_dvd_right N x)
  have hc : n.Coprime z := Nat.coprime_div_gcd_div_gcd (Nat.gcd_pos_of_pos_left x hN)
  change Nat.gcd N (x*y) = g*Nat.gcd n y
  calc
    Nat.gcd N (x*y) = Nat.gcd (g*n) (g*(z*y)) := by rw [←Nat.mul_assoc, hn, hz]
    _ = g * Nat.gcd n (z*y) := Nat.gcd_mul_left _ _ _
    _ = _ := by rw [Nat.Coprime.gcd_mul_left_cancel_right y hc.symm]

theorem residual_step (N x y : Nat) (hN : 0 < N) :
    residual N (x*y) = residual (residual N x) y := by
  unfold residual
  rw [gcd_step N x y hN, Nat.div_div_eq_div_mul]
  rfl

theorem modAt_add (N d p h : Nat) (hN : 0 < N) :
    modAt N d (p+h) = residual (modAt N d p) (d^h) := by
  simp only [modAt,Nat.pow_add,residual_step N (d^p) (d^h) hN]

theorem modAt_add_cancel (N d p h : Nat) (hN : 0 < N) :
    modAt N d (p+h) * Nat.gcd (modAt N d p) (d^h) = modAt N d p := by
  rw [modAt_add N d p h hN]
  exact Nat.div_mul_cancel (Nat.gcd_dvd_left _ _)

theorem later_divides_earlier (N d p k : Nat) (hN : 0 < N) (h : p ≤ k) :
    modAt N d k ∣ modAt N d p := by
  obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le h
  exact ⟨_, (modAt_add_cancel N d p t hN).symm⟩

/-- The ratio between two residuals h exponents apart decreases in the
divisibility order as the starting exponent moves forward. -/
theorem multiplicative_monge (N d p k h : Nat) (hN : 0 < N) (hp : p ≤ k) :
    modAt N d (p+h)*modAt N d k ∣ modAt N d p*modAt N d (k+h) := by
  have hd := Nat.gcd_dvd_gcd_of_dvd_left (d^h) (later_divides_earlier N d p k hN hp)
  obtain ⟨c,hc⟩ := hd
  refine ⟨c, ?_⟩
  calc
    modAt N d p*modAt N d (k+h) =
        (modAt N d (p+h)*Nat.gcd (modAt N d p) (d^h))*modAt N d (k+h) := by
          rw [modAt_add_cancel N d p h hN]
    _ = modAt N d (p+h)*(modAt N d (k+h)*Nat.gcd (modAt N d k) (d^h))*c := by
          rw [hc]; ac_rfl
    _ = _ := by rw [modAt_add_cancel N d k h hN]

theorem equally_spaced_divisibility (N d p h : Nat) (hN : 0 < N) :
    modAt N d (p+h)^2 ∣ modAt N d p * modAt N d (p+h+h) := by
  simpa only [Nat.pow_two] using multiplicative_monge N d p (p+h) h hN (by omega)


/-- Structured-modulus profile in the actual naturals, not for abstract
valuation data: the coprime factor persists, and the shared base decays
exactly until exponent j. -/
theorem structured_modulus (C d j p : Nat) (hd : 0 < d) (hc : C.Coprime d) :
    modAt (C*d^j) d p = C*d^(j-p) := by
  unfold modAt residual
  rw [Nat.Coprime.gcd_mul_left_cancel (d^j) (Nat.Coprime.pow_right p hc)]
  by_cases hp : p ≤ j
  · rw [Nat.gcd_eq_right (Nat.pow_dvd_pow d hp)]
    apply Nat.div_eq_of_eq_mul_left (Nat.pow_pos hd)
    rw [Nat.mul_assoc, Nat.pow_sub_mul_pow d hp]
  · have hp' : j ≤ p := by omega
    rw [Nat.gcd_eq_left (Nat.pow_dvd_pow d hp'), Nat.mul_div_left _ (Nat.pow_pos hd)]
    simp [Nat.sub_eq_zero_of_le hp']

theorem equally_spaced_numeric (N d p h : Nat) (hN : 0 < N) :
    modAt N d (p+h)^2 ≤ modAt N d p * modAt N d (p+h+h) :=
  Nat.le_of_dvd (Nat.mul_pos (Nat.div_gcd_pos_of_pos_left _ hN)
    (Nat.div_gcd_pos_of_pos_left _ hN)) (equally_spaced_divisibility N d p h hN)


def stepRatio (N d p : Nat) := Nat.gcd (modAt N d p) d

def segment (N d a : Nat) : Nat → Nat
  | 0 => 1
  | r+1 => segment N d a r * stepRatio N d (a+r)

theorem segment_exact (N d a r : Nat) (hN : 0 < N) :
    modAt N d (a+r) * segment N d a r = modAt N d a := by
  induction r with
  | zero => simp [segment]
  | succ r ih =>
    have h := modAt_add_cancel N d (a+r) 1 hN
    simp only [Nat.pow_one] at h
    change modAt N d (a+r+1)*(segment N d a r * stepRatio N d (a+r)) = _
    calc
      _ = (modAt N d (a+r+1) * Nat.gcd (modAt N d (a+r)) d) * segment N d a r := by
          unfold stepRatio; ac_rfl
      _ = _ := by rw [h, ih]

theorem late_ratio_pow_dvd (N d a r k : Nat) (hN : 0 < N) (hk : a+r ≤ k) :
    stepRatio N d k ^ r ∣ segment N d a r := by
  induction r with
  | zero => simp [segment]
  | succ r ih =>
    rw [Nat.pow_succ, segment]
    exact Nat.mul_dvd_mul (ih (by omega))
      (Nat.gcd_dvd_gcd_of_dvd_left d (later_divides_earlier N d (a+r) k hN (by omega)))

theorem segment_cross_power (N d a r s : Nat) (hN : 0 < N) :
    segment N d (a+r) s ^ r ∣ segment N d a r ^ s := by
  induction s with
  | zero => simp [segment]
  | succ s ih =>
    rw [segment, Nat.mul_pow, Nat.pow_succ]
    exact Nat.mul_dvd_mul ih (late_ratio_pow_dvd N d a r (a+r+s) hN (by omega))

/-- Denominator-cleared secant bound in the divisibility order for actual
N / gcd(N,d^p). Taking ordinary real logs gives the chord inequality for
every integer interior exponent, not just equally spaced triples. -/
theorem natural_secant (N d a r s : Nat) (hN : 0 < N) :
    modAt N d (a+r)^(r+s) ∣ modAt N d a ^ s * modAt N d (a+r+s)^r := by
  obtain ⟨c, hc⟩ := segment_cross_power N d a r s hN
  refine ⟨c, ?_⟩
  calc
    modAt N d a ^ s * modAt N d (a+r+s)^r =
      (modAt N d (a+r) * segment N d a r)^s * modAt N d (a+r+s)^r := by
        rw [segment_exact N d a r hN]
    _ = modAt N d (a+r)^s * (modAt N d (a+r+s) * segment N d (a+r) s)^r * c := by
        rw [Nat.mul_pow, hc, Nat.mul_pow]; ac_rfl
    _ = _ := by rw [segment_exact N d (a+r) s hN, Nat.pow_add]; ac_rfl

#print axioms segment_exact
#print axioms late_ratio_pow_dvd
#print axioms segment_cross_power
#print axioms natural_secant

#print axioms structured_modulus
#print axioms equally_spaced_numeric

#print axioms gcd_step
#print axioms residual_step
#print axioms modAt_add
#print axioms modAt_add_cancel
#print axioms later_divides_earlier
#print axioms multiplicative_monge
#print axioms equally_spaced_divisibility
end Cycle15.GcdChords

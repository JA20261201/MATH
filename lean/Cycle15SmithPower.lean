import Std

/-! A Smith-coordinate interface for the power transfer.  No Smith basis or
determinantal divisor is postulated as a theorem: the final injection takes
the componentwise annihilation conclusion as its explicit hypothesis. -/
namespace Cycle15.SmithPower

abbrev V (ι : Type) := ι → Int

def vadd (x y : V ι) : V ι := fun i => x i + y i
def vscale (c : Int) (x : V ι) : V ι := fun i => c * x i
def vzero : V ι := fun _ => 0
def vsub (x y : V ι) : V ι := fun i => x i - y i

structure ZMap (ι κ : Type) where
  act : V ι → V κ
  add : ∀ x y, act (vadd x y) = vadd (act x) (act y)
  scale : ∀ c x, act (vscale c x) = vscale c (act x)

theorem ZMap.zero_act (M : ZMap ι κ) : M.act vzero = vzero := by
  have h := M.scale 0 vzero
  have hz : ∀ (v : V ι), vscale 0 v = vzero := by intro v; funext i; simp [vscale,vzero]
  have hz' : ∀ (v : V κ), vscale 0 v = vzero := by intro v; funext i; simp [vscale,vzero]
  rwa [hz, hz'] at h

theorem ZMap.sub_act (M : ZMap ι κ) (x y : V ι) :
    M.act (vsub x y) = vsub (M.act x) (M.act y) := by
  have h : ∀ (v w : V ι), vsub v w = vadd v (vscale (-1) w) := by
    intro v w; funext i; simp [vsub, vadd, vscale, Int.sub_eq_add_neg]
  rw [h, M.add, M.scale]
  funext i; simp [vsub, vadd, vscale, Int.sub_eq_add_neg]

/-- Exact kernel of the induced map on representative classes.  The
intersection with the full integer image cannot be replaced by C(ker M). -/
theorem kernel_representative_iff (M : ZMap ι κ) (C : V ι → V ι) (z : V ι) :
    (∃ w, M.act z = M.act (C w)) ↔
    ∃ v w, M.act v = vzero ∧ z = vadd v (C w) := by
  constructor
  · rintro ⟨w, hw⟩
    refine ⟨vsub z (C w), w, ?_, ?_⟩
    · rw [M.sub_act, hw]; funext i; simp [vsub, vzero]
    · funext i; simp [vsub, vadd]
  · rintro ⟨v, w, hv, rfl⟩
    refine ⟨w, ?_⟩; rw [M.add, hv]
    funext i; simp [vzero, vadd]

def shift (A : ZMap ι ι) (d : Int) : ZMap ι ι where
  act x := vadd (A.act x) (vscale d x)
  add x y := by rw [A.add]; funext i; dsimp [vadd,vscale]; grind
  scale c x := by rw [A.scale]; funext i; dsimp [vadd,vscale]; grind

def iter (A : ZMap ι ι) (x : V ι) : Nat → V ι
  | 0 => x
  | p+1 => A.act (iter A x p)

/-- Constructive geometric-polynomial identity: A^p - (-d)^p is left
divisible by the integral shift C=A+dI, on every representative. -/
theorem telescope (A : ZMap ι ι) (d : Int) (x : V ι) (p : Nat) :
    ∃ w, iter A x p = vadd (vscale ((-d)^p) x) ((shift A d).act w) := by
  induction p with
  | zero =>
    refine ⟨vzero, ?_⟩; rw [(shift A d).zero_act]
    funext i; simp [iter,vadd,vscale,vzero]
  | succ p ih =>
    obtain ⟨w, hw⟩ := ih
    let C := shift A d
    refine ⟨vadd (iter A x p) (vscale (-d) w), ?_⟩
    rw [C.add, C.scale]
    funext i
    have he := congrFun hw i
    change iter A x p i = (-d)^p * x i + C.act w i at he
    change A.act (iter A x p) i = (-d)^(p+1) * x i +
      ((A.act (iter A x p) i + d * iter A x p i) + -d * C.act w i)
    rw [he, Int.pow_succ]
    grind

/-- A power killing the preimage kernel annihilates the induced cokernel
kernel as well. The exponent may be smaller than the power used to form M. -/
theorem kills_transfer_kernel (A : ZMap ι ι) (M : ZMap ι κ) (d : Int) (k : Nat)
    (hk : ∀ v, M.act v = vzero → iter A v k = vzero)
    (z : V ι) (hz : ∃ w, M.act z = M.act ((shift A d).act w)) :
    ∃ w, vscale ((-d)^k) z = (shift A d).act w := by
  obtain ⟨v,w,hv,rfl⟩ := (kernel_representative_iff M _ z).mp hz
  obtain ⟨u,hu⟩ := telescope A d v k
  rw [hk v hv] at hu
  let C := shift A d
  refine ⟨vsub (vscale ((-d)^k) w) u, ?_⟩
  rw [C.sub_act, C.scale]
  funext i
  have he := congrFun hu i
  change 0 = (-d)^k * v i + C.act u i at he
  dsimp [vscale, vsub, vadd]
  grind

/-- Exact removal of the common divisor, using natural magnitudes. -/
theorem cancel_common (N D x : Nat) (hN : 0 < N) (h : N ∣ D*x) :
    N / N.gcd D ∣ x := by
  let g := N.gcd D
  have hg : 0 < g := Nat.gcd_pos_of_pos_left D hN
  have hc := Nat.coprime_div_gcd_div_gcd (m := N) (n := D) hg
  apply hc.dvd_of_dvd_mul_left
  apply Nat.dvd_of_mul_dvd_mul_left hg
  change g*(N/g) ∣ g*((D/g)*x)
  have h1 : g*(N/g)=N := by rw [Nat.mul_comm, Nat.div_mul_cancel (Nat.gcd_dvd_left N D)]
  have h2 : g*(D/g)=D := by rw [Nat.mul_comm, Nat.div_mul_cancel (Nat.gcd_dvd_right N D)]
  rwa [h1, ← Nat.mul_assoc, h2]

/-- The mixed Smith box of side lengths t_i/gcd(t_i,D) injects into the
target under componentwise kernel annihilation. This proves the unlogged
finite-spectrum size bound and also its uniform N, H special case. -/
theorem smith_box_injective {I X : Type} (t : I → Nat) (D : Nat) (ht : ∀ i, 0 < t i)
    (f : ((i : I) → Fin (t i / (t i).gcd D)) → X)
    (h : ∀ x y, f x = f y → ∀ i, t i ∣ D * ((x i).val - (y i).val)) :
    ∀ x y, f x = f y → x = y := by
  intro x y hxy
  funext i
  apply Fin.ext
  have hu := cancel_common _ _ _ (ht i) (h x y hxy i)
  have hv := cancel_common _ _ _ (ht i) (h y x hxy.symm i)
  have hx := (x i).isLt
  have hy := (y i).isLt
  by_cases hh : (x i).val = (y i).val
  · exact hh
  rcases Nat.lt_or_gt_of_ne hh with hlt | hgt
  · have hdiv := Nat.le_of_dvd (by omega : 0 < (y i).val - (x i).val) hv
    omega
  · have hdiv := Nat.le_of_dvd (by omega : 0 < (x i).val - (y i).val) hu
    omega

/-- Combine the integral power identity and cyclic cancellation.  The probes
are actual integral linear maps; their moduli vanish on im C, and they read
the chosen source representatives.  A colliding target pair gives a single
witness in im(M C). These are precisely the interfaces supplied by integral
Smith coordinates and projection to coker(M C); no loss inequality is assumed. -/
theorem smith_transfer_injective {I X : Type} (t : I → Nat) (ht : ∀ i, 0 < t i)
    (A : ZMap ι ι) (M : ZMap ι κ) (d : Int) (k : Nat)
    (hk : ∀ v, M.act v = vzero → iter A v k = vzero)
    (ρ : ZMap ι I) (hC : ∀ w i, (t i : Int) ∣ ρ.act ((shift A d).act w) i)
    (z : ((i : I) → Fin (t i / (t i).gcd (d.natAbs^k))) → V ι)
    (hz : ∀ x i, ρ.act (z x) i = ((x i).val : Int))
    (f : ((i : I) → Fin (t i / (t i).gcd (d.natAbs^k))) → X)
    (hf : ∀ x y, f x = f y → ∃ w,
      M.act (vsub (z x) (z y)) = M.act ((shift A d).act w)) :
    ∀ x y, f x = f y → x = y := by
  apply smith_box_injective t _ ht f
  intro x y hxy i
  by_cases hle : (y i).val ≤ (x i).val
  · obtain ⟨u,hu⟩ := kills_transfer_kernel A M d k hk _ (hf x y hxy)
    have hv := hC u i
    rw [← hu, ρ.scale, ρ.sub_act] at hv
    change (t i : Int) ∣ (-d)^k * (ρ.act (z x) i - ρ.act (z y) i) at hv
    rw [hz, hz, ← Int.natCast_sub hle] at hv
    have hd := Int.natAbs_dvd_natAbs.mpr hv
    simpa [Int.natAbs_mul, Int.natAbs_pow, Int.natAbs_neg] using hd
  · have he : (x i).val - (y i).val = 0 := by omega
    simp [he]

/-- Flexible per-prime exact budget. `u` is the exponent of the source
order, `v` that of the kernel, `w` that of the image, and `b`, `c` are
two independent upper bounds on v (exponent and determinant budgets).
The stronger budget may differ at different primes. -/
theorem split_prime_budget (u v w b c : Nat) (hcard : u=v+w)
    (hb : v≤b) (hc : v≤c) : max (u-b) (u-c) ≤ w := by omega

#print axioms kernel_representative_iff
#print axioms telescope
#print axioms kills_transfer_kernel
#print axioms cancel_common
#print axioms smith_box_injective
#print axioms smith_transfer_injective
#print axioms split_prime_budget

end Cycle15.SmithPower

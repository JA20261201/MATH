import OAGeneralRigidity
import HighDistanceAveraging
import ShadowAveraging
import SpectrumMatrix
import HighDistanceWitness

noncomputable section
open scoped BigOperators
open OAGeneralCuts OAGeneralRigidity
namespace HighDistanceSpectrum
universe u
variable {α : Type u} {k s : ℕ}
local instance (p : Prop) : Decidable p := Classical.propDecidable p

def offResidual [Fintype α] (T : Word k α → Prop) (R : Word k α → ℤ) :=
  Finset.univ.filter fun w => ¬ T w ∧ R w ≠ 0

def badDiagonal (T : Word k α → Prop) [Fintype (Code T)]
    (d m : ℤ) (R : Word k α → ℤ) :=
  Finset.univ.filter fun c : Code T => m ∣ d + R c.val

theorem diag_bad_abs {d m x : ℤ} (hd : 0 < d) (hm : 2*d ≤ m)
    (hx : m ∣ d+x) : d.natAbs ≤ x.natAbs := by
  by_contra! h
  have hh : -d < x ∧ x < d := by omega
  obtain ⟨q,hq⟩ := hx
  by_cases hq' : q ≤ 0
  · have H := mul_nonpos_of_nonneg_of_nonpos (show 0 ≤ m by omega) hq'
    omega
  · have H := mul_le_mul_of_nonneg_left (show 1 ≤ q by omega) (show 0 ≤ m by omega)
    omega

theorem count_energy [Fintype α] {T : Word k α → Prop} [Fintype (Code T)]
    (R : Word k α → ℤ) {d m : ℤ} (hd : 0 < d) (hm : 2*d ≤ m) :
    d.natAbs^2 * (badDiagonal T d m R).card + (offResidual T R).card ≤ OAEnergy.energy R := by
  classical
  let L := (badDiagonal T d m R).image Subtype.val
  let F := offResidual T R
  have hcard : L.card = (badDiagonal T d m R).card :=
    Finset.card_image_of_injective _ Subtype.val_injective
  have hdis : Disjoint L F := by
    apply Finset.disjoint_left.mpr
    intro w hw hf
    obtain ⟨c,_,rfl⟩ := Finset.mem_image.mp hw
    exact (Finset.mem_filter.mp hf).2.1 c.property
  have hL : d.natAbs^2 * L.card ≤ ∑ w ∈ L, (R w).natAbs^2 := by
    rw [Nat.mul_comm]
    calc
      _ = ∑ _w ∈ L, d.natAbs^2 := by simp
      _ ≤ _ := Finset.sum_le_sum fun w hw => by
        obtain ⟨c,hc,rfl⟩ := Finset.mem_image.mp hw
        exact Nat.pow_le_pow_left (diag_bad_abs hd hm (Finset.mem_filter.mp hc).2) 2
  have hF : F.card ≤ ∑ w ∈ F, (R w).natAbs^2 := by
    calc
      _ = ∑ _w ∈ F, (1 : ℕ) := by simp
      _ ≤ _ := Finset.sum_le_sum fun w hw => Nat.one_le_pow _ _ (Int.natAbs_pos.mpr (Finset.mem_filter.mp hw).2.2)
  calc
    _ = d.natAbs^2 * L.card + F.card := by rw [hcard]
    _ ≤ (∑ w ∈ L, (R w).natAbs^2) + ∑ w ∈ F, (R w).natAbs^2 := Nat.add_le_add hL hF
    _ = ∑ w ∈ L ∪ F, (R w).natAbs^2 := (Finset.sum_union hdis).symm
    _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun _ _ _ => Nat.zero_le _

/-- Rank--energy transfer from a certified cut. The caller must supply the
actual off-diagonal count, not a rank or determinant assumption. -/
theorem lower_of_minor_count [Fintype α] {T : Word k α → Prop} [Fintype (Code T)]
    (PI : ProjectionInjective T) {d Q p : ℤ} {e : ℕ}
    (hd : 0 < d) (hp : Prime p) (hp2 : 2 ≤ p) (hW : p^e ∣ d*Q) (hm : 2*d ≤ p^e)
    (C : ℕ) (hcut : d.natAbs^2 * C ≤ (2*k).choose k)
    (B R : Word k α → ℤ) (V : Tensor k α)
    (hV : ∀ w, (d : ℂ) * V w = (d : ℂ) * indicator T w + (R w : ℂ) +
      ((d*Q : ℤ) : ℂ) * (B w : ℂ))
    (r : ℕ) (hcp : CPAtMost V r)
    (I : Finset (Fin (2*k))) (hI : I.card = k)
    (hcount : ((Finset.univ : Finset (Code T × Code T)).filter (fun z =>
      z.1 ≠ z.2 ∧ R (mix I true z.1.val z.2.val) ≠ 0)).card ≤
      C * (offResidual T R).card / (2*k).choose k) :
    (Fintype.card (Code T) - r) * d.natAbs^2 ≤ OAEnergy.energy R := by
  classical
  let c : Cut k := ⟨I,hI⟩
  let F : Matrix (Code T) (Code T) ℤ := fun i j => if i=j then 0 else intFlat c T R i j
  let a : Code T → ℤ := fun c => d + R c.val
  let K := intFlat c T B
  have heq : (Matrix.diagonal a + (d*Q) • K + F).map (fun z : ℤ => (z : ℂ)) =
      (d : ℂ) • flat c T V := by
    ext i j
    change ((Matrix.diagonal a + (d*Q) • K + F) i j : ℂ) = (d:ℂ) * V (mix c.val true i.val j.val)
    rw [hV]
    have hid := congrFun (congrFun (flat_indicator PI c) i) j
    change indicator T (mix c.val true i.val j.val) = (1 : Matrix (Code T) (Code T) ℂ) i j at hid
    rw [hid]
    simp only [Matrix.add_apply, Matrix.smul_apply]
    by_cases h : i = j
    · subst j
      have hmix : mix c.val true i.val i.val = i.val := by funext l; simp [mix]
      simp [a,K,F,intFlat,hmix]
    · simp [a,K,F,intFlat,h]
      ring
  have hr := OASpectrumMatrix.rank_loss_le_bad_add_support hp hp2 hW a K F
  rw [heq, Matrix.rank_smul_of_mem_nonZeroDivisors _ (mem_nonZeroDivisors_of_ne_zero (by exact_mod_cast (ne_of_gt hd)))] at hr
  have hrank := flat_rank_le hcp T c
  let b := (badDiagonal T d (p^e) R).card
  let f := (offResidual T R).card
  let M := (2*k).choose k
  let l := (Finset.univ.filter fun u : Code T × Code T => F u.1 u.2 ≠ 0).card
  have hrl : Fintype.card (Code T) ≤ r + b + l := by
    change Fintype.card (Code T) ≤ (flat c T V).rank + b +
      (Finset.univ.filter fun u : Code T × Code T => F u.1 u.2 ≠ 0).card at hr
    omega
  have hcount' : l ≤ C*f/M := by
    simpa [l,F,intFlat,c,offResidual,f,M,ite_eq_right_iff] using hcount
  have hM : 0 < M := Nat.choose_pos (by omega)
  have hl := (Nat.le_div_iff_mul_le hM).mp hcount'
  have hlf : d.natAbs^2 * l ≤ f := by
    apply Nat.le_of_mul_le_mul_right (c := M) ?_ hM
    calc
      _ = d.natAbs^2 * (l*M) := by ring
      _ ≤ d.natAbs^2 * (C*f) := Nat.mul_le_mul_left _ hl
      _ = (d.natAbs^2*C)*f := by ring
      _ ≤ M*f := Nat.mul_le_mul_right f hcut
      _ = _ := Nat.mul_comm _ _
  have hn : Fintype.card (Code T) - r ≤ b+l := by omega
  have he := count_energy (T := T) R hd hm
  calc
    _ ≤ (b+l)*d.natAbs^2 := Nat.mul_le_mul_right _ hn
    _ = d.natAbs^2*b + d.natAbs^2*l := by ring
    _ ≤ d.natAbs^2*b + f := Nat.add_le_add_left hlf _
    _ ≤ _ := he

theorem lower [Fintype α] {T : Word k α → Prop} [Fintype (Code T)]
    (D : StrongDistance T s) (hs : 2*s < k) {d Q p : ℤ} {e : ℕ}
    (hd : 0 < d) (hp : Prime p) (hp2 : 2 ≤ p) (hW : p^e ∣ d*Q) (hm : 2*d ≤ p^e)
    (hcut : d.natAbs^2 * (2*s.choose (s/2)) ≤ (2*k).choose k)
    (B R : Word k α → ℤ) (V : Tensor k α)
    (hV : ∀ w, (d : ℂ) * V w = (d : ℂ) * indicator T w + (R w : ℂ) +
      ((d*Q : ℤ) : ℂ) * (B w : ℂ))
    (r : ℕ) (hcp : CPAtMost V r) :
    (Fintype.card (Code T) - r) * d.natAbs^2 ≤ OAEnergy.energy R := by
  classical
  let PI := projectionInjective_of_strong D (by omega)
  obtain ⟨I,hI,hcount⟩ := exists_cut_code_minor_off_count T D hs R
  exact lower_of_minor_count PI hd hp hp2 hW hm _ hcut B R V hV r hcp I hI hcount

/-- Exact spectrum: the lower bound holds for every admissible tensor and every
CP decomposition of size n-j, and a deletion construction attains it. -/
theorem exact_spectrum [Fintype α] {T : Word k α → Prop} [Fintype (Code T)]
    (D : StrongDistance T s) (hs : 2*s < k) {d Q p : ℤ} {e : ℕ}
    (hd : 0 < d) (hp : Prime p) (hp2 : 2 ≤ p) (hW : p^e ∣ d*Q) (hm : 2*d ≤ p^e)
    (hcut : d.natAbs^2 * (2*s.choose (s/2)) ≤ (2*k).choose k)
    (j : ℕ) (hj : j ≤ Fintype.card (Code T)) :
    (∃ (V : Tensor k α) (B R : Word k α → ℤ),
      OAEnergy.energy R = j * d.natAbs^2 ∧
      (∀ w, (d : ℂ) * V w = (d : ℂ) * indicator T w + (R w : ℂ) +
        ((d*Q : ℤ) : ℂ) * (B w : ℂ)) ∧
      CPAtMost V (Fintype.card (Code T) - j)) ∧
    (∀ (V : Tensor k α) (B R : Word k α → ℤ),
      (∀ w, (d : ℂ) * V w = (d : ℂ) * indicator T w + (R w : ℂ) +
        ((d*Q : ℤ) : ℂ) * (B w : ℂ)) →
      CPAtMost V (Fintype.card (Code T) - j) → j*d.natAbs^2 ≤ OAEnergy.energy R) := by
  refine ⟨HighDistanceWitness.deletion_witness d Q j hj, ?_⟩
  intro V B R hv hc
  have bound := lower D hs hd hp hp2 hW hm hcut B R V hv _ hc
  have h : Fintype.card (Code T) - (Fintype.card (Code T) - j) = j := by omega
  simpa [h] using bound


/-- One-step shadow bound extends the exact CP spectrum beyond 2s<k. -/
theorem exact_spectrum_shadow_one [Fintype α] {T : Word k α → Prop} [Fintype (Code T)]
    (D : StrongDistance T s) (hs : s+1 < k) {d Q p : ℤ} {e : ℕ}
    (hd : 0 < d) (hp : Prime p) (hp2 : 2 ≤ p) (hW : p^e ∣ d*Q) (hm : 2*d ≤ p^e)
    (hcut : d.natAbs^2 * (2*(2*k).choose (k-1)) ≤ (2*k-s) * (2*k).choose k)
    (j : ℕ) (hj : j ≤ Fintype.card (Code T)) :
    (∃ (V : Tensor k α) (B R : Word k α → ℤ),
      OAEnergy.energy R = j * d.natAbs^2 ∧
      (∀ w, (d : ℂ) * V w = (d : ℂ) * indicator T w + (R w : ℂ) +
        ((d*Q : ℤ) : ℂ) * (B w : ℂ)) ∧
      CPAtMost V (Fintype.card (Code T) - j)) ∧
    (∀ (V : Tensor k α) (B R : Word k α → ℤ),
      (∀ w, (d : ℂ) * V w = (d : ℂ) * indicator T w + (R w : ℂ) +
        ((d*Q : ℤ) : ℂ) * (B w : ℂ)) →
      CPAtMost V (Fintype.card (Code T) - j) → j*d.natAbs^2 ≤ OAEnergy.energy R) := by
  refine ⟨HighDistanceWitness.deletion_witness d Q j hj, ?_⟩
  intro V B R hv hc
  let C := 2*(2*k).choose (k-1) / (2*k-s)
  have hpos : 0 < 2*k-s := by omega
  have hnum : C * (2*k-s) ≤ 2*(2*k).choose (k-1) := Nat.div_mul_le_self _ _
  have hcut' : d.natAbs^2 * C ≤ (2*k).choose k := by
    apply Nat.le_of_mul_le_mul_right (c := 2*k-s) ?_ hpos
    calc
      _ = d.natAbs^2 * (C*(2*k-s)) := by ring
      _ ≤ d.natAbs^2 * (2*(2*k).choose (k-1)) := Nat.mul_le_mul_left _ hnum
      _ ≤ _ := hcut
      _ = _ := Nat.mul_comm _ _
  obtain ⟨I,hI,hcount⟩ := exists_shadow_cut_code_minor_off_count_floor T D hs R
  have bound := lower_of_minor_count (projectionInjective_of_strong D (by omega))
    hd hp hp2 hW hm C hcut' B R V hv _ hc I hI hcount
  have h : Fintype.card (Code T) - (Fintype.card (Code T) - j) = j := by omega
  simpa [h] using bound

end HighDistanceSpectrum
#print axioms HighDistanceSpectrum.lower
#print axioms HighDistanceSpectrum.exact_spectrum
#print axioms HighDistanceSpectrum.exact_spectrum_shadow_one

import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.Ring.Cast
import Mathlib.Data.Fintype.Basic
import Mathlib.Tactic

/-! Incident-energy identities and saturated Rayleigh equality for the integer
matrix model. The field-valued energy is the exact cast of the integer grid
energy. No rank, Smith-form, or modular-lift conclusion is assumed here. -/
namespace YeoIncident
open Finset
open scoped BigOperators

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

abbrev Arr (ι : Type*) := ι → ι → ℤ

def incident (A : Arr ι) (i : ι) : ℝ :=
  (A i i : ℝ)^2 + ∑ j ∈ univ.erase i, ((A i j : ℝ)^2 + (A j i : ℝ)^2)


def absDegree (A : Arr ι) (i : ι) : ℝ :=
  (∑ j, |(A i j : ℝ)|) + ∑ j, |(A j i : ℝ)|

def gap (a : ℤ) : ℝ := (a:ℝ)^2 - |(a:ℝ)|

/-- Integer entries cost at least their absolute value in squared energy. -/
theorem gap_nonneg (a : ℤ) : 0 ≤ gap a := by
  by_cases h : a = 0
  · simp [gap,h]
  · have ha : (1 : ℤ) ≤ |a| := by
      have hp : 0 < |a| := abs_pos.mpr h
      omega
    have h' : (1 : ℝ) ≤ |(a:ℝ)| := by exact_mod_cast ha
    unfold gap
    rw [← sq_abs]
    nlinarith [mul_nonneg (abs_nonneg (a:ℝ)) (sub_nonneg.mpr h')]

private theorem gap_zero_abs {a : ℤ} (h : gap a = 0) : |(a:ℝ)| = 0 ∨ |(a:ℝ)| = 1 := by
  unfold gap at h
  rw [← sq_abs] at h
  have hp : |(a:ℝ)| * (|(a:ℝ)| - 1) = 0 := by nlinarith
  rcases mul_eq_zero.mp hp with h | h
  · exact Or.inl h
  · exact Or.inr (sub_eq_zero.mp h)

theorem incident_gap (A : Arr ι) (i : ι) :
    incident A i + 1 - absDegree A i =
      (|(A i i:ℝ)| - 1)^2 +
        ∑ j ∈ univ.erase i, (gap (A i j) + gap (A j i)) := by
  have h1 := sum_erase_add (s:=univ) (f:=fun j => |(A i j:ℝ)|) (mem_univ i)
  have h2 := sum_erase_add (s:=univ) (f:=fun j => |(A j i:ℝ)|) (mem_univ i)
  unfold incident absDegree gap
  rw [← h1, ← h2]
  simp only [sum_add_distrib,sum_sub_distrib]
  rw [sub_sq, sq_abs]
  ring

theorem incident_gap_nonneg (A : Arr ι) (i : ι) :
    0 ≤ incident A i+1-absDegree A i := by
  rw [incident_gap]
  exact add_nonneg (sq_nonneg _) (sum_nonneg fun j _ =>
    add_nonneg (gap_nonneg _) (gap_nonneg _))

def signSlack (A : Arr ι) (v : ι → ℝ) (i j : ι) : ℝ :=
  2*(|(A i j:ℝ)| * |v i| * |v j|+(A i j:ℝ)*v i*v j)

def magnitudeSlack (A : Arr ι) (v : ι → ℝ) (i j : ι) : ℝ :=
  |(A i j:ℝ)| * (|v i| - |v j|)^2

def rowSlack (A : Arr ι) (v : ι → ℝ) (i : ι) : ℝ :=
  (incident A i+1-absDegree A i)*(v i)^2

omit [DecidableEq ι] [Fintype ι] in
theorem signSlack_nonneg (A : Arr ι) (v : ι → ℝ) (i j : ι) :
    0 ≤ signSlack A v i j := by
  have h := neg_le_abs ((A i j:ℝ)*v i*v j)
  rw [abs_mul,abs_mul] at h
  unfold signSlack
  linarith

omit [DecidableEq ι] [Fintype ι] in
theorem magnitudeSlack_nonneg (A : Arr ι) (v : ι → ℝ) (i j : ι) :
    0 ≤ magnitudeSlack A v i j := mul_nonneg (abs_nonneg _) (sq_nonneg _)

theorem rowSlack_nonneg (A : Arr ι) (v : ι → ℝ) (i : ι) :
    0 ≤ rowSlack A v i := mul_nonneg (incident_gap_nonneg _ _) (sq_nonneg _)

omit [DecidableEq ι] [Fintype ι] in
private theorem slack_entry (A : Arr ι) (v : ι → ℝ) (i j : ι) :
    signSlack A v i j + magnitudeSlack A v i j =
      |(A i j:ℝ)| * ((v i)^2+(v j)^2)+2*(A i j:ℝ)*v i*v j := by
  unfold signSlack magnitudeSlack
  rw [sub_sq,sq_abs,sq_abs]
  ring

omit [DecidableEq ι] in
private theorem degree_weight (A : Arr ι) (v : ι → ℝ) :
    ∑ i, ∑ j, |(A i j:ℝ)| * ((v i)^2+(v j)^2) =
      ∑ i, absDegree A i*(v i)^2 := by
  simp only [absDegree, mul_add, sum_add_distrib, add_mul, sum_mul]
  congr 1
  rw [sum_comm]

omit [DecidableEq ι] in
private theorem kernel_weight (A : Arr ι) (v : ι → ℝ) (d : ℝ)
    (hker : ∀ i, d*v i + ∑ j, (A i j:ℝ)*v j=0) :
    (∑ i, ∑ j, 2*(A i j:ℝ)*v i*v j) = ∑ i, -(2*d*(v i)^2) := by
  apply sum_congr rfl
  intro i _
  calc
    _ = 2*v i*(∑ j, (A i j:ℝ)*v j) := by
      rw [mul_sum]
      apply sum_congr rfl
      intro j _
      ring
    _ = -(2*d*(v i)^2) := by
      have h : ∑ j, (A i j:ℝ)*v j = -d*v i := by linarith [hker i]
      rw [h]
      ring

/-- Exact decomposition of the Rayleigh gap into nonnegative local slacks. -/
theorem rayleigh_slack_identity (A : Arr ι) (v : ι → ℝ) (d : ℝ)
    (hker : ∀ i, d*v i + ∑ j, (A i j:ℝ)*v j=0) :
    (∑ i, (incident A i+1-2*d)*(v i)^2) =
      (∑ i, ∑ j, (signSlack A v i j + magnitudeSlack A v i j)) +
        ∑ i, rowSlack A v i := by
  simp_rw [slack_entry]
  rw [show (∑ i, ∑ j, (|(A i j:ℝ)| * ((v i)^2+(v j)^2)+2*(A i j:ℝ)*v i*v j))
      = (∑ i, ∑ j, |(A i j:ℝ)| * ((v i)^2+(v j)^2))+
        ∑ i, ∑ j, 2*(A i j:ℝ)*v i*v j by simp only [sum_add_distrib]]
  rw [degree_weight,kernel_weight A v d hker]
  unfold rowSlack
  rw [← sum_add_distrib,← sum_add_distrib]
  apply sum_congr rfl
  intro i _
  ring

/-- A nonzero kernel implies some vertex has incident squared energy at least
2d−1. This theorem is independent of any precision or rank-lift lemma. -/
theorem exists_incident_large (A : Arr ι) (v : ι → ℝ) (d : ℝ)
    (hker : ∀ i, d*v i + ∑ j, (A i j:ℝ)*v j=0)
    (hnz : ∃ i, v i ≠ 0) : ∃ i, 2*d-1 ≤ incident A i := by
  classical
  by_contra! H
  have h0 : 0 ≤ ∑ i, (incident A i+1-2*d)*(v i)^2 := by
    rw [rayleigh_slack_identity A v d hker]
    exact add_nonneg (sum_nonneg fun i _ => sum_nonneg fun j _ =>
      add_nonneg (signSlack_nonneg A v i j) (magnitudeSlack_nonneg A v i j))
      (sum_nonneg fun i _ => rowSlack_nonneg A v i)
  have hz : (∑ i : ι, (0:ℝ)) = 0 := by simp
  have hneg : (∑ i, (incident A i+1-2*d)*(v i)^2) < (∑ _i : ι, (0:ℝ)) := by
    apply sum_lt_sum
    · intro i _
      have hl : incident A i+1-2*d ≤ 0 := by linarith [H i]
      exact mul_nonpos_of_nonpos_of_nonneg hl (sq_nonneg _)
    · obtain ⟨i,hi⟩ := hnz
      refine ⟨i, mem_univ _,?_⟩
      have hl : incident A i+1-2*d < 0 := by linarith [H i]
      exact mul_neg_of_neg_of_pos hl (sq_pos_of_ne_zero hi)
  rw [hz] at hneg
  linarith

/-- Local equality certificates when every vertex obeys the cap 2d−1. -/
theorem saturated_slacks (A : Arr ι) (v : ι → ℝ) (d : ℝ)
    (hker : ∀ i, d*v i + ∑ j, (A i j:ℝ)*v j=0)
    (hcap : ∀ i, incident A i ≤ 2*d-1) :
    (∀ i j, signSlack A v i j = 0 ∧ magnitudeSlack A v i j=0) ∧
    (∀ i, rowSlack A v i=0) ∧ (∀ i, (2*d-1-incident A i)*(v i)^2=0) := by
  have h0 : (∑ i, ∑ j, (signSlack A v i j + magnitudeSlack A v i j)) + ∑ i, rowSlack A v i ≤ 0 := by
    rw [← rayleigh_slack_identity A v d hker]
    apply sum_nonpos
    intro i _
    exact mul_nonpos_of_nonpos_of_nonneg (by linarith [hcap i]) (sq_nonneg _)
  have h1 : 0 ≤ ∑ i, ∑ j, (signSlack A v i j + magnitudeSlack A v i j) :=
    sum_nonneg fun i _ => sum_nonneg fun j _ =>
      add_nonneg (signSlack_nonneg A v i j) (magnitudeSlack_nonneg A v i j)
  have h2 : 0 ≤ ∑ i, rowSlack A v i := sum_nonneg fun i _ => rowSlack_nonneg A v i
  have hz1 : (∑ i, ∑ j, (signSlack A v i j + magnitudeSlack A v i j)) = 0 := by linarith
  have hz2 : (∑ i, rowSlack A v i) = 0 := by linarith
  refine ⟨?_,?_,?_⟩
  · intro i j
    have hi := (sum_eq_zero_iff_of_nonneg (fun i _ => sum_nonneg fun j _ =>
      add_nonneg (signSlack_nonneg A v i j) (magnitudeSlack_nonneg A v i j))).mp hz1 i (mem_univ _)
    have hj := (sum_eq_zero_iff_of_nonneg (fun j _ =>
      add_nonneg (signSlack_nonneg A v i j) (magnitudeSlack_nonneg A v i j))).mp hi j (mem_univ _)
    exact ⟨by linarith [signSlack_nonneg A v i j,magnitudeSlack_nonneg A v i j],
      by linarith [signSlack_nonneg A v i j,magnitudeSlack_nonneg A v i j]⟩
  · intro i
    exact (sum_eq_zero_iff_of_nonneg (fun i _ => rowSlack_nonneg A v i)).mp hz2 i (mem_univ _)
  · intro i
    have hz3 : (∑ i, (incident A i+1-2*d)*(v i)^2) = 0 := by
      rw [rayleigh_slack_identity A v d hker,hz1,hz2,add_zero]
    have h3 : (∑ i, (2*d-1-incident A i)*(v i)^2) = 0 := by
      have he : (∑ i, (2*d-1-incident A i)*(v i)^2) =
        -∑ i, (incident A i+1-2*d)*(v i)^2 := by
        rw [← sum_neg_distrib]
        apply sum_congr rfl
        intro j _
        ring
      rw [he,hz3,neg_zero]
    exact (sum_eq_zero_iff_of_nonneg (fun i _ =>
      mul_nonneg (by linarith [hcap i]) (sq_nonneg (v i)))).mp h3 i (mem_univ _)


/-- Explicit active-vertex and entry equalities forced by saturation.
If row i belongs to the kernel support, its diagonal residual is −1,
its incident cost is precisely 2d−1, and every nonzero incident arc
is unit-weight and stays within the support. -/
theorem active_equalities (A : Arr ι) (v : ι → ℝ) (d : ℝ)
    (hker : ∀ i, d*v i + ∑ j, (A i j:ℝ)*v j=0)
    (hcap : ∀ i, incident A i ≤ 2*d-1) (i : ι) (hi : v i ≠ 0) :
    incident A i = 2*d-1 ∧ A i i = -1 ∧
      (∀ j, A i j ≠ 0 → |(A i j:ℝ)| = 1 ∧ |v j|=|v i| ∧ (A i j:ℝ)*v j = -v i) ∧
      (∀ j, A j i ≠ 0 → |(A j i:ℝ)| = 1 ∧ |v j|=|v i| ∧ (A j i:ℝ)*v j = -v i) := by
  obtain ⟨hs,hr,hc⟩ := saturated_slacks A v d hker hcap
  have hv : (v i)^2 ≠ 0 := pow_ne_zero 2 hi
  have hin : incident A i = 2*d-1 := by
    have hh := (mul_eq_zero.mp (hc i)).resolve_right hv
    linarith
  have hg : incident A i+1-absDegree A i=0 := by
    exact (mul_eq_zero.mp (hr i)).resolve_right hv
  rw [incident_gap] at hg
  have hsneg : 0 ≤ ∑ j ∈ univ.erase i, (gap (A i j) + gap (A j i)) :=
    sum_nonneg fun j _ => add_nonneg (gap_nonneg _) (gap_nonneg _)
  have hd : (|(A i i:ℝ)| - 1)^2=0 := by
    linarith [sq_nonneg (|(A i i:ℝ)| - 1)]
  have hdiag : |(A i i:ℝ)| = 1 := by
    have hh : |(A i i:ℝ)| - 1=0 := by
      by_contra h
      exact pow_ne_zero 2 h hd
    linarith
  have hdiagNeg : (A i i:ℝ) = -1 := by
    have hh := (hs i i).1
    unfold signSlack at hh
    have ha : |v i| * |v i| = v i*v i := by
      exact abs_mul_abs_self (v i)
    rw [hdiag,one_mul,ha] at hh
    have hz : ((A i i:ℝ)+1)*(v i)^2=0 := by nlinarith
    linarith [(mul_eq_zero.mp hz).resolve_right hv]
  have hjsum : (∑ j ∈ univ.erase i, (gap (A i j) + gap (A j i))) = 0 := by
    linarith
  have hjgap (j : ι) (hj : j≠i) :
      gap (A i j)=0 ∧ gap (A j i)=0 := by
    have hz := (sum_eq_zero_iff_of_nonneg (fun j _ =>
      add_nonneg (gap_nonneg (A i j)) (gap_nonneg (A j i)))).mp hjsum j
      (mem_erase.mpr ⟨hj,mem_univ _⟩)
    exact ⟨by linarith [gap_nonneg (A j i),gap_nonneg (A i j)],
      by linarith [gap_nonneg (A j i),gap_nonneg (A i j)]⟩
  have unit1 (j : ι) (h : A i j ≠ 0) : |(A i j:ℝ)| = 1 := by
    by_cases hj : j = i
    · subst j; exact hdiag
    · rcases gap_zero_abs (hjgap j hj).1 with h0 | h1
      · have ha : (A i j:ℝ) = 0 := abs_eq_zero.mp h0
        exact (h (by exact_mod_cast ha)).elim
      · exact h1
  have unit2 (j : ι) (h : A j i ≠ 0) : |(A j i:ℝ)| = 1 := by
    by_cases hj : j = i
    · subst j; exact hdiag
    · rcases gap_zero_abs (hjgap j hj).2 with h0 | h1
      · have ha : (A j i:ℝ) = 0 := abs_eq_zero.mp h0
        exact (h (by exact_mod_cast ha)).elim
      · exact h1
  refine ⟨hin,by exact_mod_cast hdiagNeg,?_,?_⟩
  · intro j h
    have hu := unit1 j h
    have ha := (hs i j).2
    unfold magnitudeSlack at ha
    rw [hu,one_mul] at ha
    have he : |v j| = |v i| := by
      have hh : |v i| - |v j| = 0 := by
        by_contra h
        exact pow_ne_zero 2 h ha
      linarith
    have hsign := (hs i j).1
    unfold signSlack at hsign
    rw [hu,one_mul,he,← pow_two,sq_abs] at hsign
    have hz : ((A i j:ℝ)*v j+v i)*v i=0 := by nlinarith
    exact ⟨hu,he,by linarith [(mul_eq_zero.mp hz).resolve_right hi]⟩
  · intro j h
    have hu := unit2 j h
    have ha := (hs j i).2
    unfold magnitudeSlack at ha
    rw [hu,one_mul] at ha
    have he : |v j| = |v i| := by
      have hh : |v j| - |v i| = 0 := by
        by_contra h
        exact pow_ne_zero 2 h ha
      linarith
    have hsign := (hs j i).1
    unfold signSlack at hsign
    rw [hu,one_mul,he,← pow_two,sq_abs] at hsign
    have hz : ((A j i:ℝ)*v j+v i)*v i=0 := by nlinarith
    exact ⟨hu,he,by linarith [(mul_eq_zero.mp hz).resolve_right hi]⟩

def outNeighbors (A : Arr ι) (i : ι) : Finset ι :=
  (univ.erase i).filter (fun j => A i j ≠ 0)

def inNeighbors (A : Arr ι) (i : ι) : Finset ι :=
  (univ.erase i).filter (fun j => A j i ≠ 0)

/-- Equality forces equal in- and out-degrees d−1 on every active vertex. -/
theorem active_regular (A : Arr ι) (v : ι → ℝ) (d : ℝ)
    (hker : ∀ i, d*v i + ∑ j, (A i j:ℝ)*v j=0)
    (hcap : ∀ i, incident A i ≤ 2*d-1) (i : ι) (hi : v i ≠ 0) :
    ((outNeighbors A i).card:ℝ) = d-1 ∧ ((inNeighbors A i).card:ℝ) = d-1 ∧
      (∀ j ∈ outNeighbors A i, v j ≠ 0) ∧ (∀ j ∈ inNeighbors A i, v j ≠ 0) := by
  obtain ⟨hid,hdiag,hout,hin⟩ := active_equalities A v d hker hcap i hi
  have hsum := sum_erase_add (s:=univ)
    (f:=fun j => (A i j:ℝ)*v j) (mem_univ i)
  have hker' := hker i
  rw [← hsum,hdiag] at hker'
  push_cast at hker'
  have ho : ∑ j ∈ univ.erase i, (A i j:ℝ)*v j =
      -((outNeighbors A i).card:ℝ)*v i := by
    calc
      _ = ∑ j ∈ univ.erase i, if A i j ≠ 0 then -v i else 0 := by
        apply sum_congr rfl
        intro j _
        by_cases h : A i j ≠ 0
        · simp [h,(hout j h).2.2]
        · simp at h
          simp [h]
      _ = ∑ j ∈ outNeighbors A i, -v i := by
        rw [outNeighbors,sum_filter]
      _ = _ := by simp
  rw [ho] at hker'
  have hz : (d-1-((outNeighbors A i).card:ℝ))*v i = 0 := by linarith
  have houtCard : ((outNeighbors A i).card:ℝ)=d-1 := by
    linarith [(mul_eq_zero.mp hz).resolve_right hi]
  have hsout : ∑ j ∈ univ.erase i, (A i j:ℝ)^2 =
      ((outNeighbors A i).card:ℝ) := by
    calc
      _ = ∑ j ∈ univ.erase i, if A i j ≠ 0 then (1:ℝ) else 0 := by
        apply sum_congr rfl
        intro j _
        by_cases h : A i j ≠ 0
        · rw [←sq_abs,(hout j h).1,ite_eq_left h,one_pow]
        · simp at h
          simp [h]
      _ = ∑ j ∈ outNeighbors A i, (1:ℝ) := by rw [outNeighbors,sum_filter]
      _ = _ := by simp
  have hsin : ∑ j ∈ univ.erase i, (A j i:ℝ)^2 =
      ((inNeighbors A i).card:ℝ) := by
    calc
      _ = ∑ j ∈ univ.erase i, if A j i ≠ 0 then (1:ℝ) else 0 := by
        apply sum_congr rfl
        intro j _
        by_cases h : A j i ≠ 0
        · rw [←sq_abs,(hin j h).1,ite_eq_left h,one_pow]
        · simp at h
          simp [h]
      _ = ∑ j ∈ inNeighbors A i, (1:ℝ) := by rw [inNeighbors,sum_filter]
      _ = _ := by simp
  have he : incident A i = 1+((outNeighbors A i).card:ℝ)+((inNeighbors A i).card:ℝ) := by
    simp only [incident,hdiag,Int.cast_neg,Int.cast_one,neg_sq,one_pow,sum_add_distrib,hsout,hsin]
    ring
  refine ⟨houtCard,by linarith [hid,he],?_,?_⟩
  · intro j hj hz
    have hh := (hout j (mem_filter.mp hj).2).2.1
    rw [hz,abs_zero] at hh
    exact hi (abs_eq_zero.mp hh.symm)
  · intro j hj hz
    have hh := (hin j (mem_filter.mp hj).2).2.1
    rw [hz,abs_zero] at hh
    exact hi (abs_eq_zero.mp hh.symm)

end YeoIncident

#print axioms YeoIncident.rayleigh_slack_identity
#print axioms YeoIncident.exists_incident_large
#print axioms YeoIncident.saturated_slacks
#print axioms YeoIncident.active_equalities
#print axioms YeoIncident.active_regular

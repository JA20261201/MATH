import ActiveConnected
import ComponentAccounting
import IncidentSigns
import SignConnectivity

namespace YeoComponent
open ATG Matrix Finset
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

def adj (A : Matrix ι ι ℤ) : Matrix ι ι ℤ :=
  fun i j => if i = j then 0 else if A i j = 0 then 0 else 1

omit [Fintype ι] in
theorem adj_unit (A : Matrix ι ι ℤ) (i j : ι) : adj A i j = 0 ∨ adj A i j = 1 := by
  by_cases h:i=j <;> by_cases h':A i j=0 <;> simp [adj,h,h']
omit [Fintype ι] in
theorem adj_diag (A : Matrix ι ι ℤ) (i : ι) : adj A i i=0 := by simp [adj]

private theorem row_card (A : Matrix ι ι ℤ) (i : ι) :
    ∑ j, adj A i j = ((YeoIncident.outNeighbors A i).card:ℤ) := by
  rw [← Finset.sum_erase_add univ (fun j => adj A i j) (Finset.mem_univ i),adj_diag,add_zero]
  calc
    _ = ∑ j ∈ (univ.erase i).filter (fun j => A i j≠0), (1:ℤ) := by
      rw [Finset.sum_filter]
      apply Finset.sum_congr rfl
      intro j hj
      have hji := (Finset.mem_erase.mp hj).1.symm
      by_cases h : A i j=0 <;> simp [adj,hji,h]
    _ = _ := by simp [YeoIncident.outNeighbors]

private theorem col_card (A : Matrix ι ι ℤ) (i : ι) :
    ∑ j, adj A j i = ((YeoIncident.inNeighbors A i).card:ℤ) := by
  rw [← Finset.sum_erase_add univ (fun j => adj A j i) (Finset.mem_univ i),adj_diag,add_zero]
  calc
    _ = ∑ j ∈ (univ.erase i).filter (fun j => A j i≠0), (1:ℤ) := by
      rw [Finset.sum_filter]
      apply Finset.sum_congr rfl
      intro j hj
      have hji := (Finset.mem_erase.mp hj).1
      by_cases h : A j i=0 <;> simp [adj,hji,h]
    _ = _ := by simp [YeoIncident.inNeighbors]

/-- Unsigned, loop-free regular adjacency attached to a connected saturated block. -/
theorem regular_adj (A : Matrix ι ι ℤ) (conn : Support.Connected A)
    (v : ι → ℝ) (b : ℕ)
    (hker : ∀ i, (2:ℝ)^b*v i + ∑ j, (A i j:ℝ)*v j=0)
    (hcap : ∀ i, YeoIncident.incident A i ≤ 2*(2:ℝ)^b-1)
    (h : ∃ i,v i≠0) :
    (∀ i, ∑ j, adj A i j=(2:ℤ)^b-1) ∧
    (∀ i, ∑ j, adj A j i=(2:ℤ)^b-1) ∧
    (∀ i j, Relation.ReflTransGen (fun a c => 0<adj A a c ∨ 0<adj A c a) i j) ∧
    RezeYeo.signConj (fun i => YeoIncident.signInt (v i)) (shift b A) =
       ((2:ℤ)^b-1) • (1:Matrix ι ι ℤ)-adj A ∧
    Support.cost A = (2:ℕ)^b*Fintype.card ι := by
  classical
  have hv := all_active A conn v ((2:ℝ)^b) hker hcap h
  have deg (i) := YeoIncident.active_regular A v ((2:ℝ)^b) hker hcap i (hv i)
  have row (i) : ∑ j, adj A i j=(2:ℤ)^b-1 := by
    rw [row_card]
    exact_mod_cast (deg i).1
  have col (i) : ∑ j, adj A j i=(2:ℤ)^b-1 := by
    rw [col_card]
    exact_mod_cast (deg i).2.1
  refine ⟨row,col,?_,?_,?_⟩
  · intro i j
    have reach := weak_reach A conn i j
    induction reach with
    | refl => exact .refl
    | @tail a c _ he ih =>
      by_cases heq : a=c
      · simpa [← heq] using ih
      · apply Relation.ReflTransGen.tail ih
        rcases he with h|h
        · exact Or.inl (by simp [adj,heq,h])
        · exact Or.inr (by simp [adj,Ne.symm heq,h])
  · ext i j
    have ha := YeoIncident.active_conjugated A v ((2:ℝ)^b) hker hcap i (hv i) j
    by_cases heq : i=j
    · subst j
      have hdiag := (YeoIncident.active_equalities A v ((2:ℝ)^b) hker hcap i (hv i)).2.1
      change YeoIncident.signInt (v i)*((2:ℤ)^b • (1:Matrix ι ι ℤ)+A) i i*YeoIncident.signInt (v i) = _
      simp only [Matrix.add_apply,Matrix.smul_apply,Matrix.one_apply_eq,smul_eq_mul,mul_one,Matrix.sub_apply,adj_diag,sub_zero,hdiag]
      rw [← sub_eq_add_neg]
      have hsig := YeoIncident.signInt_sq (v i)
      linear_combination ((2:ℤ)^b-1)*hsig
    · change YeoIncident.signInt (v i)*((2:ℤ)^b • (1:Matrix ι ι ℤ)+A) i j*YeoIncident.signInt (v j) = _
      simp only [Matrix.add_apply,Matrix.smul_apply,Matrix.one_apply_ne heq,smul_zero,zero_add,Matrix.sub_apply,zero_sub,ha]
      by_cases hz:A i j=0 <;> simp [adj,heq,hz]
  · unfold Support.cost
    have unit (i j) : (A i j).natAbs^2 = if A i j=0 then 0 else 1 := by
      by_cases hz:A i j=0
      · simp [hz]
      · have hnorm := ((YeoIncident.active_equalities A v ((2:ℝ)^b) hker hcap i (hv i)).2.2.1 j hz).1
        have hnat : (A i j).natAbs=1 := by
          rw [← Int.cast_abs,← Nat.cast_natAbs] at hnorm
          exact_mod_cast hnorm
        simp [hz,hnat]
    have allrow (i) : ∑ j,(A i j).natAbs^2=(2:ℕ)^b := by
      have hdiag := (YeoIncident.active_equalities A v ((2:ℝ)^b) hker hcap i (hv i)).2.1
      rw [← Finset.sum_erase_add univ (fun j => (A i j).natAbs^2) (Finset.mem_univ i)]
      have sumOff : ∑ j ∈ univ.erase i, (A i j).natAbs^2 = (YeoIncident.outNeighbors A i).card := by
        simp_rw [unit]
        calc
          _ = ∑ j ∈ (univ.erase i).filter (fun j => A i j≠0), (1:ℕ) := by
            rw [Finset.sum_filter]
            apply Finset.sum_congr rfl
            intro j _
            by_cases he:A i j=0 <;> simp [he]
          _ = _ := by simp [YeoIncident.outNeighbors]
      rw [sumOff,hdiag]
      have hdc := (deg i).1
      have hplus : ((YeoIncident.outNeighbors A i).card:ℝ)+1=(2:ℝ)^b := by linarith
      have heq : (YeoIncident.outNeighbors A i).card+1=(2:ℕ)^b := by exact_mod_cast hplus
      simpa using heq
    simp_rw [allrow]
    simp [Nat.mul_comm]
#print axioms regular_adj
end YeoComponent

import YeoMatrixBridge
import IncidentEnergy

namespace YeoMatrixBridge
open ATG Matrix Finset
open scoped BigOperators

/-- The real incident energy is the exact cast of the natural-number
cost used by the induction. -/
theorem cast_incident {n : ℕ} (A : Mat n) (i : Fin n) :
    (incidentNat A i : ℝ) = YeoIncident.incident A i := by
  simp [incidentNat, YeoIncident.incident, Nat.cast_natAbs, Int.cast_abs, sq_abs]

theorem singular_large (b q t : ℕ) (x : State)
    (hs : (matrixModel b q t).singular x) :
    ∃ I ∈ (matrixModel b q t).incident x, 2*(2^b)-1 ≤ I := by
  classical
  rcases x with ⟨n,A⟩
  let C := corrected b ⟨n,A⟩
  let D : Matrix (Fin n) (Fin n) ℝ := C.map (fun z => (z:ℝ))
  have hs' : C.det=0 := hs
  have hd : D.det=0 := by
    change ((Int.castRingHom ℝ).mapMatrix C).det=0
    rw [← RingHom.map_det,hs',map_zero]
  obtain ⟨v,hv,hker⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hd
  have hC (i j : Fin n) : (C i j : ℝ) =
      (if i=j then (2:ℝ)^b else 0) + (A i j : ℝ) := by
    by_cases hij : i=j
    · simp only [C,corrected,Matrix.add_apply,Matrix.smul_apply,smul_eq_mul,Matrix.one_apply,
        ite_eq_left hij,mul_one,Int.cast_add,Int.cast_pow,Int.cast_ofNat]
    · simp only [C,corrected,Matrix.add_apply,Matrix.smul_apply,smul_eq_mul,Matrix.one_apply,
        ite_eq_right hij,mul_zero,zero_add]
  have hv' : ∃ i, v i≠0 := by
    by_contra! H
    exact hv (funext H)
  have eq (i : Fin n) : (2:ℝ)^b*v i + ∑ j, (A i j:ℝ)*v j=0 := by
    have he := congrFun hker i
    have hs : (∑ j, (C i j:ℝ)*v j)=0 := by
      simpa [D,Matrix.mulVec,dotProduct] using he
    simp_rw [hC,add_mul,Finset.sum_add_distrib] at hs
    have hdiag : (∑ j, (if i=j then (2:ℝ)^b else 0)*v j) = (2:ℝ)^b*v i := by
      rw [Finset.sum_eq_single i]
      · simp
      · intro j _ hj
        simp [Ne.symm hj]
      · simp
    rw [hdiag] at hs
    exact hs
  obtain ⟨i,hi⟩ := YeoIncident.exists_incident_large A v ((2:ℝ)^b) eq hv'
  rw [← cast_incident] at hi
  have hm : 1 ≤ 2*(2:ℕ)^b := by
    have hh : 0 < (2:ℕ)^b := Nat.pow_pos (by decide)
    omega
  have hcast : ((2*(2:ℕ)^b-1 : ℕ) : ℝ)=2*(2:ℝ)^b-1 := by
    rw [Nat.cast_sub hm]
    push_cast
    rfl
  have hn : 2*(2:ℕ)^b-1 ≤ incidentNat A i := by
    rw [←hcast] at hi
    exact_mod_cast hi
  refine ⟨incidentNat A i, ?_, hn⟩
  change incidentNat A i ∈ List.ofFn (incidentNat A)
  apply (List.mem_ofFn' _ _).2
  exact ⟨i,rfl⟩

/-- After the independently verified large-incident theorem, this
conditional bound lists just the capped regular block premise. -/
theorem matrix_lower_of_small_split (b q t k : ℕ)
    (hb : 0<b) (ht : b*t<b+q)
    {n : ℕ} (A K : Mat n)
    (split : ∀ x, (matrixModel b q t).singular x →
      (∀ I ∈ (matrixModel b q t).incident x, I ≤ 2*(2^b)-1) →
      ∃ L : List YeoInduction.Block,
        (∀ B ∈ L, YeoInduction.BlockValid (2^b) t B) ∧
        height b q x ≤ YeoInduction.blockHeight L ∧
        Support.cost x.2 = YeoInduction.blockEnergy L ∧
        (∃ B ∈ L, B.singular=true))
    (hr : (((2:ℤ)^b • (1:Mat n) + A + ((2:ℤ)^b*(2:ℤ)^q) • K).map
        (fun z=>(z:ℝ))).rank + k ≤ n) :
    k*min t (2*(2^b)) ≤ Support.cost A :=
  matrix_lower_of_geometry b q t k hb ht A K ⟨singular_large b q t,split⟩ hr
#print axioms singular_large
#print axioms matrix_lower_of_small_split
end YeoMatrixBridge

import YeoAssembly
import UnsignedRegular
import RegularExponent
import RegularNonzero
import SignConnectivity

/-! Final elimination of the connected regular-block premise, including
all signs and finite index reindexings. -/
namespace YeoMatrixBridge
open ATG Matrix Finset
open scoped BigOperators
noncomputable section

private theorem singular_kernel {ι : Type} [Fintype ι] [DecidableEq ι]
    (b : ℕ) (A : Matrix ι ι ℤ) (hs : (YeoComponent.shift b A).det=0) :
    ∃ v : ι→ℝ, (∃ i, v i≠0) ∧
      ∀ i, (2:ℝ)^b*v i+∑ j, (A i j:ℝ)*v j=0 := by
  classical
  let C := YeoComponent.shift b A
  let D : Matrix ι ι ℝ := C.map (fun z => (z:ℝ))
  have hd : D.det=0 := by
    change ((Int.castRingHom ℝ).mapMatrix C).det=0
    rw [← RingHom.map_det,show C.det=0 from hs,map_zero]
  obtain ⟨v,hv,hker⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hd
  have hC (i j : ι) : (C i j : ℝ) =
      (if i=j then (2:ℝ)^b else 0) + (A i j : ℝ) := by
    by_cases hij : i=j
    · simp only [C,YeoComponent.shift,Matrix.add_apply,Matrix.smul_apply,smul_eq_mul,Matrix.one_apply,
        ite_eq_left hij,mul_one,Int.cast_add,Int.cast_pow,Int.cast_ofNat]
    · simp only [C,YeoComponent.shift,Matrix.add_apply,Matrix.smul_apply,smul_eq_mul,Matrix.one_apply,
        ite_eq_right hij,mul_zero,zero_add]
  have hv' : ∃ i, v i≠0 := by
    by_contra! H
    exact hv (funext H)
  refine ⟨v,hv',?_⟩
  intro i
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

theorem regular_base (b q t : ℕ) (hb : 0<b) (ht : b*t<b+q) :
    RegularBase b q t := by
  classical
  intro ι _ _ _ A conn cap hs
  let C := YeoComponent.shift b A
  have capR (i : ι) : YeoIncident.incident A i ≤ 2*(2:ℝ)^b-1 := by
    have hc := cap i
    rw [YeoComponent.incident_erase] at hc
    have h1 : 1 ≤ 2*(2:ℕ)^b := by
      have hp : 0 < (2:ℕ)^b := Nat.pow_pos (by decide)
      omega
    have h2 : (((A i i).natAbs^2+ ∑ j ∈ univ.erase i, ((A i j).natAbs^2+(A j i).natAbs^2):ℕ):ℝ) ≤ ((2*(2:ℕ)^b-1 : ℕ):ℝ) := by exact_mod_cast hc
    rw [Nat.cast_sub h1] at h2
    simpa [YeoIncident.incident,Nat.cast_natAbs,Int.cast_abs,sq_abs] using h2
  obtain ⟨v,hv,hker⟩ := singular_kernel b A hs
  obtain ⟨hrow,hcol,hconn,hconj,hcost⟩ := YeoComponent.regular_adj A conn v b hker capR hv
  let W := YeoComponent.adj A
  let L : Matrix ι ι ℤ := ((2:ℤ)^b-1)•1-W
  have hSmith : smithCount (b+q) L = smithCount (b+q) C := by
    change RezeYeo.signConj (fun i => YeoIncident.signInt (v i)) C = L at hconj
    rw [←hconj]
    apply RezeYeo.smithCount_signConj
    intro i; unfold YeoIncident.signInt; split <;> simp
  have hg1 : 1 ≤ smithCount (b+q) C := by
    have hd : (C.map (fun z => (z:ℝ))).det=0 := by
      change ((Int.castRingHom ℝ).mapMatrix C).det=0
      rw [←RingHom.map_det,show C.det=0 from hs,map_zero]
    obtain ⟨u,hu,hku⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hd
    exact YeoRegular.smithCount_one_le_of_kernel C (b+q) hu hku
  have hr : (2:ℕ)^b ≤ Fintype.card ι := by
    obtain ⟨i⟩ := (inferInstance : Nonempty ι)
    have h1 := hrow i
    have h2 : (∑ j ∈ univ.erase i, W i j) = (2:ℤ)^b-1 := by
      rw [← Finset.sum_erase_add univ (fun j => W i j) (mem_univ i)] at h1
      simpa [W,YeoComponent.adj_diag] using h1
    have h3 : (∑ j ∈ univ.erase i, W i j) ≤ ∑ _j ∈ univ.erase i, (1:ℤ) := by
      apply Finset.sum_le_sum
      intro j _
      rcases YeoComponent.adj_unit A i j with he|he <;> simp [W,he]
    have hn : 0 < Fintype.card ι := Fintype.card_pos
    have he : (2:ℤ)^b-1 ≤ ((Fintype.card ι-1 : ℕ):ℤ) := by
      simpa [h2,card_erase_of_mem (mem_univ i)] using h3
    rw [Nat.cast_sub (by omega)] at he
    have hh : (2:ℤ)^b ≤ (Fintype.card ι:ℤ) := by omega
    exact_mod_cast hh
  have hd : 2 ≤ (2:ℕ)^b := by simpa using pow_le_pow_right₀ (by decide : 1 ≤ (2:ℕ)) hb
  let n := Fintype.card ι-1
  have hn : 0<n := by dsimp [n]; omega
  have hn1 : n+1=Fintype.card ι := by dsimp [n]; omega
  let e : Fin (n+1) ≃ ι := (finCongr hn1).trans (Fintype.equivFin ι).symm
  let V := W.submatrix e e
  have hunit (i j : Fin (n+1)) : V i j=0 ∨ V i j=1 :=
    YeoComponent.adj_unit A (e i) (e j)
  have hdiag (i : Fin (n+1)) : V i i=0 := YeoComponent.adj_diag A (e i)
  have hVr (i : Fin (n+1)) : ∑ j, V i j=(2:ℤ)^b-1 := by
    exact (e.sum_comp (fun j => W (e i) j)).trans (hrow (e i))
  have hVc (i : Fin (n+1)) : ∑ j, V j i=(2:ℤ)^b-1 := by
    exact (e.sum_comp (fun j => W j (e i))).trans (hcol (e i))
  have hVconn (i j : Fin (n+1)) : Relation.ReflTransGen
      (fun a c => 0<V a c ∨ 0<V c a) i j := by
    have transport (a c : ι) (hh : Relation.ReflTransGen (fun a c => 0<W a c ∨ 0<W c a) a c) :
        Relation.ReflTransGen (fun a c : Fin (n+1) => 0<V a c ∨ 0<V c a) (e.symm a) (e.symm c) := by
      induction hh with
      | refl => exact .refl
      | tail _ he ih => exact .tail ih (by simpa [V,W] using he)
    simpa using transport (e i) (e j) (hconn (e i) (e j))
  have hL : L.submatrix e e = ((2:ℤ)^b-1)•1-V := by
    ext i j
    simp only [L,V,Matrix.submatrix_apply,Matrix.sub_apply,Matrix.smul_apply,
      Matrix.one_apply,e.injective.eq_iff]
  have hstrict := YeoRegular.regular_block_exponent_bound hn b q t hb ht V hunit hdiag hVr hVc hVconn
  rw [←hL,ATG.smithCount_submatrix_equiv,hSmith] at hstrict
  refine ⟨fun h => ?_, fun _ => ?_⟩
  · exfalso
    simp [YeoComponent.data,hs] at h
  · change 1≤smithCount (b+q) C ∧ (2:ℕ)^b≤Fintype.card ι ∧
      Support.cost A=(2:ℕ)^b*Fintype.card ι ∧
      t*(smithCount (b+q) C-1)<Fintype.card ι-1
    exact ⟨hg1,hr,hcost,hstrict⟩

theorem matrix_lower (b q t k : ℕ) (hb : 0<b) (ht : b*t<b+q)
    {n : ℕ} (A K : Mat n)
    (hr : (((2:ℤ)^b • (1:Mat n) + A + ((2:ℤ)^b*(2:ℤ)^q) • K).map
        (fun z=>(z:ℝ))).rank + k ≤ n) :
    k*min t (2*(2^b)) ≤ Support.cost A :=
  matrix_lower_of_regular_base b q t k hb ht A K (regular_base b q t hb ht) hr

theorem matrix_equality (b q t k : ℕ) (hb : 0<b) (ht : b*t<b+q)
    (htlo : t≤2*(2^b)) (hsq : t<(2^b:ℕ)^2)
    {n : ℕ} (A K : Mat n)
    (hr : (((2:ℤ)^b • (1:Mat n) + A + ((2:ℤ)^b*(2:ℤ)^q) • K).map
        (fun z=>(z:ℝ))).rank + k ≤ n)
    (he : Support.cost A=k*t) :
    (((2:ℤ)^b • (1:Mat n) + A).det ≠ 0) ∧ SignedPaths A k t :=
  matrix_equality_of_regular_base b q t k hb ht htlo hsq A K (regular_base b q t hb ht) hr he

#print axioms regular_base
#print axioms matrix_lower
#print axioms matrix_equality
end
end YeoMatrixBridge

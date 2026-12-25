import OAGeneralPairBound

namespace OAGeneralCuts

universe u
open Finset

/-- If the projections of two oriented joins coincide outside k+1 fixed
differing coordinates, either the cuts are identical, or the memberships
are opposite on all k+1 coordinates and these are split exactly in half. -/
theorem large_fiber_complement {k : ℕ} {A : Type u} {T : Word k A → Prop}
    (hk : 1 ≤ k) (D : ProjectionInjective T) {x y : Word k A}
    {E : Finset (Fin (2*k))} (hE : E.card = k+1)
    (hdiff : ∀ i ∈ E, x i ≠ y i)
    {S R : Finset (Fin (2*k))}
    (hs : S ∈ orientedJoins T x y) (hr : R ∈ orientedJoins T x y)
    (hext : S \ E = R \ E) (hne : S ≠ R) :
    (∀ i ∈ E, (i ∈ S ↔ i ∉ R)) ∧ 2*(S∩E).card = k+1 := by
  classical
  obtain ⟨hsCard,hsWord⟩ := mem_orientedJoins.mp hs
  obtain ⟨hrCard,hrWord⟩ := mem_orientedJoins.mp hr
  let K : Finset (Fin (2*k)) := univ \ E
  have hK : K.card = k-1 := by
    dsimp [K]
    rw [card_sdiff_of_subset (subset_univ _),hE]
    simp
    omega
  have same : ∀ i ∉ E, (i ∈ S ↔ i ∈ R) := by
    intro i hi
    have he := congrArg (fun U : Finset (Fin (2*k)) => i ∈ U) hext
    simpa [hi] using he
  have key : ∀ i ∈ E, (i ∈ S ↔ i ∈ R) → False := by
    intro i hi hsame
    have hiK : i ∉ K := by simp [K,hi]
    have hcard : (insert i K).card = k := by
      rw [card_insert_of_notMem hiK,hK]; omega
    have hweq := D hsWord hrWord (insert i K) hcard (by
      intro j hj
      have h : j ∈ S ↔ j ∈ R := by
        rcases mem_insert.mp hj with hh | hh
        · subst j; exact hsame
        · exact same j (mem_sdiff.mp hh).2
      by_cases hh : j ∈ S
      · simp [mix,hh,h.mp hh]
      · simp [mix,hh,h.not.mp hh])
    apply hne
    ext j
    by_cases hj : j ∈ E
    · have hv := congrFun hweq j
      have hn := hdiff j hj
      by_cases hs' : j ∈ S <;> by_cases hr' : j ∈ R <;> simp [mix,hs',hr'] at *
      · exact hn hv
      · exact hn hv.symm
    · exact same j hj
  have opp : ∀ i ∈ E, (i ∈ S ↔ i ∉ R) := by
    intro i hi
    have H := key i hi
    by_cases hs' : i ∈ S <;> by_cases hr' : i ∈ R <;> simp [hs',hr'] at *
  refine ⟨opp,?_⟩
  have hu : (S ∩ E) ∪ (R ∩ E) = E := by
    ext i
    by_cases hi : i ∈ E
    · have h := opp i hi
      by_cases hs' : i ∈ S <;> by_cases hr' : i ∈ R <;>
        simp [hi,hs',hr'] at *
    · simp [hi]
  have hd : Disjoint (S∩E) (R∩E) := by
    apply disjoint_left.mpr
    intro i hi hir
    have hv := (opp i (mem_inter.mp hi).2).mp (mem_inter.mp hi).1
    exact hv (mem_inter.mp hir).1
  have ha := card_union_of_disjoint hd
  rw [hu,hE] at ha
  have h1 := card_sdiff_add_card_inter S E
  have h2 := card_sdiff_add_card_inter R E
  rw [hext,hsCard] at h1
  rw [hrCard] at h2
  omega

theorem oriented_bound_k_two {A : Type u} {T : Word 2 A → Prop}
    (D : ProjectionInjective T) {x y : Word 2 A} (hx : ¬ T x) (hy : ¬ T y) :
    (orientedJoins T x y).card ≤ 2 := by
  classical
  let E : Finset (Fin 4) := univ.filter (fun i => x i ≠ y i)
  by_cases h : E.card ≤ 2
  · let K : Finset (Fin 4) := univ \ E
    have hcap : 2 ≤ K.card := by
      dsimp [K]
      rw [card_sdiff_of_subset (subset_univ _)]
      simp
      omega
    obtain ⟨F,hFK,hF⟩ := exists_subset_card_eq hcap
    have hg : ∀ i ∈ F, x i = y i := by
      intro i hi
      have hh := (mem_sdiff.mp (hFK hi)).2
      simpa [E] using hh
    exact oriented_bound_many_agreements D hx hy hF hg
  · obtain ⟨F,hFE,hF⟩ := exists_subset_card_eq (show 3 ≤ E.card by omega)
    have hd : ∀ i ∈ F, x i ≠ y i := by
      intro i hi; simpa [E] using hFE hi
    let K : Finset (Fin 4) := univ \ F
    have hK : K.card = 1 := by
      dsimp [K]
      rw [card_sdiff_of_subset (subset_univ _),hF]
      decide
    have hh : K.powerset.card = 2 := by rw [card_powerset,hK]; decide
    apply le_trans _ (le_of_eq hh)
    apply card_le_card_of_injOn (fun S => S\F)
    · intro S _
      apply mem_powerset.mpr
      intro i hi
      simp [K,(mem_sdiff.mp hi).2]
    · intro S hs R hr he
      by_contra hne
      have ha := (large_fiber_complement (k:=2) (by decide) D hF hd hs hr he hne).2
      omega

/-- The three Boolean bits are a six-valued tag: exterior bits determine
which external coordinates occur; the interior bit is retained only when
exactly one exterior coordinate occurs. -/
private def tag (b c a : Bool) : Fin 6 :=
  if b then (if c then 0 else (if a then 1 else 2))
  else (if c then (if a then 3 else 4) else 5)

private theorem tag_properties :
    ∀ (b c a b' c' a' : Bool), tag b c a = tag b' c' a' →
      b=b' ∧ c=c' ∧ (b=c ∨ a=a') := by decide

theorem oriented_bound_k_three {A : Type u} {T : Word 3 A → Prop}
    (D : ProjectionInjective T) {x y : Word 3 A} (hx : ¬ T x) (hy : ¬ T y) :
    (orientedJoins T x y).card ≤ 6 := by
  classical
  let E : Finset (Fin 6) := univ.filter (fun i => x i ≠ y i)
  by_cases h : E.card ≤ 3
  · let K : Finset (Fin 6) := univ \ E
    have hcap : 3 ≤ K.card := by
      dsimp [K]
      rw [card_sdiff_of_subset (subset_univ _)]
      simp
      omega
    obtain ⟨F,hFK,hF⟩ := exists_subset_card_eq hcap
    have hg : ∀ i ∈ F, x i = y i := by
      intro i hi
      have hh := (mem_sdiff.mp (hFK hi)).2
      simpa [E] using hh
    exact oriented_bound_many_agreements D hx hy hF hg
  · obtain ⟨F,hFE,hF⟩ := exists_subset_card_eq (show 4 ≤ E.card by omega)
    have hd : ∀ i ∈ F, x i ≠ y i := by
      intro i hi; simpa [E] using hFE hi
    obtain ⟨a,ha⟩ := card_pos.mp (show 0 < F.card by omega)
    let K : Finset (Fin 6) := univ \ F
    have hK : K.card = 2 := by
      dsimp [K]
      rw [card_sdiff_of_subset (subset_univ _),hF]
      decide
    obtain ⟨b,c,hbc,hEq⟩ := card_eq_two.mp hK
    have hb : b ∉ F := by
      have hh : b ∈ K := by rw [hEq]; simp
      exact (mem_sdiff.mp hh).2
    have hc : c ∉ F := by
      have hh : c ∈ K := by rw [hEq]; simp
      exact (mem_sdiff.mp hh).2
    have hc6 : (univ : Finset (Fin 6)).card = 6 := by decide
    rw [← hc6]
    apply card_le_card_of_injOn (fun S => tag (decide (b∈S)) (decide (c∈S)) (decide (a∈S)))
    · intro S hs; exact mem_univ _
    · intro S hs R hr he
      obtain ⟨hB,hC,hD⟩ := tag_properties _ _ _ _ _ _ he
      have B : b∈S ↔ b∈R := by exact decide_eq_decide.mp hB
      have C : c∈S ↔ c∈R := by exact decide_eq_decide.mp hC
      have hext : S\F = R\F := by
        ext i
        by_cases hi : i ∈ F
        · simp [hi]
        · have hiK : i ∈ K := by simp [K,hi]
          rw [hEq] at hiK
          rcases mem_insert.mp hiK with hh | hh
          · subst i; simpa [hb] using B
          · have hh' := mem_singleton.mp hh
            subst i; simpa [hc] using C
      by_contra hne
      have ⟨hOpp,hCard⟩ :=
        large_fiber_complement (k:=3) (by decide) D hF hd hs hr hext hne
      have hOut : (S\F).card = 1 := by
        have h1 := (mem_orientedJoins.mp hs).1
        have h2 := card_sdiff_add_card_inter S F
        omega
      rcases hD with hD | hD
      · have hBC : b∈S ↔ c∈S := decide_eq_decide.mp hD
        have hK' : S\F = S∩K := by
          ext i
          simp [K]
        rw [hK',hEq] at hOut
        by_cases h : b ∈ S
        · have he : S ∩ {b,c} = {b,c} := by
            ext i
            simp only [mem_inter,mem_insert,mem_singleton]
            constructor
            · exact fun hh => hh.2
            · intro hh
              rcases hh with h1 | h2
              · subst i; exact ⟨h,Or.inl rfl⟩
              · subst i; exact ⟨hBC.mp h,Or.inr rfl⟩
          rw [he] at hOut
          simp [hbc] at hOut
        · have he : S ∩ {b,c} = ∅ := by
            ext i
            simp only [mem_inter,mem_insert,mem_singleton,notMem_empty,iff_false]
            intro hh
            rcases hh.2 with h1 | h2
            · subst i; exact h hh.1
            · subst i; exact h (hBC.mpr hh.1)
          rw [he] at hOut
          simp at hOut
      · have hh : a∈S ↔ a∈R := decide_eq_decide.mp hD
        have ho := hOpp a ha
        by_cases h : a∈S
        · exact (ho.mp h) (hh.mp h)
        · exact h (ho.mpr (fun h' => h (hh.mpr h')))

end OAGeneralCuts

#print axioms OAGeneralCuts.large_fiber_complement
#print axioms OAGeneralCuts.oriented_bound_k_two
#print axioms OAGeneralCuts.oriented_bound_k_three

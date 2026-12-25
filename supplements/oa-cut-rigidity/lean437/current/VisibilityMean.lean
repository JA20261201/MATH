import HighDistanceAveraging
import ShadowBound
import OAGeneralRigidity

namespace OAGeneralCuts
open Finset
open scoped BigOperators
universe u
variable {k : ℕ} {A : Type u}
noncomputable section
local instance (p : Prop) : Decidable p := Classical.propDecidable p

/-- The number of off-code tensor coordinates visible in a given balanced cut
is the number of distinct ordered pairs of support codewords. -/
theorem visible_count_each_cut [Fintype A] (T : Word k A → Prop)
    [Fintype (Subtype T)] (D : ProjectionInjective T) (I : Finset (Fin (2*k))) (hI : I.card = k) :
    (((univ : Finset (Word k A)).filter (fun x => ¬ T x)).filter (Survives T · I)).card =
      Fintype.card (Subtype T) * (Fintype.card (Subtype T) - 1) := by
  classical
  let P := (univ : Finset (Subtype T × Subtype T)).filter fun z => z.1 ≠ z.2
  have hc : P.card = Fintype.card (Subtype T) * (Fintype.card (Subtype T) - 1) := by
    let S := (univ : Finset (Subtype T × Subtype T)).filter fun z => z.1 = z.2
    have hS : S.card = Fintype.card (Subtype T) := by
      refine card_bij (fun z _ => z.1) ?_ ?_ ?_
      · simp
      · intro a ha b hb he
        have ea := (mem_filter.mp ha).2
        have eb := (mem_filter.mp hb).2
        exact Prod.ext he (ea.symm.trans (he.trans eb))
      · intro a _
        exact ⟨(a,a),by simp [S],rfl⟩
    have hsum : S.card + P.card = Fintype.card (Subtype T) ^ 2 := by
      simpa [S,P,Fintype.card_prod,pow_two] using
        (Finset.card_filter_add_card_filter_not (s := (univ : Finset (Subtype T × Subtype T)))
          (p := fun z => z.1 = z.2))
    rw [hS] at hsum
    have he : Fintype.card (Subtype T) ^ 2 =
        Fintype.card (Subtype T) + Fintype.card (Subtype T) * (Fintype.card (Subtype T) - 1) := by
      cases hn : Fintype.card (Subtype T) <;> simp [pow_two, Nat.mul_succ, Nat.add_comm]
    omega
  rw [← hc]
  symm
  refine card_bij (fun z _ => mix I true z.1.val z.2.val) ?_ ?_ ?_
  · intro z hz
    have hne : z.1.val ≠ z.2.val := fun h => (mem_filter.mp hz).2 (Subtype.ext h)
    exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _,edge_off D hI z.1.property z.2.property hne⟩,
      survives_iff_mixed.mpr ⟨z.1.val,z.2.val,z.1.property,z.2.property,rfl⟩⟩
  · intro a _ b _ he
    exact OAGeneralRigidity.mix_injective_of_partial D ⟨I,hI⟩ he
  · intro x hx
    obtain ⟨hxF,hxS⟩ := mem_filter.mp hx
    have hxoff := (mem_filter.mp hxF).2
    obtain ⟨u,v,hu,hv,hm⟩ := survives_iff_mixed.mp hxS
    have hn : u ≠ v := by
      rintro rfl
      have hxx : x = u := hm.trans (by funext i; simp [mix])
      exact hxoff (hxx ▸ hu)
    exact ⟨(⟨u,hu⟩,⟨v,hv⟩),mem_filter.mpr ⟨mem_univ _,fun h => hn (congrArg Subtype.val h)⟩,hm.symm⟩

/-- A double count of actual incidence between off-support words and all
oriented balanced coordinate cuts. No distribution assumptions are needed. -/
theorem visibility_sum_eq [Fintype A] (T : Word k A → Prop)
    [Fintype (Subtype T)] (D : ProjectionInjective T) :
    ∑ x ∈ (univ : Finset (Word k A)).filter (fun x => ¬ T x), (survivingCuts T x).card =
      (2*k).choose k * (Fintype.card (Subtype T) * (Fintype.card (Subtype T) - 1)) := by
  classical
  let F := (univ : Finset (Word k A)).filter fun x => ¬ T x
  let C := (univ : Finset (Fin (2*k))).powersetCard k
  calc
    _ = ∑ x ∈ F, ∑ I ∈ C, if Survives T x I then 1 else 0 := by
      apply sum_congr rfl
      intro x hx
      rw [← sum_filter]
      simp [C,survivingCuts]
    _ = ∑ I ∈ C, ∑ x ∈ F, if Survives T x I then 1 else 0 := sum_comm
    _ = ∑ _I ∈ C, Fintype.card (Subtype T) * (Fintype.card (Subtype T) - 1) := by
      apply sum_congr rfl
      intro I hI
      rw [← sum_filter]
      simpa [F] using
        visible_count_each_cut T D I (mem_powersetCard.mp hI).2
    _ = _ := by simp [C]
end
end OAGeneralCuts
#print axioms OAGeneralCuts.visible_count_each_cut
#print axioms OAGeneralCuts.visibility_sum_eq

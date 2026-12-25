import ShadowBound

namespace OAGeneralCuts
open Finset

/-- The smallest sum of two binomial weights with given total occurs at the balanced pair.
The hypothesis is a lower bound on the total, which handles slack in the distance estimate. -/
theorem choose_balanced_le (a b n t : ℕ) (hn : n ≤ a + b) :
    (n / 2).choose t + ((n + 1) / 2).choose t ≤ a.choose t + b.choose t := by
  have ordered : ∀ (b a : ℕ), a ≤ b → n ≤ a + b →
      (n / 2).choose t + ((n + 1) / 2).choose t ≤ a.choose t + b.choose t := by
    intro b
    induction b with
    | zero =>
      intro a ha he
      have hz : n = 0 := by omega
      subst n
      have hz' : a = 0 := by omega
      subst a
      simp
    | succ b ih =>
      intro a hab he
      by_cases hclose : b ≤ a
      · exact Nat.add_le_add (Nat.choose_le_choose t (by omega))
            (Nat.choose_le_choose t (by omega))
      · have ih' := ih (a+1) (by omega) (by omega)
        refine ih'.trans ?_
        cases t with
        | zero => simp
        | succ t =>
          rw [Nat.choose_succ_succ a t, Nat.choose_succ_succ b t]
          have hmon := Nat.choose_le_choose t (show a ≤ b by omega)
          simp only [Nat.succ_eq_add_one]
          omega
  rcases le_total a b with hab | hba
  · exact ordered b a hab hn
  · simpa only [Nat.add_comm (b.choose t) (a.choose t)] using
      ordered a b hba (by omega)

universe u
variable {k s : ℕ} {A : Type u}
local notation "P" => Fin (2*k)

noncomputable section
local instance (p : Prop) : Decidable p := Classical.propDecidable p

/-- Lower bound on the actual sum of weighted mandatory subsets of surviving cuts.
Each cut and its complement have a joint mandatory-cardinality budget of at least
`2*k-s`; balancing gives the optimal pair bound based on that information alone. -/
theorem surviving_weight_lower {T : Word k A → Prop} (H : StrongDistance T s)
    (hs : s < k) {x : Word k A} (hx : ¬T x) (t : ℕ) :
    (((2*k-s)/2).choose t + ((2*k-s+1)/2).choose t) * (survivingCuts T x).card
      ≤ 2*(∑ I ∈ survivingCuts T x, (mandatory T x I).card.choose t) := by
  classical
  let S := survivingCuts T x
  let f := fun I : Finset P => (mandatory T x I).card.choose t
  let w := ((2*k-s)/2).choose t + ((2*k-s+1)/2).choose t
  have he : (∑ I ∈ S, f Iᶜ) = ∑ I ∈ S, f I := by
    apply sum_nbij (fun I => Iᶜ)
    · exact fun _ h => compl_mem_survivingCuts h
    · intro I _ J _ h
      simpa only [compl_compl] using congrArg (fun K : Finset P => Kᶜ) h
    · intro J hJ
      exact ⟨Jᶜ,compl_mem_survivingCuts hJ,compl_compl J⟩
    · intros; rfl
  calc
    w * S.card = ∑ _I ∈ S, w := by simp [Nat.mul_comm]
    _ ≤ ∑ I ∈ S, (f I + f Iᶜ) := sum_le_sum (fun I hI =>
      choose_balanced_le _ _ _ t (mandatory_pair_card H hs hx hI))
    _ = 2*(∑ I ∈ S, f I) := by rw [sum_add_distrib,he]; omega

end
end OAGeneralCuts

#print axioms OAGeneralCuts.choose_balanced_le
#print axioms OAGeneralCuts.surviving_weight_lower

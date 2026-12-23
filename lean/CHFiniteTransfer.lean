import CHPower
import Mathlib.Data.Set.Card
import Mathlib.Data.Fintype.EquivFin

/-!
# Finite orders covered by the threshold 16933/50000

The input threshold is an explicit premise in this module. The separate
Lean 4.36 build discharges it with Houlberg's proof in Solution.lean.
-/

open Finset
open scoped Classical
noncomputable section
namespace CH

/-- Move a threshold on Fin n to arbitrary finite vertex sets. -/
theorem forcing_fin {p q : ℕ} (finite : ∀ (n : ℕ), 0 < n →
    ∀ E : Fin n → Fin n → Prop, (∀ i j, E i j → ¬ E j i) →
      (∀ i, p*n ≤ q*({j : Fin n | E i j} : Set (Fin n)).ncard) →
      ∃ i j k, E i j ∧ E j k ∧ E k i) : Forcing p q := by
  intro A G W ne o deg f
  let e : Fin W.card ≃ ↥W := (Fintype.equivFinOfCardEq (Fintype.card_coe W)).symm
  let g : Fin W.card → A := fun i => (e i).val
  have mem (i : Fin W.card) : g i ∈ W := (e i).property
  let E := fun i j => G (g i) (g j)
  have count (i : Fin W.card) : {j | E i j}.ncard = (out G W (g i)).card := by
    rw [← Set.ncard_coe_finset (out G W (g i))]
    refine Set.ncard_congr (fun j _ => g j)
      (fun j hj => mem_filter.mpr ⟨mem j,hj⟩) (fun a b _ _ eq => e.injective (Subtype.ext eq)) ?_
    intro x hx
    obtain ⟨xw,edge⟩ := mem_filter.mp hx
    obtain ⟨j,hj⟩ := e.surjective ⟨x,xw⟩
    have gx : g j = x := congrArg Subtype.val hj
    exact ⟨j,show G (g i) (g j) by rwa [gx],gx⟩
  have degree (i : Fin W.card) : p*W.card ≤ q*{j | E i j}.ncard := by
    rw [count]
    exact deg _ (mem i)
  obtain ⟨i,j,k,a,b,c⟩ := finite _ (card_pos.mpr ne) E
    (fun i j => o _ (mem i) _ (mem j)) degree
  exact f _ (mem i) _ (mem j) _ (mem k) a b c

variable {A : Type} {G : A → A → Prop} {W : Finset A}

/-- Orders covered by the strict shift, split by their residue modulo three. -/
def InRange (n : ℕ) : Prop :=
  n ≤ 65 ∨ (n % 3 = 1 ∧ n ≤ 187) ∨ (n % 3 = 2 ∧ n ≤ 125)

theorem finite_transfer (bound : Forcing 16933 50000)
    (ne : W.Nonempty) (o : Oriented G W) (d : ∀ v ∈ W, W.card ≤ 3*(out G W v).card)
    (size : InRange W.card) : ¬ Free G W := by
  apply forcing_shift bound A G W ((W.card+2)/3) ne o
  · intro x hx
    have := d x hx
    omega
  · have := card_pos.mpr ne
    unfold InRange at size
    omega

end CH
#print axioms CH.forcing_fin
#print axioms CH.finite_transfer

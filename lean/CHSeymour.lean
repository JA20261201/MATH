import CHReduction
import CHPotential

/-!
# Seymour's second-neighborhood theorem

We use the deletion argument of OpenAI (result 173) in a closed-neighborhood
form, followed by the extension proof of Bourneuf, Charbit, Coulomb and
Thomassé (arXiv:2611.32872). No hypothesis on triangles or symmetry.
-/
open Finset
open scoped Classical
noncomputable section
namespace CH
open SNC

variable {α : Type*} [DecidableEq α] {R : α → α → Prop} {V : Finset α}

theorem seymour (ne : V.Nonempty) (o : Oriented R V) :
    ∃ v ∈ V, (bd R V {v}).card ≤ (bd R V (reach R V {v})).card := by
  by_contra! fail
  obtain ⟨W,G,nw,og,bad,two⟩ := snc_reduction ne o fail
  obtain ⟨H,h,s,mn⟩ := minimize og
  have proper (i : α) (hi : i ∈ W) : res G W H i ≠ W := by
    intro eq
    have count := card_erase_of_mem hi
    have pos : (W.erase i).Nonempty := card_pos.mp (by omega)
    have lt := bad _ (erase_subset i W) pos (fun e => notMem_erase i W (e.symm ▸ hi))
    obtain ⟨v,hv⟩ := card_pos.mp (Nat.zero_lt_of_lt lt)
    obtain ⟨b,c⟩ := mem_sdiff.mp hv
    obtain ⟨vw,d⟩ := mem_filter.mp b
    have vi : v = i := Classical.byContradiction fun f => c (mem_erase.mpr ⟨f,vw⟩)
    subst v
    obtain ⟨u,hu,e⟩ := d.resolve_left c
    obtain ⟨u_ne,uw⟩ := mem_erase.mp hu
    have iu := restrict_res G H hi (show u ∈ res G W H i by rw [eq]; exact uw)
    exact u_ne (h.asym u uw i hi (h.big u uw (edge hi e)) iu)
  have less : total G W (fun i => reach G W (res G W H i)) < total G W (res G W H) :=
    sum_lt_sum_of_nonempty nw fun i hi =>
      bad _ (rsub G W H i) ⟨i,res_self h hi⟩ (proper i hi)
  exact (not_lt_of_ge (mn _ (turn h))) (less.trans_le (potential h s))

end CH

#print axioms CH.seymour

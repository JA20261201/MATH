import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Union
import Mathlib.Data.Finset.Max
import Mathlib.Data.Finset.Powerset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.Card
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.GCongr

/-!
# Oriented graphs on finite vertex sets

The relation is defined on an ambient type. All graph properties are restricted
to the finite set in question, so passing to an induced subgraph just changes
that set. The boundary counts vertices outside the set, not arcs.
-/

open Finset
open scoped Classical
noncomputable section
namespace CH

variable {α β : Type*} {R : α → α → Prop} {V S T B C : Finset α} {r : ℕ}

/-- Out-neighbors of a vertex in a target set. -/
def out (R : α → α → Prop) (V : Finset α) (v : α) :=
  V.filter (fun w => R v w)

variable [DecidableEq α] in
/-- Closed out-neighborhood of a set within the designated vertex set. -/
def reach (R : α → α → Prop) (V S : Finset α) :=
  V.filter (fun w => w ∈ S ∨ ∃ v ∈ S, R v w)

variable [DecidableEq α] in
/-- External out-boundary. -/
def bd (R : α → α → Prop) (V S : Finset α) :=
  reach R V S \ S

/-- Vertex transitivity of the induced graph. An automorphism of the finite
part can be extended by the identity off that part. -/
def VT (R : α → α → Prop) (V : Finset α) :=
  ∀ x ∈ V, ∀ y ∈ V, ∃ e : Equiv.Perm α, e x = y ∧ (∀ v, e v ∈ V ↔ v ∈ V) ∧
    ∀ u ∈ V, ∀ v ∈ V, R (e u) (e v) ↔ R u v

def Reg (R : α → α → Prop) (V : Finset α) (r : ℕ) :=
  ∀ v ∈ V, (out R V v).card = r ∧ (out (flip R) V v).card = r

def Oriented (R : α → α → Prop) (V : Finset α) :=
  ∀ u ∈ V, ∀ v ∈ V, R u v → ¬ R v u

/-- There is no directed triangle. -/
def Free (R : α → α → Prop) (V : Finset α) :=
  ∀ a ∈ V, ∀ b ∈ V, ∀ c ∈ V, R a b → R b c → ¬ R c a

/-- Disjoint sets with no arc from the first to the second. -/
def Gap (R : α → α → Prop) (B C : Finset α) :=
  Disjoint B C ∧ ∀ b ∈ B, ∀ c ∈ C, ¬ R b c

theorem filter_card_sum (X : Finset α) (p : α → Prop) :
    (X.filter p).card = ∑ x ∈ X, if p x then 1 else 0 := by
  rw [← sum_filter]
  simp

/-- Count incidences in a finite bipartite relation in both directions. -/
theorem double_count (X : Finset α) (Y : Finset β) (R : α → β → Prop) :
    ∑ x ∈ X, (Y.filter (R x)).card = ∑ y ∈ Y, (X.filter fun x => R x y).card := by
  simp only [filter_card_sum]
  exact sum_comm

theorem VT.rev (h : VT R V) : VT (flip R) V := by
  intro x hx y hy
  obtain ⟨e, ex, hV, hR⟩ := h x hx y hy
  exact ⟨e, ex, hV, fun u hu v hv => hR v hv u hu⟩

private theorem VT.const_out (h : VT R V) (x y : α) (hx : x ∈ V) (hy : y ∈ V) :
    (out R V x).card = (out R V y).card := by
  obtain ⟨e, rfl, hV, hR⟩ := h x hx y hy
  refine card_equiv e (fun v => ?_)
  simp only [out, mem_filter, hV]
  exact and_congr_right (fun hv => (hR x hx v hv).symm)

/-- Transitivity makes both degrees constant. Counting arcs equates them. -/
theorem VT.reg (h : VT R V) : ∃ r, Reg R V r := by
  by_cases hV : V.Nonempty
  · obtain ⟨x,hx⟩ := hV
    have a : ∀ y ∈ V, (out R V y).card = (out R V x).card :=
      fun y hy => h.const_out y x hy hx
    have b : ∀ y ∈ V, (out (flip R) V y).card = (out (flip R) V x).card :=
      fun y hy => h.rev.const_out y x hy hx
    have c : ∑ y ∈ V, (out R V y).card = ∑ y ∈ V, (out (flip R) V y).card :=
      double_count V V R
    rw [sum_const_nat a, sum_const_nat b] at c
    exact ⟨_, fun y hy => ⟨a y hy, (b y hy).trans
      (Nat.eq_of_mul_eq_mul_left (card_pos.mpr ⟨x,hx⟩) c.symm)⟩⟩
  · exact ⟨0, fun x hx => (hV ⟨x,hx⟩).elim⟩

theorem Reg.rev (h : Reg R V r) : Reg (flip R) V r :=
  fun x hx => (h x hx).symm

theorem Oriented.rev (h : Oriented R V) : Oriented (flip R) V :=
  fun u hu v hv => h v hv u hu

theorem Free.rev (h : Free R V) : Free (flip R) V :=
  fun a ha b hb c hc hba hcb => h c hc b hb a ha hcb hba

theorem Gap.rev (h : Gap R B C) : Gap (flip R) C B :=
  ⟨h.1.symm, fun c hc b hb => h.2 b hb c hc⟩

theorem Free.sub (h : Free R V) (s : S ⊆ V) : Free R S :=
  fun a ha b hb c hc => h a (s ha) b (s hb) c (s hc)

theorem Oriented.sub (h : Oriented R V) (s : S ⊆ V) : Oriented R S :=
  fun a ha b hb => h a (s ha) b (s hb)

variable [DecidableEq α]

theorem sub_reach (R : α → α → Prop) (s : S ⊆ V) : S ⊆ reach R V S :=
  fun _ hx => mem_filter.mpr ⟨s hx, Or.inl hx⟩

theorem bd_card (R : α → α → Prop) (s : S ⊆ V) :
    (bd R V S).card + S.card = (reach R V S).card :=
  card_sdiff_add_card_eq_card (sub_reach R s)

theorem reach_mono (R : α → α → Prop) (V : Finset α) (st : S ⊆ T) :
    reach R V S ⊆ reach R V T := by
  intro w hw
  obtain ⟨hv,hs⟩ := mem_filter.mp hw
  refine mem_filter.mpr ⟨hv, ?_⟩
  rcases hs with hs | ⟨v,hv,he⟩
  · exact Or.inl (st hs)
  · exact Or.inr ⟨v, st hv, he⟩

/-- Submodularity of the external out-boundary. -/
theorem submod (R : α → α → Prop) (s : S ⊆ V) (t : T ⊆ V) :
    (bd R V (S ∩ T)).card + (bd R V (S ∪ T)).card ≤
      (bd R V S).card + (bd R V T).card := by
  have hi : reach R V (S ∩ T) ⊆ reach R V S ∩ reach R V T :=
    subset_inter (reach_mono R V inter_subset_left) (reach_mono R V inter_subset_right)
  have hu : reach R V (S ∪ T) ⊆ reach R V S ∪ reach R V T := by
    intro w hw
    obtain ⟨hv,hs⟩ := mem_filter.mp hw
    rcases hs with hw | ⟨v,hv',he⟩
    · rcases mem_union.mp hw with hw | hw
      · exact mem_union_left _ (mem_filter.mpr ⟨hv, Or.inl hw⟩)
      · exact mem_union_right _ (mem_filter.mpr ⟨hv, Or.inl hw⟩)
    · rcases mem_union.mp hv' with hv' | hv'
      · exact mem_union_left _ (mem_filter.mpr ⟨hv, Or.inr ⟨v,hv',he⟩⟩)
      · exact mem_union_right _ (mem_filter.mpr ⟨hv, Or.inr ⟨v,hv',he⟩⟩)
  have i := card_le_card hi
  have u := card_le_card hu
  have f := card_union_add_card_inter S T
  have g := card_union_add_card_inter (reach R V S) (reach R V T)
  have i' := bd_card R (inter_subset_left.trans s : S ∩ T ⊆ V)
  have u' := bd_card R (union_subset s t)
  have s' := bd_card R s
  have t' := bd_card R t
  omega

theorem gap_card (s : B ⊆ V) (t : C ⊆ V) (g : Gap R B C) :
    B.card + C.card + (bd R V B).card ≤ V.card := by
  have d : Disjoint (reach R V B) C := by
    refine disjoint_left.mpr (fun c hc hc' => ?_)
    rcases (mem_filter.mp hc).2 with hb | ⟨b,hb,he⟩
    · exact disjoint_left.mp g.1 hb hc'
    · exact g.2 b hb c hc' he
  have a : (reach R V B ∪ C).card ≤ V.card := card_le_card (union_subset (filter_subset _ V) t)
  rw [card_union_of_disjoint d, ← bd_card R s] at a
  omega

#print axioms CH.VT.reg
#print axioms CH.submod
#print axioms CH.gap_card
end CH

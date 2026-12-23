import CHBase

/-!
# Oriented extensions and residuals

Independent formalization of the extension argument of Bourneuf, Charbit,
Coulomb and Thomassé, arXiv:2611.32872, Section 2. Rows include their
diagonal vertex. Boundaries are taken in the original graph.
-/

open Finset
open scoped Classical
noncomputable section
namespace CH.SNC

variable {α : Type*} [DecidableEq α] {G : α → α → Prop} {V : Finset α}
  {H K : α → Finset α} {i j : α}

structure Ext (G : α → α → Prop) (V : Finset α) (H : α → Finset α) : Prop where
  sub : ∀ i ∈ V, H i ⊆ V
  big : ∀ i ∈ V, reach G V {i} ⊆ H i
  asym : ∀ i ∈ V, ∀ j ∈ V, j ∈ H i → i ∈ H j → i = j

def total (G : α → α → Prop) (V : Finset α) (H : α → Finset α) : ℕ :=
  ∑ x ∈ V, (bd G V (H x)).card

def Allowed (V : Finset α) (H : α → Finset α) (i : α) (T : Finset α) : Prop :=
  T ⊆ V ∧ ∀ j ∈ T, i ∈ H j → i = j

def Saturated (G : α → α → Prop) (V : Finset α) (H : α → Finset α) : Prop :=
  ∀ i ∈ V, ∀ T, H i ⊆ T → Allowed V H i T → (bd G V (H i)).card ≤ (bd G V T).card

def res (G : α → α → Prop) (V : Finset α) (H : α → Finset α) (i : α) : Finset α :=
  V.filter fun j => ∀ u ∈ V, i ∈ reach G V {u} → j ∈ H u

theorem rsub (G : α → α → Prop) (V : Finset α) (H : α → Finset α) (i : α) :
    res G V H i ⊆ V := filter_subset _ _

theorem diag (G : α → α → Prop) (hi : i ∈ V) : i ∈ reach G V {i} :=
  mem_filter.mpr ⟨hi,.inl (mem_singleton_self _)⟩

theorem edge {u : α} (hj : j ∈ V) (e : G u j) : j ∈ reach G V {u} :=
  mem_filter.mpr ⟨hj,.inr ⟨_,mem_singleton_self u,e⟩⟩

theorem restrict_res (G : α → α → Prop) (H : α → Finset α)
    (hi : i ∈ V) : res G V H i ⊆ H i :=
  fun _ hj => (mem_filter.mp hj).2 i hi (diag G hi)

theorem initial (o : Oriented G V) : Ext G V (fun v => reach G V {v}) := by
  refine ⟨fun _ _ => filter_subset _ _,fun _ _ => Subset.rfl,?_⟩
  intro a ha b hb ab ba
  rcases (mem_filter.mp ab).2 with e|⟨x,hx,ex⟩
  · exact (mem_singleton.mp e).symm
  rcases (mem_filter.mp ba).2 with e|⟨y,hy,ey⟩
  · exact mem_singleton.mp e
  rw [mem_singleton.mp hx] at ex
  rw [mem_singleton.mp hy] at ey
  exact (o a ha b hb ex ey).elim

theorem res_self (h : Ext G V H) (hi : i ∈ V) : i ∈ res G V H i :=
  mem_filter.mpr ⟨hi,fun u hu e => h.big u hu e⟩

theorem turn (h : Ext G V H) : Ext G V (fun i => reach G V (res G V H i)) := by
  refine ⟨fun _ _ => filter_subset _ _,fun _ hi =>
    reach_mono _ _ (singleton_subset_iff.mpr (res_self h hi)),?_⟩
  have path {x y : α} (hy : y ∈ reach G V (res G V H x)) :
      ∃ u ∈ res G V H x, y ∈ reach G V {u} := by
    rcases (mem_filter.mp hy).2 with a|⟨u,hu,b⟩
    · exact ⟨y,a,diag G (mem_filter.mp hy).1⟩
    · exact ⟨u,hu,edge (mem_filter.mp hy).1 b⟩
  intro i hi j hj ij ji
  obtain ⟨u,iu,uj⟩ := path ij
  obtain ⟨v,jv,vi⟩ := path ji
  have hu := rsub G V H i iu
  have hv := rsub G V H j jv
  have e := h.asym u hu v hv ((mem_filter.mp jv).2 u hu uj) ((mem_filter.mp iu).2 v hv vi)
  subst v
  exact (h.asym i hi u hu (restrict_res G H hi iu) (h.big u hu vi)).trans
    (h.asym u hu j hj (h.big u hu uj) (restrict_res G H hj jv))

end CH.SNC

#print axioms CH.SNC.turn

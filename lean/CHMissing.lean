import CHIsolated

/-!
# Counting arcs through missing adjacencies

A vertex v with at least m-r out-neighbors in Z leaves at most r
other vertices there. Each such vertex t has an incoming arc from an
out-neighbor z of v. Every path from t to v through Y uses a vertex
nonadjacent to z, giving at most r choices.
-/

open Finset
open scoped Classical
noncomputable section
namespace CH.Triple

variable {α : Type*} [DecidableEq α] {R : α → α → Prop}
    {X Y Z V : Finset α} {m r : ℕ}

/-- Each vertex on a safe side has at least m-r neighbors across the pair. -/
theorem cross_degree (h : Triple R X Y Z V m r) (ok : Safe R Y Z (m-r))
    {y : α} (hy : y ∈ Y) :
    m-r ≤ (out R Z y).card + (out (flip R) Z y).card := by
  rw [h.rot.match_degree ok hy]
  refine le_trans (h.rot.row hy).ge ?_
  exact Nat.add_le_add_right (min_le_left _ _) _

/-- At most r² arcs from Z enter the predecessors of v in Y. Only the
cap on vertices of Z relative to Y is needed. -/
theorem loss_in (h : Triple R X Y Z V m r) (ok' : Safe R Z Y (m-r))
    {v : α} (hv : v ∈ X) (a : m-r ≤ (out R Z v).card) :
    (∑ y ∈ out (flip R) Y v, (out (flip R) Z y).card) ≤ r*r := by
  let B := out (flip R) Y v
  let T := Z \ out R Z v
  have small : T.card ≤ r := by
    unfold T
    rw [card_sdiff_of_subset (show out R Z v ⊆ Z from filter_subset _ _), h.sz]
    omega
  have incoming : ∀ y ∈ B, (out (flip R) Z y).card ≤ (out (flip R) T y).card := by
    intro y hy
    obtain ⟨hyY, yv⟩ := mem_filter.mp hy
    refine card_le_card ?_
    intro z hz
    obtain ⟨hzZ, zy⟩ := mem_filter.mp hz
    refine mem_filter.mpr ⟨mem_sdiff.mpr ⟨hzZ, ?_⟩, zy⟩
    intro vz
    exact h.f v (h.sub hv) z (h.rot.rot.sub hzZ) y (h.rot.sub hyY) (mem_filter.mp vz).2 zy yv
  have upper : ∀ t ∈ T, (out R B t).card ≤ r := by
    intro t ht
    obtain ⟨htZ, miss⟩ := mem_sdiff.mp ht
    have covered := cover_large h.ez h.sz h.large (show out R Z v ⊆ Z from filter_subset _ _) a
    have inside : t ∈ reach R Z (out R Z v) := covered.symm ▸ htZ
    obtain ⟨z,hz,zt⟩ := (mem_filter.mp inside).2.resolve_left miss
    obtain ⟨hzZ,vz⟩ := mem_filter.mp hz
    have adj : out R Y z ∪ out (flip R) Y z ⊆ Y :=
      union_subset (filter_subset _ _) (filter_subset _ _)
    have dis : Disjoint (out R Y z) (out (flip R) Y z) := by
      refine disjoint_left.mpr fun y hy hy' => ?_
      obtain ⟨hyY,zy⟩ := mem_filter.mp hy
      exact h.o z (h.rot.rot.sub hzZ) y (h.rot.sub hyY) zy (mem_filter.mp hy').2
    have sub : out R B t ⊆ Y \ (out R Y z ∪ out (flip R) Y z) := by
      intro y hy
      obtain ⟨hyB,ty⟩ := mem_filter.mp hy
      obtain ⟨hyY,yv⟩ := mem_filter.mp hyB
      refine mem_sdiff.mpr ⟨hyY, ?_⟩
      intro e
      rcases mem_union.mp e with zy | yz
      · exact h.f v (h.sub hv) z (h.rot.rot.sub hzZ) y (h.rot.sub hyY)
          vz (mem_filter.mp zy).2 yv
      · exact h.f z (h.rot.rot.sub hzZ) t (h.rot.rot.sub htZ) y (h.rot.sub hyY)
          zt ty (mem_filter.mp yz).2
    have cap := card_le_card sub
    rw [card_sdiff_of_subset adj, card_union_of_disjoint dis, h.sy] at cap
    have := h.swap.rot.cross_degree ok' hzZ
    omega
  calc
    _ ≤ ∑ y ∈ B, (out (flip R) T y).card := sum_le_sum incoming
    _ = ∑ z ∈ T, (out R B z).card := (double_count T B R).symm
    _ ≤ ∑ _ ∈ T, r := sum_le_sum upper
    _ = T.card * r := sum_const_nat (fun _ _ => rfl)
    _ ≤ _ := Nat.mul_le_mul_right _ small

end CH.Triple

#print axioms CH.Triple.cross_degree
#print axioms CH.Triple.loss_in

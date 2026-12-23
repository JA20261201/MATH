import CHIsolated

/-!
# Counting arcs leaving the out-neighbors of a witness

All their arcs to Y land outside the predecessors of v. Each target t
has an arc to some predecessor y of v. Every possible source in Z must
then be nonadjacent to y, so there are at most r choices.
-/

open Finset
open scoped Classical
noncomputable section
namespace CH.Triple

variable {α : Type*} [DecidableEq α] {R : α → α → Prop}
    {X Y Z V : Finset α} {m r : ℕ}

/-- At most r² arcs enter Y from the out-neighbors of v in Z. -/
theorem loss_out (h : Triple R X Y Z V m r) (ok : Safe R Y Z (m-r))
    {v : α} (hv : v ∈ X) (big : m-r < (out (flip R) Y v).card) :
    (∑ z ∈ out R Z v, (out R Y z).card) ≤ r*r := by
  let A := out R Z v
  let B := out (flip R) Y v
  let T := Y \ B
  have small : T.card < r := by
    have sub : B ⊆ Y := filter_subset _ _
    change m-r < B.card at big
    unfold T
    rw [card_sdiff_of_subset sub, h.sy]
    have bound := (card_le_card sub).trans h.sy.le
    omega
  have outgoing : ∀ z ∈ A, (out R Y z).card ≤ (out R T z).card := by
    intro z hz
    obtain ⟨hzZ, vz⟩ := mem_filter.mp hz
    refine card_le_card ?_
    intro t ht
    obtain ⟨htY, zt⟩ := mem_filter.mp ht
    refine mem_filter.mpr ⟨mem_sdiff.mpr ⟨htY, ?_⟩, zt⟩
    intro tv
    exact h.f v (h.sub hv) z (h.rot.rot.sub hzZ) t (h.rot.sub htY) vz zt (mem_filter.mp tv).2
  have upper : ∀ t ∈ T, (out (flip R) A t).card ≤ r := by
    intro t ht
    have htY := (mem_sdiff.mp ht).1
    have sends : ∃ y ∈ B, R t y := by
      by_contra miss
      have sub : out R Y t ⊆ T := by
        intro y hy
        obtain ⟨hyY, ty⟩ := mem_filter.mp hy
        exact mem_sdiff.mpr ⟨hyY, fun hyB => miss ⟨y,hyB,ty⟩⟩
      have cap := card_le_card sub
      rw [(h.ry t htY).1] at cap
      exact (not_le_of_gt small) cap
    obtain ⟨y,hy,ty⟩ := sends
    obtain ⟨hyY,yv⟩ := mem_filter.mp hy
    have adj : out R Z y ∪ out (flip R) Z y ⊆ Z :=
      union_subset (filter_subset _ _) (filter_subset _ _)
    have dis : Disjoint (out R Z y) (out (flip R) Z y) := by
      refine disjoint_left.mpr fun z hz hz' => ?_
      obtain ⟨hzZ,yz⟩ := mem_filter.mp hz
      exact h.o y (h.rot.sub hyY) z (h.rot.rot.sub hzZ) yz (mem_filter.mp hz').2
    have sub : out (flip R) A t ⊆ Z \ (out R Z y ∪ out (flip R) Z y) := by
      intro z hz
      obtain ⟨hzA,zt⟩ := mem_filter.mp hz
      obtain ⟨hzZ,vz⟩ := mem_filter.mp hzA
      refine mem_sdiff.mpr ⟨hzZ, ?_⟩
      intro e
      rcases mem_union.mp e with yz | zy
      · exact h.f z (h.rot.rot.sub hzZ) t (h.rot.sub htY) y (h.rot.sub hyY)
          zt ty (mem_filter.mp yz).2
      · exact h.f v (h.sub hv) z (h.rot.rot.sub hzZ) y (h.rot.sub hyY)
          vz (mem_filter.mp zy).2 yv
    have cap := card_le_card sub
    rw [card_sdiff_of_subset adj, card_union_of_disjoint dis, h.sz] at cap
    have := h.rot.match_degree ok hyY
    have := h.rot.row hyY
    omega
  calc
    _ ≤ ∑ z ∈ A, (out R T z).card := sum_le_sum outgoing
    _ = ∑ t ∈ T, (out (flip R) A t).card := double_count A T R
    _ ≤ ∑ _ ∈ T, r := sum_le_sum upper
    _ = T.card * r := sum_const_nat (fun _ _ => rfl)
    _ ≤ _ := Nat.mul_le_mul_right _ small.le

end CH.Triple

#print axioms CH.Triple.loss_out

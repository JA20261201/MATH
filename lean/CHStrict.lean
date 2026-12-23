import CHTight

/-!
# A strict inequality forced by a large incoming neighborhood

When the clipped count from Z to Y equals the actual count, no vertex
of Z can reach an oversized subset of Y. If such a subset sends to v,
at least one of its vertices misses some potential incoming arcs from Z.
-/

open Finset
open scoped Classical
noncomputable section
namespace CH.Triple

variable {α : Type*} [DecidableEq α] {R : α → α → Prop}
    {X Y Z V : Finset α} {m r : ℕ}

/-- Equality of clipped and actual counts rules out any loss at a single source. -/
theorem raw_cap (h : Triple R X Y Z V m r) (ok : Safe R Y Z (m-r))
    {z : α} (hz : z ∈ Z) : (out R Y z).card ≤ m-r := by
  have eq : (∑ t ∈ Z, (out R Y t).card) = clipped R Z Y (m-r) := by
    calc
      _ = ∑ y ∈ Y, (out (flip R) Z y).card := double_count Z Y R
      _ = clipped R Y X (m-r) := sum_congr rfl fun _ hy => h.rot.match_degree ok hy
      _ = _ := Nat.add_left_cancel (h.rot.tight.2.1.trans h.rot.tight.1.symm)
  by_contra! excess
  have lt : clipped R Z Y (m-r) < ∑ t ∈ Z, (out R Y t).card :=
    sum_lt_sum (fun _ _ => min_le_left _ _)
      ⟨z, hz, lt_of_le_of_lt (min_le_right _ _) excess⟩
  exact (ne_of_lt lt) eq.symm

/-- A vertex receiving more than m-r arcs from Y and sending at least
m-r arcs to Z has a predecessor in Y receiving fewer than r arcs from Z. -/
theorem strict_in (h : Triple R X Y Z V m r) (ok : Safe R Y Z (m-r))
    {v : α} (hv : v ∈ X) (big : m-r < (out (flip R) Y v).card)
    (a : m-r ≤ (out R Z v).card) :
    ∃ y ∈ Y, R y v ∧ (out (flip R) Z y).card < r := by
  by_contra! full
  have pos : 0 < r := by
    have bound : (out (flip R) Y v).card ≤ Y.card := card_le_card (filter_subset _ _)
    rw [h.sy] at bound
    omega
  have small : (Z \ out R Z v).card ≤ r := by
    rw [card_sdiff_of_subset (show out R Z v ⊆ Z from filter_subset _ _), h.sz]
    omega
  have all : ∀ y ∈ out (flip R) Y v, out (flip R) Z y = Z \ out R Z v := by
    intro y hy
    obtain ⟨hyY, yv⟩ := mem_filter.mp hy
    refine eq_of_subset_of_card_le ?_ (small.trans (full y hyY yv))
    intro z hz
    obtain ⟨hzZ, zy⟩ := mem_filter.mp hz
    exact mem_sdiff.mpr ⟨hzZ, fun vz =>
      h.f v (h.sub hv) z (h.rot.rot.sub hzZ) y (h.rot.sub hyY) (mem_filter.mp vz).2 zy yv⟩
  obtain ⟨y, hy⟩ := card_pos.mp (Nat.zero_le _ |>.trans_lt big)
  have nonempty := pos.trans_le (full y (mem_filter.mp hy).1 (mem_filter.mp hy).2)
  rw [all y hy] at nonempty
  obtain ⟨z, hz⟩ := card_pos.mp nonempty
  have sub : out (flip R) Y v ⊆ out R Y z := by
    intro t ht
    have hz' : z ∈ out (flip R) Z t := (all t ht).symm ▸ hz
    exact mem_filter.mpr ⟨(mem_filter.mp ht).1, (mem_filter.mp hz').2⟩
  exact (not_le_of_gt big) ((card_le_card sub).trans (h.raw_cap ok (mem_sdiff.mp hz).1))

end CH.Triple

#print axioms CH.Triple.raw_cap
#print axioms CH.Triple.strict_in

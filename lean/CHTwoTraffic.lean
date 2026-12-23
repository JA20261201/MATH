import CHProfiles

/-!
# Incidences with the three extra vertices when the defects are 1 and 2

This bound applies in both directions.
-/
open Finset
open scoped Classical
noncomputable section
namespace CH

variable {α : Type*} [DecidableEq α] {R : α → α → Prop}
    {X Y Z B C : Finset α} {r s : ℕ}


theorem two_traffic {u : ℕ} (xy : Disjoint X Y) (rest : Disjoint (X ∪ Y) Z)
    (o : Oriented R (X ∪ Y ∪ Z)) (f : Free R (X ∪ Y ∪ Z))
    (d : ∀ v ∈ X ∪ Y ∪ Z, r+s+2 ≤ (out R (X ∪ Y ∪ Z) v).card)
    (ty : VT R Y) (gx : Reg R X r) (gy : Reg R Y s)
    (sy : Y.card = 3*s+u) (small : u ≤ 2) (tz : Z.card = 3) {z : α} (hz : z ∈ Z) :
    r*(out R Y z).card ≤ (X.card - (out (flip R) X z).card)*(s+u) := by
  let T := X \ out (flip R) X z
  let D := out R Y z
  have xv : X ⊆ X ∪ Y ∪ Z := subset_union_left.trans subset_union_left
  have yv : Y ⊆ X ∪ Y ∪ Z := subset_union_right.trans subset_union_left
  have zv : z ∈ X ∪ Y ∪ Z := mem_union_right _ hz
  have split (v : α) (hv : v ∈ X ∪ Y ∪ Z) (miss : ¬ R v z) :
      r+s ≤ (out R X v).card + (out R Y v).card := by
    have e : (out R Z v).card < Z.card := by
      apply card_lt_card
      exact (ssubset_iff_of_subset (filter_subset _ _)).mpr
        ⟨z,hz,fun vz => miss (mem_filter.mp vz).2⟩
    have h := d v hv
    unfold out at h e ⊢
    rw [filter_union,card_union_of_disjoint (disjoint_filter_filter rest),
      filter_union,card_union_of_disjoint (disjoint_filter_filter xy)] at h
    omega
  have lo (y : α) (hy : y ∈ D) : r ≤ (out R T y).card := by
    obtain ⟨yy,zy⟩ := mem_filter.mp hy
    have h := split y (yv yy) (o z zv y (yv yy) zy)
    rw [(gy y yy).1] at h
    have sub : out R X y ⊆ out R T y := by
      intro x hx
      obtain ⟨xx,yx⟩ := mem_filter.mp hx
      exact mem_filter.mpr ⟨mem_sdiff.mpr ⟨xx,fun xz =>
        f z zv y (yv yy) x (xv xx) zy yx (mem_filter.mp xz).2⟩,yx⟩
    exact le_trans (by omega) (card_le_card sub)

  have hi (x : α) (hx : x ∈ T) : (out (flip R) D x).card ≤ s+u := by
    obtain ⟨xx,miss⟩ := mem_sdiff.mp hx
    have h := split x (xv xx) (fun xz => miss (mem_filter.mpr ⟨xx,xz⟩))
    rw [(gx x xx).1] at h
    have := (Remainder.cut_profile o f yv ty gy (xv xx)).2
    have sub : out (flip R) D x ⊆ out (flip R) Y x :=
      filter_subset_filter _ (filter_subset _ _)
    have := card_le_card sub
    omega
  have eq : (∑ y ∈ D, (out R T y).card) = ∑ x ∈ T, (out (flip R) D x).card :=
    double_count D T R
  have h := (sum_le_sum lo).trans (eq.le.trans (sum_le_sum hi))
  rw [sum_const_nat (fun _ _ => rfl),sum_const_nat (fun _ _ => rfl),
    Nat.mul_comm D.card,show T.card = X.card - (out (flip R) X z).card from
      card_sdiff_of_subset (filter_subset _ _)] at h
  exact h

end CH
#print axioms CH.two_traffic

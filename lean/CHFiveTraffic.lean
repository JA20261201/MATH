import CHInCap

/-!
# Arcs from the successors of a remainder vertex

If z has D successors in Y, none can send to the predecessors of z in X.
Each of the remaining vertices of X has at most two successors in Z, which
limits how many arcs it can receive from D.
-/

open Finset
open scoped Classical
noncomputable section
namespace CH

variable {α : Type*} [DecidableEq α] {R : α → α → Prop}
    {X Y Z B C : Finset α} {r s : ℕ}

private theorem five_incoming (o : Oriented R Y) (f : Free R Y)
    (ty : VT R Y) (gy : Reg R Y s) (sy : Y.card = 3*s+5)
    (bs : B ⊆ Y) (cs : C ⊆ Y) (gap : Gap R B C) (lo : s+1 ≤ B.card) :
    C.card ≤ s+5 ∧ (s = 1 → C.card ≤ 5) := by
  constructor
  · by_contra! bad
    have := cut_sharp o f ty gy bs cs gap (by omega) (by omega)
    omega
  intro one
  by_contra! big
  have small := gap_card bs cs gap
  have d : MinThird R B := by
    intro b hb
    have sub : out R Y b ⊆ out R B b ∪ bd R Y B := by
      intro u hu
      obtain ⟨uy,bu⟩ := mem_filter.mp hu
      by_cases ub : u ∈ B
      · exact mem_union_left _ (mem_filter.mpr ⟨ub,bu⟩)
      exact mem_union_right _ (mem_sdiff.mpr
        ⟨mem_filter.mpr ⟨uy,.inr ⟨b,hb,bu⟩⟩,ub⟩)
    have := (card_le_card sub).trans (card_union_le _ _)
    have := (gy b (bs hb)).1
    omega
  obtain ⟨b,hb⟩ := card_pos.mp (show 0 < B.card by omega)
  have := indegree_half (o.sub bs) (f.sub bs) d hb
  omega

/-- Count arcs from the successors of z in Y to the vertices of X which
do not send to z. The degree-one case improves the upper factor by one. -/
theorem five_traffic (xy : Disjoint X Y) (rest : Disjoint (X ∪ Y) Z)
    (o : Oriented R (X ∪ Y ∪ Z)) (f : Free R (X ∪ Y ∪ Z))
    (d : ∀ v ∈ X ∪ Y ∪ Z, r+s+3 ≤ (out R (X ∪ Y ∪ Z) v).card)
    (ty : VT R Y) (gx : Reg R X r) (gy : Reg R Y s)
    (sy : Y.card = 3*s+5) (tz : Z.card = 3) {z : α} (hz : z ∈ Z) :
    (r+1)*(out R Y z).card ≤ (X.card - (out (flip R) X z).card)*(s+5) ∧
    (s=1 → (r+1)*(out R Y z).card ≤ (X.card - (out (flip R) X z).card)*5) := by
  let T := X \ out (flip R) X z
  let D := out R Y z
  have xv : X ⊆ X ∪ Y ∪ Z := subset_union_left.trans subset_union_left
  have yv : Y ⊆ X ∪ Y ∪ Z := subset_union_right.trans subset_union_left
  have zv : z ∈ X ∪ Y ∪ Z := mem_union_right _ hz
  have split (v : α) (hv : v ∈ X ∪ Y ∪ Z) (miss : ¬ R v z) :
      r+s+1 ≤ (out R X v).card + (out R Y v).card := by
    have e : (out R Z v).card < Z.card := by
      apply card_lt_card
      exact (ssubset_iff_of_subset (filter_subset _ _)).mpr
        ⟨z,hz,fun vz => miss (mem_filter.mp vz).2⟩
    have h := d v hv
    unfold out at h e ⊢
    rw [filter_union,card_union_of_disjoint (disjoint_filter_filter rest),
      filter_union,card_union_of_disjoint (disjoint_filter_filter xy)] at h
    omega
  have lo (y : α) (hy : y ∈ D) : r+1 ≤ (out R T y).card := by
    obtain ⟨yy,zy⟩ := mem_filter.mp hy
    have h := split y (yv yy) (o z zv y (yv yy) zy)
    rw [(gy y yy).1] at h
    have sub : out R X y ⊆ out R T y := by
      intro x hx
      obtain ⟨xx,yx⟩ := mem_filter.mp hx
      exact mem_filter.mpr ⟨mem_sdiff.mpr ⟨xx,fun xz =>
        f z zv y (yv yy) x (xv xx) zy yx (mem_filter.mp xz).2⟩,yx⟩
    exact le_trans (by omega) (card_le_card sub)
  have hi (x : α) (hx : x ∈ T) :
      (out (flip R) D x).card ≤ s+5 ∧ (s = 1 → (out (flip R) D x).card ≤ 5) := by
    obtain ⟨xx,miss⟩ := mem_sdiff.mp hx
    have h := split x (xv xx) (fun xz => miss (mem_filter.mpr ⟨xx,xz⟩))
    rw [(gx x xx).1] at h
    have gap : Gap R (out R Y x) (out (flip R) D x) := by
      constructor
      · refine disjoint_left.mpr fun u hu hu' => ?_
        obtain ⟨uy,xu⟩ := mem_filter.mp hu
        exact o x (xv xx) u (yv uy) xu (mem_filter.mp hu').2
      · intro u hu v hv uv
        obtain ⟨uy,xu⟩ := mem_filter.mp hu
        obtain ⟨vd,vx⟩ := mem_filter.mp hv
        exact f x (xv xx) u (yv uy) v (yv (mem_filter.mp vd).1) xu uv vx
    exact five_incoming (o.sub yv) (f.sub yv) ty gy sy (filter_subset _ _)
      ((filter_subset _ _).trans (show D ⊆ Y from filter_subset _ _)) gap
      (by change s+1 ≤ (out R Y x).card; omega)
  have count (k : ℕ) (bound : ∀ x ∈ T, (out (flip R) D x).card ≤ k) :
      (r+1)*D.card ≤ (X.card - (out (flip R) X z).card)*k := by
    have eq : (∑ y ∈ D, (out R T y).card) = ∑ x ∈ T, (out (flip R) D x).card :=
      double_count D T R
    have h := (sum_le_sum lo).trans (eq.le.trans (sum_le_sum bound))
    rw [sum_const_nat (fun _ _ => rfl),sum_const_nat (fun _ _ => rfl),
      Nat.mul_comm D.card,show T.card = X.card - (out (flip R) X z).card from
        card_sdiff_of_subset (filter_subset _ _)] at h
    exact h
  exact ⟨count _ (fun x hx => (hi x hx).1),fun one => count _ (fun x hx => (hi x hx).2 one)⟩

end CH
#print axioms CH.five_traffic

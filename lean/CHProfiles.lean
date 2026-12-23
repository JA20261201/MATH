import CHWeightedUpper

/-!
# Cut and degree bounds for a vertex outside two transitive interiors
-/

open Finset
open scoped Classical
noncomputable section
namespace CH.Remainder
variable {α : Type*} [DecidableEq α] {R : α → α → Prop}
    {X Y Z V : Finset α} {r s q : ℕ}

theorem cut_profile (o : Oriented R V) (f : Free R V) (xv : X ⊆ V)
    (tx : VT R X) (gx : Reg R X r) {y : α} (hy : y ∈ V) :
    let b := (out R X y).card
    let c := (out (flip R) X y).card
    b+c ≤ X.card ∧ (3*(b+c)+6*r+1 < 4*X.card ∨ 2*b+c ≤ X.card ∨ b+2*c ≤ X.card) := by
    have gap : Gap R (out R X y) (out (flip R) X y) := by
      constructor
      · refine disjoint_left.mpr fun u hu hu' => ?_
        obtain ⟨ux,yu⟩ := mem_filter.mp hu
        exact o y hy u (xv ux) yu (mem_filter.mp hu').2
      · intro u hu v hv uv
        obtain ⟨ux,yu⟩ := mem_filter.mp hu
        obtain ⟨vx,vy⟩ := mem_filter.mp hv
        exact f y hy u (xv ux) v (xv vx) yu uv vy
    dsimp only
    constructor
    · have := gap_card (show out R X y ⊆ X from filter_subset _ _)
        (show out (flip R) X y ⊆ X from filter_subset _ _) gap
      omega
    by_contra! bad
    exact (not_lt_of_ge bad.1) (cut_sharp (o.sub xv) (f.sub xv) tx gx
      (filter_subset _ _) (filter_subset _ _) gap bad.2.1 bad.2.2)

theorem pair_cap (xs : X ⊆ V) (ys : Y ⊆ V) (zs : Z ⊆ V)
    (o : Oriented R V) (f : Free R V) (d : ∀ v ∈ V, q ≤ (out R V v).card)
    (cov : X ∪ Y ∪ Z = V) (tz : Z.card = 3)
    (gy : Reg R Y s) {z : α} (hz : z ∈ Z)
    (hit : 0 < (out R Y z).card) : (out (flip R) X z).card + q ≤ X.card+s+2 := by
  obtain ⟨y,hy⟩ := card_pos.mp hit
  obtain ⟨hy,zy⟩ := mem_filter.mp hy
  have fewer : (out R Z y).card < Z.card := by
    apply card_lt_card
    refine (ssubset_iff_of_subset (filter_subset _ _)).mpr ⟨z,hz,fun e => ?_⟩
    exact o z (zs hz) y (ys hy) zy (mem_filter.mp e).2
  have avoid := avoid_arc xs rfl f (zs hz) (ys hy) zy
  have dy := d y (ys hy)
  have eq : out R V y = out R X y ∪ out R Y y ∪ out R Z y := by
    unfold out
    rw [← cov,filter_union,filter_union]
  rw [eq] at dy
  have := card_union_le (out R X y) (out R Y y)
  have := card_union_le (out R X y ∪ out R Y y) (out R Z y)
  have := (gy y hy).1
  omega


theorem quarter_profile (o : Oriented R V) (f : Free R V) (xv : X ⊆ V)
    (tx : VT R X) (gx : Reg R X r) {y : α} (hy : y ∈ V)
    (dense : 4*X.card ≤ 15*r ∨ X.card ≤ 1)
    (b : 0 < (out R X y).card) (c : 0 < (out (flip R) X y).card) :
    4*((out R X y).card+(out (flip R) X y).card) ≤ 3*X.card := by
  have := (cut_profile o f xv tx gx hy).1
  have ex := expands_quarter (o.sub xv) (f.sub xv) tx gx (by omega)
  have := incoming_expand xv o f ex hy b
  omega
end CH.Remainder

#print axioms CH.Remainder.cut_profile
#print axioms CH.Remainder.pair_cap
#print axioms CH.Remainder.quarter_profile

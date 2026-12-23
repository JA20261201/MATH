import CHParts

/-!
# Three parts with cyclically oriented cross edges

Each part has its own vertex-transitive induced graph. No regularity of the
edges between parts is required. A cross edge must point to the next part.
-/

open Finset
open scoped Classical
noncomputable section
namespace CH

variable {α : Type*} [DecidableEq α] {R : α → α → Prop} {X Y Z : Finset α}

/-- With no directed triangle within a part, every vertex must send more
than one third of the size of the complement to the next part. -/
private theorem outgoing_next (hx : X.Nonempty) (xy : Disjoint X Y)
    (yz : Disjoint Y Z) (zx : Disjoint Z X) (o : Oriented R (X ∪ Y ∪ Z))
    (f : Free R (X ∪ Y ∪ Z)) (d : MinThird R (X ∪ Y ∪ Z)) (tx : VT R X)
    (xz : ∀ x ∈ X, ∀ z ∈ Z, ¬ R x z) :
    ∀ x ∈ X, Y.card + Z.card < 3 * (out R Y x).card := by
  obtain ⟨r, g⟩ := tx.reg
  have s : X ⊆ X ∪ Y ∪ Z := subset_union_left.trans subset_union_left
  have h := vt_bound hx (o.sub s) (f.sub s) tx g
  have a : Disjoint (X ∪ Y) Z := disjoint_union_left.mpr ⟨zx.symm, yz⟩
  intro x hX
  have deg := d x (s hX)
  rw [card_union_of_disjoint a, card_union_of_disjoint xy] at deg
  have no : (out R Z x).card = 0 := card_filter_eq_zero_iff.mpr (xz x hX)
  have gr := (g x hX).1
  unfold out at deg no gr ⊢
  rw [filter_union, card_union_of_disjoint (disjoint_filter_filter a),
    filter_union, card_union_of_disjoint (disjoint_filter_filter xy)] at deg
  omega

/-- A counting contradiction for two consecutive forward steps followed by
a third, whenever the first part has at least as many points as the last. -/
private theorem count_cycle (hz : Z.Nonempty)
    (f : Free R (X ∪ Y ∪ Z))
    (a : ∀ x ∈ X, Y.card + Z.card < 3 * (out R Y x).card)
    (b : ∀ y ∈ Y, Z.card + X.card < 3 * (out R Z y).card)
    (c : ∀ z ∈ Z, X.card + Y.card < 3 * (out R X z).card)
    (le : Z.card ≤ X.card) : False := by
  have ub (x : α) (hX : x ∈ X) : 3 * (out (flip R) Z x).card ≤ Z.card := by
    have h := a x hX
    obtain ⟨y, hy⟩ := card_pos.mp (show 0 < (out R Y x).card by omega)
    obtain ⟨hY,hxy⟩ := mem_filter.mp hy
    have di : Disjoint (out R Z y) (out (flip R) Z x) := by
      refine disjoint_left.mpr (fun z hz₁ hz₂ => ?_)
      obtain ⟨hZ,hyz⟩ := mem_filter.mp hz₁
      exact f x (mem_union_left _ (mem_union_left _ hX))
        y (mem_union_left _ (mem_union_right _ hY)) z (mem_union_right _ hZ)
        hxy hyz (mem_filter.mp hz₂).2
    have u : (out R Z y ∪ out (flip R) Z x).card ≤ Z.card :=
      card_le_card (union_subset (filter_subset _ _) (filter_subset _ _))
    rw [card_union_of_disjoint di] at u
    have := b y hY
    omega
  have cross : (∑ z ∈ Z, (out R X z).card) = ∑ x ∈ X, (out (flip R) Z x).card :=
    double_count Z X R
  have lo : (∑ _ ∈ Z, X.card) < ∑ z ∈ Z, 3 * (out R X z).card :=
    sum_lt_sum_of_nonempty hz (fun z hZ => by have := c z hZ; omega)
  have hi : (∑ x ∈ X, 3 * (out (flip R) Z x).card) ≤ ∑ _ ∈ X, Z.card :=
    sum_le_sum ub
  have sm (U : Finset α) (g : α → ℕ) :
      (∑ x ∈ U, 3 * g x) = 3 * ∑ x ∈ U, g x := by
    exact sum_nsmul U 3 g
  rw [sm, cross] at lo
  rw [sm] at hi
  rw [sum_const_nat (fun _ _ => rfl), Nat.mul_comm] at lo
  rw [sum_const_nat (fun _ _ => rfl)] at hi
  exact (not_lt_of_ge hi) lo

/-- Three internally vertex-transitive parts with arbitrary cross edges in
the directions X → Y, Y → Z, Z → X satisfy the directed triangle conjecture. -/
theorem triangle_three_cycle (hx : X.Nonempty) (hy : Y.Nonempty) (hz : Z.Nonempty)
    (xy : Disjoint X Y) (yz : Disjoint Y Z) (zx : Disjoint Z X)
    (o : Oriented R (X ∪ Y ∪ Z)) (d : MinThird R (X ∪ Y ∪ Z))
    (tx : VT R X) (ty : VT R Y) (tz : VT R Z)
    (yx : ∀ y ∈ Y, ∀ x ∈ X, ¬ R y x)
    (zy : ∀ z ∈ Z, ∀ y ∈ Y, ¬ R z y)
    (xz : ∀ x ∈ X, ∀ z ∈ Z, ¬ R x z) : ¬ Free R (X ∪ Y ∪ Z) := by
  intro f
  have eq₁ : X ∪ Y ∪ Z = Y ∪ Z ∪ X := by rw [union_assoc, union_comm X]
  have eq₂ : X ∪ Y ∪ Z = Z ∪ X ∪ Y := by rw [union_comm (X ∪ Y), union_assoc]
  have f₁ : Free R (Y ∪ Z ∪ X) := eq₁ ▸ f
  have f₂ : Free R (Z ∪ X ∪ Y) := eq₂ ▸ f
  have a := outgoing_next hx xy yz zx o f d tx xz
  have b := outgoing_next hy yz zx xy (eq₁ ▸ o) f₁ (eq₁ ▸ d) ty yx
  have c := outgoing_next hz zx xy yz (eq₂ ▸ o) f₂ (eq₂ ▸ d) tz zy
  by_cases h₁ : Z.card ≤ X.card
  · exact count_cycle hz f a b c h₁
  by_cases h₂ : X.card ≤ Y.card
  · exact count_cycle hx f₁ b c a h₂
  exact count_cycle hy f₂ c a b (by omega)

#print axioms CH.triangle_three_cycle

end CH

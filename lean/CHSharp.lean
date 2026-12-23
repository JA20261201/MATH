import CHTriangles

/-!
# Exact degrees and equality in the degree-sequence test

For a cycle of three layers of size 3r+1, the full graph meets the one-third
threshold at every vertex. For every choice of distinguished layer, the
degree-sequence test is tight even though the graph contains directed triangles.
-/

open Finset
open scoped Classical
noncomputable section
namespace CH.Example

private theorem layer_card (r i : ℕ) : (block r i).card = 3 * r + 1 := by
  simp [block]

private theorem layers_disjoint (r : ℕ) {i j : ℕ} (h : i ≠ j) :
    Disjoint (block r i) (block r j) := by
  refine disjoint_left.mpr fun v hi hj => h ?_
  exact (mem_singleton.mp (mem_product.mp hi).2).symm.trans
    (mem_singleton.mp (mem_product.mp hj).2)

private theorem out_union_card {X Y : Finset (ℕ × ℕ)} (h : Disjoint X Y)
    (r : ℕ) (v : ℕ × ℕ) :
    (out (edge r) (X ∪ Y) v).card =
      (out (edge r) X v).card + (out (edge r) Y v).card := by
  unfold out
  rw [filter_union, card_union_of_disjoint (disjoint_filter_filter h)]

/-- The distinguished part has the regular degree used in the test. -/
theorem block_regular (r i : ℕ) : Reg (edge r) (block r i) r := by
  obtain ⟨a,ga⟩ := (block_vt r i).reg
  have hv : (0,i) ∈ block r i := by simp [block]
  have h := (ga _ hv).1
  rw [to_block r i i _ hv, ite_eq_right (by omega : i ≠ (i+1) % 3), Nat.add_zero] at h
  exact h.symm ▸ ga

private theorem layers_split (r : ℕ) :
    Disjoint (block r 0 ∪ block r 1) (block r 2) :=
  disjoint_union_left.mpr ⟨layers_disjoint r (by decide), layers_disjoint r (by decide)⟩

/-- The full order is divisible by three. -/
theorem order_three_layers (r : ℕ) : (whole r).card = 3 * (3 * r + 1) := by
  unfold whole
  rw [card_union_of_disjoint (layers_split r),
    card_union_of_disjoint (layers_disjoint r (by decide : 0 ≠ 1))]
  simp only [layer_card]
  omega

/-- Each vertex has r horizontal out-neighbors in each layer and one extra
out-neighbor in its successor layer. -/
theorem out_whole_eq (r : ℕ) (v : ℕ × ℕ) (hv : v ∈ whole r) :
    (out (edge r) (whole r) v).card = 3 * r + 1 := by
  have h : ∃ i, v ∈ block r i := by
    simp only [whole, mem_union] at hv
    rcases hv with (h | h) | h <;> exact ⟨_,h⟩
  obtain ⟨i,hi⟩ := h
  unfold whole
  rw [out_union_card (layers_split r),
    out_union_card (layers_disjoint r (by decide : 0 ≠ 1)),
    to_block r i 0 v hi, to_block r i 1 v hi, to_block r i 2 v hi]
  split_ifs <;> omega

theorem minThird_whole (r : ℕ) : MinThird (edge r) (whole r) := by
  intro v hv
  rw [order_three_layers, out_whole_eq r v hv]

/-- Restricting targets to any two distinct layers makes the original
threshold unattainable at every vertex when r is positive. -/
theorem pair_out_lt (r : ℕ) (hr : 1 ≤ r) (j k : ℕ) (h : j ≠ k)
    (v : ℕ × ℕ) (hv : v ∈ whole r) :
    (out (edge r) (block r j ∪ block r k) v).card < 3 * r + 1 := by
  obtain ⟨i,hi⟩ : ∃ i, v ∈ block r i := by
    simp only [whole, mem_union] at hv
    rcases hv with (h' | h') | h' <;> exact ⟨_,h'⟩
  rw [out_union_card (layers_disjoint r h), to_block r i j v hi, to_block r i k v hi]
  split_ifs <;> omega

/-- A pair also fails the one-third condition for its own order. -/
theorem pair_not_minThird (r j k : ℕ) (h : j ≠ k) :
    ¬ MinThird (edge r) (block r j ∪ block r k) := by
  have inside (i : ℕ) : (0,i) ∈ block r i := by simp [block]
  intro hm
  have d := layers_disjoint r h
  have a := hm (0,j) (mem_union_left _ (inside j))
  have b := hm (0,k) (mem_union_right _ (inside k))
  rw [card_union_of_disjoint d, layer_card, layer_card, out_union_card d,
    to_block r j j _ (inside j), to_block r j k _ (inside j)] at a
  rw [card_union_of_disjoint d, layer_card, layer_card, out_union_card d,
    to_block r k j _ (inside k), to_block r k k _ (inside k)] at b
  split_ifs at a b <;> omega

/-- With i → j → k → i, each vertex in j contributes r+1 to the limit,
and each vertex in k contributes r. -/
theorem incoming_by_layer (r i j k : ℕ) (hij : j = (i+1) % 3)
    (hjk : k = (j+1) % 3) (hki : i = (k+1) % 3) :
    let X := block r i
    let Y := block r j ∪ block r k
    let L := fun v => incomingLimit X.card r
      (threshold X.card Y.card - (out (edge r) Y v).card)
    (∀ v ∈ block r j, L v = r + 1) ∧ (∀ v ∈ block r k, L v = r) := by
  have different : j ≠ (k+1) % 3 := by
    rw [← hki]
    omega
  have h : j ≠ k := by omega
  have d := layers_disjoint r h
  dsimp only
  constructor
  · intro v hv
    rw [card_union_of_disjoint d, layer_card, layer_card, layer_card,
      out_union_card d, to_block r j j v hv, to_block r j k v hv,
      ite_eq_right (by omega : j ≠ (j+1) % 3), ite_eq_left hjk]
    unfold threshold incomingLimit
    omega
  · intro v hv
    rw [card_union_of_disjoint d, layer_card, layer_card, layer_card,
      out_union_card d, to_block r k j v hv, to_block r k k v hv,
      ite_eq_right different, ite_eq_right (by omega : k ≠ (k+1) % 3)]
    unfold threshold incomingLimit
    omega

/-- Equality between the two numerical sides of CH.degree_sequence_bound
for every cyclic choice of the distinguished layer. -/
theorem degree_sequence_eq (r i j k : ℕ) (hij : j = (i+1) % 3)
    (hjk : k = (j+1) % 3) (hki : i = (k+1) % 3) :
    let X := block r i
    let Y := block r j ∪ block r k
    X.card * (threshold X.card Y.card - r) =
      ∑ y ∈ Y, incomingLimit X.card r
        (threshold X.card Y.card - (out (edge r) Y y).card) := by
  have d := layers_disjoint r (by omega : j ≠ k)
  obtain ⟨left,right⟩ := incoming_by_layer r i j k hij hjk hki
  dsimp only
  rw [sum_union d, sum_const_nat left, sum_const_nat right,
    card_union_of_disjoint d, layer_card, layer_card, layer_card]
  rw [← Nat.left_distrib]
  congr 1
  unfold threshold
  omega

end CH.Example

#print axioms CH.Example.block_regular
#print axioms CH.Example.order_three_layers
#print axioms CH.Example.out_whole_eq
#print axioms CH.Example.minThird_whole
#print axioms CH.Example.pair_out_lt
#print axioms CH.Example.pair_not_minThird
#print axioms CH.Example.incoming_by_layer
#print axioms CH.Example.degree_sequence_eq

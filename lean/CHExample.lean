import CHParts
import Mathlib.Data.Finset.Prod
import Mathlib.Data.Finset.Range

/-!
# The three cyclic blocks

Each block is an interval of length 3r+1 with cyclic translation on the first
coordinate. The second coordinate is a block label. The degree proof counts
positive offsets 1 through r, together with offset zero for the next label.
-/

open Finset
open scoped Classical
noncomputable section
namespace CH.Example

def block (r i : ℕ) : Finset (ℕ × ℕ) := (range (3 * r + 1)) ×ˢ {i}

def edge (r : ℕ) (a b : ℕ × ℕ) : Prop :=
  (1 ≤ (b.1 + (3 * r + 1) - a.1) % (3 * r + 1) ∧
    (b.1 + (3 * r + 1) - a.1) % (3 * r + 1) ≤ r) ∨
  (a.1 = b.1 ∧ b.2 = (a.2 + 1) % 3)

/-- Directed offset on the cyclic interval of length m. -/
private def offset (m x y : ℕ) := (y + m - x) % m

private lemma add_offset {m x y : ℕ} (hx : x < m) (hy : y < m) :
    (x + offset m x y) % m = y := by
  unfold offset
  rw [Nat.add_mod_mod, show x + (y + m - x) = y + m by omega,
    Nat.add_mod_right, Nat.mod_eq_of_lt hy]

private lemma offset_add {m x k : ℕ} (hx : x < m) (hk : k < m) :
    offset m x ((x + k) % m) = k := by
  unfold offset
  by_cases h : x + k < m
  · rw [Nat.mod_eq_of_lt h, show x + k + m - x = k + m by omega,
      Nat.add_mod_right, Nat.mod_eq_of_lt hk]
  · rw [Nat.mod_eq_sub_mod (Nat.le_of_not_lt h), Nat.mod_eq_of_lt (show x + k - m < m by omega),
      show x + k - m + m - x = k by omega, Nat.mod_eq_of_lt hk]

private lemma offset_shift {m x y : ℕ} (hx : x < m) (hy : y < m) (k : ℕ) :
    offset m ((x + k) % m) ((y + k) % m) = offset m x y := by
  have hp : 0 < m := by omega
  have eq : ((x + k) % m + offset m x y) % m = (y + k) % m := by
    rw [Nat.mod_add_mod, Nat.add_right_comm x k, ← Nat.mod_add_mod, add_offset hx hy]
  rw [← eq]
  exact offset_add (Nat.mod_lt _ hp) (Nat.mod_lt _ hp)

/-- Extend the translation by the identity outside the finite interval. -/
private def shift (m k x : ℕ) := if x < m then (x + k) % m else x

private lemma shift_cancel {m k l : ℕ} (hk : k + l = m) (x : ℕ) :
    shift m l (shift m k x) = x := by
  by_cases h : x < m
  · have hi : (x + k) % m < m := Nat.mod_lt _ (by omega)
    simp only [shift, ite_eq_left h, ite_eq_left hi]
    rw [Nat.mod_add_mod, Nat.add_assoc, hk, Nat.add_mod_right, Nat.mod_eq_of_lt h]
  · simp [shift, h]

private def rotation (m k : ℕ) (hk : k < m) : Equiv.Perm ℕ where
  toFun := shift m k
  invFun := shift m (m-k)
  left_inv := shift_cancel (by omega)
  right_inv := shift_cancel (by omega)

private lemma rotate_lt {m k : ℕ} (hk : k < m) (x : ℕ) :
    rotation m k hk x < m ↔ x < m := by
  change shift m k x < m ↔ _
  by_cases h : x < m
  · rw [shift, ite_eq_left h]
    exact iff_of_true (Nat.mod_lt _ (by omega)) h
  · simp [shift, h]

private lemma rotate_eq {m k x : ℕ} (hk : k < m) (hx : x < m) :
    rotation m k hk x = (x + k) % m := by
  change shift m k x = _
  rw [shift, ite_eq_left hx]

theorem block_vt (r i : ℕ) : VT (edge r) (block r i) := by
  rintro ⟨x, a⟩ hx ⟨y, b⟩ hy
  simp only [block, mem_product, mem_range, mem_singleton] at hx hy
  let m := 3 * r + 1
  let k := offset m x y
  have hk : k < m := Nat.mod_lt _ (by unfold m; omega)
  let f := rotation m k hk
  refine ⟨f.prodCongr (Equiv.refl ℕ), ?_, ?_, ?_⟩
  · change (f x, a) = (y, b)
    exact Prod.ext ((rotate_eq hk hx.1).trans (add_offset hx.1 hy.1)) (hx.2.trans hy.2.symm)
  · rintro ⟨z, c⟩
    change (f z, c) ∈ block r i ↔ (z, c) ∈ block r i
    simp only [block, mem_product, mem_range, mem_singleton]
    exact and_congr (rotate_lt hk z) Iff.rfl
  · rintro ⟨u, a'⟩ hu ⟨v, b'⟩ hv
    simp only [block, mem_product, mem_range, mem_singleton] at hu hv
    have hd : offset m (f u) (f v) = offset m u v := by
      rw [show f u = _ from rotate_eq hk hu.1, show f v = _ from rotate_eq hk hv.1]
      exact offset_shift hu.1 hv.1 k
    change (1 ≤ offset m (f u) (f v) ∧ offset m (f u) (f v) ≤ r ∨
      f u = f v ∧ b' = (a' + 1) % 3) ↔
      (1 ≤ offset m u v ∧ offset m u v ≤ r ∨ u = v ∧ b' = (a' + 1) % 3)
    rw [hd, f.injective.eq_iff]

private def offsets (r i j : ℕ) : Finset ℕ :=
  if j = (i + 1) % 3 then range (r + 1) else (range (r + 1)).erase 0

private lemma mem_offsets (r i j k : ℕ) : k ∈ offsets r i j ↔
    (1 ≤ k ∧ k ≤ r) ∨ (k = 0 ∧ j = (i + 1) % 3) := by
  unfold offsets
  split <;> simp only [mem_range, mem_erase] <;> omega

private lemma edge_offsets {r i j x y : ℕ} (hx : x < 3 * r + 1) (hy : y < 3 * r + 1) :
    edge r (x, i) (y, j) ↔ offset (3 * r + 1) x y ∈ offsets r i j := by
  have zero : x = y ↔ offset (3 * r + 1) x y = 0 := by
    constructor
    · intro h
      subst y
      unfold offset
      rw [show x + (3 * r + 1) - x = 3 * r + 1 by omega, Nat.mod_self]
    · intro h
      have eq := add_offset hx hy
      rw [h, Nat.add_zero, Nat.mod_eq_of_lt hx] at eq
      exact eq
  rw [mem_offsets, ← zero]
  rfl

theorem to_block (r i j : ℕ) (v : ℕ × ℕ) (hv : v ∈ block r i) :
    (out (edge r) (block r j) v).card = r + if j = (i + 1) % 3 then 1 else 0 := by
  rcases v with ⟨x, a⟩
  simp only [block, mem_product, mem_range, mem_singleton] at hv
  obtain ⟨hx, rfl⟩ := hv
  have hc : (offsets r a j).card = r + if j = (a + 1) % 3 then 1 else 0 := by
    unfold offsets
    split
    · exact card_range _
    · rw [card_erase_of_mem (by simp), card_range]
      omega
  refine Eq.trans ?_ hc
  refine card_bij (fun p _ => offset (3 * r + 1) x p.1) ?_ ?_ ?_
  · rintro ⟨y, b⟩ hy
    simp only [out, block, mem_filter, mem_product, mem_range, mem_singleton] at hy
    obtain ⟨⟨h, rfl⟩, he⟩ := hy
    exact (edge_offsets hx h).mp he
  · rintro ⟨y, b⟩ hy ⟨z, c⟩ hz eq
    simp only [out, block, mem_filter, mem_product, mem_range, mem_singleton] at hy hz
    have h : offset (3 * r + 1) x y = offset (3 * r + 1) x z := eq
    have e := add_offset hx hy.1.1
    rw [h, add_offset hx hz.1.1] at e
    exact Prod.ext e.symm (hy.1.2.trans hz.1.2.symm)
  · intro k hk
    have hk' : k < 3 * r + 1 := by
      have := (mem_offsets r a j k).mp hk
      omega
    let y := (x + k) % (3 * r + 1)
    have hy : y < 3 * r + 1 := Nat.mod_lt _ (by omega)
    have e : offset (3 * r + 1) x y = k := offset_add hx hk'
    refine ⟨(y, j), ?_, e⟩
    exact mem_filter.mpr ⟨mem_product.mpr ⟨mem_range.mpr hy, mem_singleton_self j⟩,
      (edge_offsets hx hy).mpr (e.symm ▸ hk)⟩

end CH.Example

#print axioms CH.Example.block_vt
#print axioms CH.Example.to_block

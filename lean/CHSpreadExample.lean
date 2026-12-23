import CHExample

/-!
# Forward arcs between large subsets of consecutive parts

For a nonempty set of residues, adding one more consecutive offset strictly
increases its covered set until the entire cycle has been covered. This
argument works for every modulus, including composite ones.
-/

open Finset
open scoped Classical
noncomputable section
namespace CH.Example

/-- Residues reachable by advancing between zero and k positions. -/
private def forward (m : ℕ) (A : Finset ℕ) (k : ℕ) :=
  (range m).filter fun v => ∃ u ∈ A, ∃ d ≤ k, (u + d) % m = v

private theorem forward_grows {m : ℕ} {A : Finset ℕ} (sa : A ⊆ range m)
    (na : A.Nonempty) {v : ℕ} (hv : v < m) (k : ℕ) (miss : v ∉ forward m A k) :
    (forward m A k).card < (forward m A (k+1)).card := by
  have pos : 0 < m := by omega
  apply card_lt_card
  refine ⟨?_, ?_⟩
  · intro x hx
    obtain ⟨hxm, u, hu, d, hd, he⟩ := mem_filter.mp hx
    exact mem_filter.mpr ⟨hxm, u, hu, d, by omega, he⟩
  · intro back
    obtain ⟨a,ha⟩ := na
    have inside (n : ℕ) : (a+n) % m ∈ forward m A k := by
      induction n with
      | zero =>
        exact mem_filter.mpr ⟨mem_range.mpr (Nat.mod_lt _ pos), a, ha, 0, Nat.zero_le _, rfl⟩
      | succ n ih =>
        obtain ⟨_, u, hu, d, hd, he⟩ := mem_filter.mp ih
        apply back
        refine mem_filter.mpr ⟨mem_range.mpr (Nat.mod_lt _ pos), u, hu, d+1, by omega, ?_⟩
        rw [← Nat.add_assoc, ← Nat.mod_add_mod, he, Nat.mod_add_mod, Nat.add_assoc]
    have ha' := mem_range.mp (sa ha)
    have endpt := inside (v + m - a)
    rw [show a + (v + m - a) = v + m by omega, Nat.add_mod_right,
      Nat.mod_eq_of_lt hv] at endpt
    exact miss endpt

private theorem forward_card {m : ℕ} {A : Finset ℕ} (sa : A ⊆ range m)
    (na : A.Nonempty) {v : ℕ} (hv : v < m) (k : ℕ) (miss : v ∉ forward m A k) :
    A.card + k ≤ (forward m A k).card := by
  induction k with
  | zero =>
    rw [Nat.add_zero]
    refine card_le_card (fun x hx => ?_)
    exact mem_filter.mpr ⟨sa hx, x, hx, 0, le_rfl, Nat.mod_eq_of_lt (mem_range.mp (sa hx))⟩
  | succ k ih =>
    have prev : v ∉ forward m A k := by
      intro h
      obtain ⟨hm,u,hu,d,hd,he⟩ := mem_filter.mp h
      exact miss (mem_filter.mpr ⟨hm,u,hu,d,by omega,he⟩)
    have := forward_grows sa na hv k prev
    have := ih prev
    omega

private theorem coords {r i : ℕ} {A : Finset (ℕ × ℕ)} (sa : A ⊆ block r i) :
    A.image Prod.fst ⊆ range (3*r+1) ∧ (A.image Prod.fst).card = A.card := by
  have data (x : ℕ × ℕ) (hx : x ∈ A) : x.1 ∈ range (3*r+1) ∧ x.2 = i := by
    simpa only [block, mem_product, mem_singleton] using sa hx
  constructor
  · exact image_subset_iff.mpr (fun x hx => (data x hx).1)
  · apply card_image_of_injOn
    intro x hx y hy e
    exact Prod.ext e ((data x hx).2.trans (data y hy).2.symm)

private theorem next_edge {r i j d : ℕ} {x y : ℕ × ℕ}
    (hx : x ∈ block r i) (hy : y ∈ block r j) (h : j = (i+1)%3)
    (hd : d ≤ r) (he : (x.1 + d) % (3*r+1) = y.1) : edge r x y := by
  simp only [block, mem_product, mem_range, mem_singleton] at hx hy
  by_cases h0 : d = 0
  · rw [h0, Nat.add_zero, Nat.mod_eq_of_lt hx.1] at he
    exact .inr ⟨he, by rw [hy.2, hx.2, h]⟩
  have offset : (y.1 + (3*r+1) - x.1) % (3*r+1) = d := by
    rw [← he]
    by_cases lt : x.1 + d < 3*r+1
    · rw [Nat.mod_eq_of_lt lt, show x.1 + d + (3*r+1) - x.1 = d + (3*r+1) by omega,
        Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
    · rw [Nat.mod_eq_sub_mod (Nat.le_of_not_lt lt),
        Nat.mod_eq_of_lt (show x.1 + d - (3*r+1) < 3*r+1 by omega),
        show x.1 + d - (3*r+1) + (3*r+1) - x.1 = d by omega,
        Nat.mod_eq_of_lt (by omega)]
  exact .inl ⟨by omega, by omega⟩

/-- Two subsets of size at least r+1 in consecutive parts cannot avoid
all forward arcs, even though individual pairs of parts are triangle-free. -/
theorem spread_next (r i j : ℕ) (hr : 1 ≤ r) (h : j = (i+1)%3)
    {A B : Finset (ℕ × ℕ)} (sa : A ⊆ block r i) (sb : B ⊆ block r j)
    (ca : r < A.card) (cb : r < B.card) : ∃ x ∈ A, ∃ y ∈ B, edge r x y := by
  obtain ⟨a,ac⟩ := coords sa
  obtain ⟨b,bc⟩ := coords sb
  have na : (A.image Prod.fst).Nonempty := card_pos.mp (by omega)
  have nb : (B.image Prod.fst).Nonempty := card_pos.mp (by omega)
  by_contra bad
  let D := forward (3*r+1) (A.image Prod.fst) r
  have disj : Disjoint D (B.image Prod.fst) := by
    apply disjoint_left.mpr
    intro v hd hv
    obtain ⟨_,u,hu,d,hdr,he⟩ := mem_filter.mp hd
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hu
    obtain ⟨y,hy,rfl⟩ := mem_image.mp hv
    exact bad ⟨x,hx,y,hy,next_edge (sa hx) (sb hy) h hdr he⟩
  obtain ⟨v,hv⟩ := nb
  have lower : (A.image Prod.fst).card + r ≤ D.card :=
    forward_card a na (mem_range.mp (b hv)) r (disjoint_left.mp disj.symm hv)
  have upper : (D ∪ B.image Prod.fst).card ≤ (range (3*r+1)).card :=
    card_le_card (union_subset (filter_subset _ _) b)
  rw [card_union_of_disjoint disj, card_range] at upper
  omega

end CH.Example

#print axioms CH.Example.spread_next

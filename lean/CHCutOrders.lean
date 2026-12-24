import CHBothQuotients

/-!
# Arithmetic reduction for orders 75 through 98

The first fiber has order four. The two internal degrees and the
degree of a fiber in the second part leave seven triples to examine.
-/

namespace CH.Remainder

private theorem left_case {s c j : ℕ} (lo : 72 ≤ 28+(3*s+2))
    (ratio : 3*s+2 ≤ 2*28+3) (five : 7*28 < 5*(3*s+2) → 5 ∣ 3*s+2)
    (sy : s=j*(3*c+2)+c) (outer : j = 1 ∨ j = 2 ∨ j = 3) :
    s=16 ∧ c=1 := by
  have := five (by omega)
  rcases outer with ej|ej|ej <;> subst j <;> omega

private theorem middle_case {s c j : ℕ} (lo : 72 ≤ 40+(3*s+2))
    (hi : 40+(3*s+2) ≤ 95) (sy : s=j*(3*c+2)+c) (outer : j = 1 ∨ j = 2 ∨ j = 3) :
    (s=11 ∧ c=1) ∨ (s=14 ∧ c=3) ∨ (s=16 ∧ c=1) ∨ (s=10 ∧ c=2) := by
  rcases outer with ej|ej|ej <;> subst j
  · right
    have : c = 2 ∨ c = 3 := by omega
    rcases this with e|e
    · right; right; omega
    left; omega
  · left; omega
  right; right; left; omega

private theorem right_case {s c j : ℕ} (lo : 32 ≤ 3*s+2)
    (hi : 52+(3*s+2) ≤ 95) (sy : s=j*(3*c+2)+c) (outer : j = 1 ∨ j = 2 ∨ j = 3) :
    (s=10 ∧ c=2) ∨ (s=11 ∧ c=1) := by
  rcases outer with ej|ej|ej <;> subst j <;> omega

theorem cut_orders {r s a c k j : ℕ} (h : Possible (3*r+1) (3*s+2))
    (lo : 72 ≤ (3*r+1)+(3*s+2)) (hi : (3*r+1)+(3*s+2) ≤ 95)
    (pa : 0 < a) (pc : 0 < c) (pk : 0 < k) (pj : 0 < j)
    (div : 4 ∣ 3*a+1) (rx : r=k*(3*a+1)+a) (sy : s=j*(3*c+2)+c) :
    a=1 ∧ ((r=13 ∧ s=11 ∧ c=1) ∨ (r=9 ∧ s=16 ∧ c=1) ∨
      (r=13 ∧ s=14 ∧ c=3) ∨ (r=17 ∧ s=10 ∧ c=2) ∨ (r=17 ∧ s=11 ∧ c=1) ∨
      (r=13 ∧ s=16 ∧ c=1) ∨ (r=13 ∧ s=10 ∧ c=2)) := by
  obtain ⟨mx,ny⟩ := h.lower (by omega)
  obtain ⟨_,_,_,ratio,five,_⟩ := h.1
  have bound := Nat.mul_le_mul_left j (show 5 ≤ 3*c+2 by omega)
  have low : 32 ≤ 3*s+2 := by
    by_cases small : j = 1
    · subst j
      omega
    omega
  have width := Nat.mul_le_mul_right (3*a+1) (show 1 ≤ k by omega)
  have one : a = 1 := by omega
  refine ⟨one,?_⟩
  subst a
  have outer : j = 1 ∨ j = 2 ∨ j = 3 := by omega
  have first : r = 9 ∨ r = 13 ∨ r = 17 := by omega
  rcases first with er|er|er <;> subst er
  · exact .inr (.inl ⟨rfl,left_case lo ratio five sy outer⟩)
  · rcases middle_case lo hi sy outer with h|h|h|h
    · exact .inl ⟨rfl,h⟩
    · exact .inr (.inr (.inl ⟨rfl,h⟩))
    · exact .inr (.inr (.inr (.inr (.inr (.inl ⟨rfl,h⟩)))))
    exact .inr (.inr (.inr (.inr (.inr (.inr ⟨rfl,h⟩)))))
  rcases right_case low hi sy outer with h|h
  · exact .inr (.inr (.inr (.inl ⟨rfl,h⟩)))
  exact .inr (.inr (.inr (.inr (.inl ⟨rfl,h⟩))))

end CH.Remainder

#print axioms CH.Remainder.cut_orders

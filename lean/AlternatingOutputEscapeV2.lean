/- Algebraic endpoint only. Not an end-to-end proof of output escape. -/
namespace AlternatingOutputEscapeV2

theorem equalSliceFromTwoLifts {V W : Type} [Neg V] [Neg W]
    (D : V → V → W) (F : V → W) (a b : V)
    (left : ∀ x, D a x = F x)
    (right : ∀ x, D x b = -(F x))
    (Fneg : ∀ x, F (-x) = -(F x))
    (Dneg : ∀ x y, D x (-y) = -(D x y))
    (cancelNeg : ∀ w : W, -(-w) = w)
    (sameFiber : ∀ x y, F x = F y → ∀ z, D z x = D z y) :
    ∀ x, D x a = D a x := by
  have h : F b = F (-a) :=
    (left b).symm.trans ((right a).trans (Fneg a).symm)
  intro x
  have hx : D x b = D x (-a) := sameFiber b (-a) h x
  have hy : -(F x) = -(D x a) :=
    (right x).symm.trans (hx.trans (Dneg x a))
  have hz := congrArg Neg.neg hy
  rw [cancelNeg, cancelNeg] at hz
  exact hz.symm.trans (left x).symm

theorem oneSliceOutputObstruction {V W H : Type} [Zero H] [Neg H]
    (D : V → V → W) (S : V → V → H) (a : V) (L : W → H)
    (same : ∀ x, D x a = D a x)
    (covers : ∀ w, ∃ x, D a x = w)
    (factor : ∀ x y, S x y = L (D x y))
    (alt : ∀ x y, S y x = -(S x y))
    (noTwoTorsion : ∀ h : H, h = -h → h = 0) :
    ∀ x y, S x y = 0 := by
  have vanish : ∀ x, L (D a x) = 0 := by
    intro x
    have eq : S a x = S x a := by
      rw [factor, factor, same]
    exact (factor a x).symm.trans
      (noTwoTorsion (S a x) (eq.trans (alt a x)))
  intro x y
  obtain ⟨z, hz⟩ := covers (D x y)
  rw [factor x y, ← hz]
  exact vanish z

#print axioms equalSliceFromTwoLifts
#print axioms oneSliceOutputObstruction
end AlternatingOutputEscapeV2

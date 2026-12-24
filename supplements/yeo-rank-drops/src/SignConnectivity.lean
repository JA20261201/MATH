import ATG.Smith
import ATG.Support.Basic
import Mathlib.Tactic

namespace RezeYeo
open ATG Matrix
open scoped BigOperators

variable {ι : Type*} [Fintype ι]

def signConj (s : ι → ℤ) (C : Matrix ι ι ℤ) : Matrix ι ι ℤ :=
  Matrix.of fun i j => s i * C i j * s j

omit [Fintype ι] in
theorem signConj_invol (s : ι → ℤ) (C : Matrix ι ι ℤ)
    (hs : ∀ i, s i = 1 ∨ s i = -1) :
    signConj s (signConj s C) = C := by
  ext i j
  change s i * (s i * C i j * s j) * s j = C i j
  rcases hs i with hi|hi <;> rcases hs j with hj|hj <;> rw [hi,hj] <;> ring

theorem signConj_mulVec (s : ι → ℤ) (C : Matrix ι ι ℤ) (x : ι → ℤ)
    (hs : ∀ i, s i = 1 ∨ s i = -1) (i : ι) :
    ((signConj s C) *ᵥ (fun j => s j*x j)) i = s i*(C *ᵥ x) i := by
  simp only [Matrix.mulVec, dotProduct, Finset.mul_sum, signConj, Matrix.of_apply]
  apply Finset.sum_congr rfl
  intro j _
  rcases hs j with hj|hj <;> rw [hj] <;> ring

theorem mem_smith_signConj (p : ℕ) (s : ι → ℤ) (C : Matrix ι ι ℤ)
    (hs : ∀ i, s i = 1 ∨ s i = -1) (v : ι → ZMod 2)
    (hv : v ∈ smithSpace p C) : v ∈ smithSpace p (signConj s C) := by
  obtain ⟨x,hx,hv⟩ := (mem_smithSpace p C v).mp hv
  apply (mem_smithSpace p (signConj s C) v).mpr
  refine ⟨fun j => s j*x j, ?_, ?_⟩
  · intro i
    rw [signConj_mulVec s C x hs i]
    exact dvd_mul_of_dvd_right (hx i) _
  · funext i
    have hh := congrFun hv i
    rw [← hh, Int.cast_mul]
    rcases hs i with hi|hi
    · simp [hi]
    · rw [hi, Int.cast_neg, Int.cast_one]
      have hz : (-1:ZMod 2) = 1 := by decide
      rw [hz,one_mul]

theorem smithCount_signConj (p : ℕ) (s : ι → ℤ) (C : Matrix ι ι ℤ)
    (hs : ∀ i, s i = 1 ∨ s i = -1) :
    smithCount p (signConj s C) = smithCount p C := by
  have heq : smithSpace p (signConj s C) = smithSpace p C := by
    ext v
    constructor
    · intro hv
      have h := mem_smith_signConj p s (signConj s C) hs v hv
      rw [signConj_invol s C hs] at h
      exact h
    · intro hv
      exact mem_smith_signConj p s C hs v hv
  exact congrArg (fun S : Submodule (ZMod 2) (ι → ZMod 2) => Module.finrank (ZMod 2) S) heq

variable [DecidableEq ι]

omit [Fintype ι] [DecidableEq ι] in
/-- Translate Yeo's two-colouring definition into the weak reachability
statement used by the concrete regular graph lemmas. -/
theorem connected_reachable (A : Matrix ι ι ℤ) (hc : ATG.Support.Connected A) (i j : ι) :
    Relation.ReflTransGen (fun a b => A a b ≠ 0 ∨ A b a ≠ 0) i j := by
  classical
  by_contra h
  let R := fun a b => A a b ≠ 0 ∨ A b a ≠ 0
  let f : ι → ZMod 2 := fun v => if Relation.ReflTransGen R i v then 1 else 0
  have hf (a b : ι) (hab : A a b ≠ 0) : f a = f b := by
    have hiff : Relation.ReflTransGen R i a ↔ Relation.ReflTransGen R i b := by
      constructor
      · intro ha
        exact ha.tail (Or.inl hab)
      · intro hb
        exact hb.tail (Or.inr hab)
    simp [f,hiff]
  have hcol := hc f hf i j
  have hself : Relation.ReflTransGen R i i := .refl
  change ¬ Relation.ReflTransGen R i j at h
  simp [f,hself,h] at hcol

#print axioms smithCount_signConj
#print axioms connected_reachable
end RezeYeo

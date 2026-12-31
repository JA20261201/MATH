import CleanRowGraph
import SignedCover
noncomputable section
open OAGeneralCuts OAGeneralRigidity Matrix Module Submodule
open scoped Matrix
namespace OA9Third.TensorCleanGraph
variable {k : ℕ} {α : Type*} [Fintype α] {T : Word k α → Prop}
  [Fintype (Code T)] [DecidableEq (Code T)]

/-- Compute the actual clean rows from the shared tensor's residual. -/
def good (c : Cut k) (R : Word k α → ℤ) : Finset (Code T) :=
  Finset.univ \ (ModErrors.support (intFlat c T R)).image Prod.fst

/-- Every vector in the actual complex row space of a code-indexed cut
satisfies the indicated graph. Coordinates are chosen from the residual,
not supplied as a premise. -/
theorem actual_graph (D : ProjectionInjective T) (c : Cut k) (n : Fintype.card (Code T) = 9)
    {d Q : ℤ} (hd : d ≠ 0) (p : ℕ) [Fact p.Prime] (hQ : (p:ℤ) ∣ Q)
    (B R : Word k α → ℤ) (V : Tensor k α)
    (model : ∀ w, (d:ℂ)*V w = (d:ℂ)*indicator T w +
      (R w:ℂ) + ((d*Q:ℤ):ℂ)*(B w:ℂ))
    (cp : CPAtMost V 6) (low : OAEnergy.energy R ≤ 3)
    (h : Code T → ℂ) (hh : h ∈ span ℂ (Set.range (flat c T V).row)) :
    let G := good (T:=T) c R
    let r : G → Code T := Subtype.val
    let b : {t // t ∉ G} → Code T := Subtype.val
    let C := (intFlat c T B).map (Int.castRingHom ℂ)
    h ∘ b = ((h ∘ r) ᵥ* (1 + (Q:ℂ) • C.submatrix r r)⁻¹) ᵥ* ((Q:ℂ) • C.submatrix r b) := by
  classical
  let G := good (T:=T) c R
  let r : G → Code T := Subtype.val
  let b : {t // t ∉ G} → Code T := Subtype.val
  let C := (intFlat c T B).map (Int.castRingHom ℂ)
  let S := ModErrors.support (intFlat c T R)
  have card : S.card ≤ 3 := (local_card_le_global D R c).trans
    (OAEnergyThree.small_support R (by omega))
  have count : 6 ≤ Fintype.card G := by
    have hi := Finset.card_image_le (s := S) (f := Prod.fst)
    have hg : G.card = Fintype.card (Code T) - (S.image Prod.fst).card := by
      simp [G,good,S,Finset.card_sdiff_of_subset]
    rw [Fintype.card_coe,hg,n]
    omega
  have clean (x : G) (t : Code T) : intFlat c T R x.val t = 0 := by
    by_contra hn
    have e : (x.val,t) ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _,hn⟩
    exact (Finset.mem_sdiff.mp x.property).2 (Finset.mem_image.mpr ⟨_,e,rfl⟩)
  have row (x : G) (t : Code T) : flat c T V (r x) t =
      (if r x = t then 1 else 0) + (Q:ℂ)*C (r x) t := by
    have z := clean x t
    change R (mix c.val true x.val.val t.val) = 0 at z
    have hi := congrFun (congrFun (flat_indicator D c) x.val) t
    change indicator T _ = (1 : Matrix (Code T) (Code T) ℂ) x.val t at hi
    apply mul_left_cancel₀ (Int.cast_ne_zero.mpr hd : (d:ℂ) ≠ 0)
    change (d:ℂ)*V _ = _
    rw [model,hi,z]
    simp [C,r,intFlat,Matrix.one_apply,mul_add,mul_assoc]
  let N : Matrix G G ℤ := 1 + Q • (intFlat c T B).submatrix r r
  have hz : (Int.castRingHom (ZMod p)) Q = 0 := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr hQ
  have he := (CleanRowGraph.clean_minor_residues (Int.castRingHom (ZMod p)) Q hz
    ((intFlat c T B).submatrix r r)).1
  have hn : N.det ≠ 0 := by
    intro e
    change (Int.castRingHom (ZMod p)) N.det = 1 at he
    rw [e,map_zero] at he
    exact zero_ne_one he
  have cast : (Int.castRingHom ℂ).mapMatrix N = 1 + (Q:ℂ) • C.submatrix r r := by
    ext x t
    change (((1 : Matrix G G ℤ) x t + Q*intFlat c T B (r x) (r t):ℤ):ℂ) =
      (1 : Matrix G G ℂ) x t + (Q:ℂ)*(intFlat c T B (r x) (r t):ℂ)
    by_cases e : x = t <;> simp [Matrix.one_apply,e]
  have hu : IsUnit ((Int.castRingHom ℂ).mapMatrix N).det := by
    rw [← RingHom.map_det,isUnit_iff_ne_zero]
    exact Int.cast_ne_zero.mpr hn
  rw [cast] at hu
  apply CleanRowGraph.normalized_graph (flat c T V) r r b (Q:ℂ) _ _
    ?_ ?_ ((flat_rank_le cp T c).trans count) hu h hh
  · ext x t
    simpa [r,Matrix.one_apply,Matrix.smul_apply,smul_eq_mul] using row x (r t)
  · ext x t
    have ne : r x ≠ b t := by
      intro e
      change x.val = t.val at e
      exact t.property (e ▸ x.property)
    simpa [ne,C,Matrix.smul_apply,smul_eq_mul] using row x (b t)
#print axioms actual_graph
end OA9Third.TensorCleanGraph

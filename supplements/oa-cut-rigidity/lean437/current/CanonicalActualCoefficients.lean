import CanonicalPairGraphIndex
import OA9PairGraphStack
import OA9ThirdLossCertificateGraph
import CanonicalReverseNorm

noncomputable section
open OAGeneralCuts OAGeneralRigidity OACanonicalCover OA9Third
open OACanonicalPairGraphIndex OA9PairGraphStack OA9PaddedDimension
open OA9Third.TensorCleanGraph
namespace OACanonicalActualCoefficients
set_option maxRecDepth 32000
set_option maxHeartbeats 1500000

def toPair (P : Nat) (h : P ∈ pairs) : PairMask :=
  ⟨⟨P, by simp [pairs] at h; omega⟩,h⟩

def pairCoeff (m : Fin 16) (Q : ℤ) (B R : W → ℤ) (P : PairMask) (w z : Fin 81) : ℚ :=
  let c := physicalCut P
  let G := good (T:=TC) (OA9PairGraphStack.opposite c) R
  if hw : pairCode P w ∉ G then
    ∑ x : G, if coordinate m c (decode w) x.val = z
            then graphCoeff Q B R c x ⟨pairCode P w,hw⟩ else 0
  else 0

def coeff (m : Fin 16) (Q : ℤ) (B R : W → ℤ) (P : Nat) (w z : Fin 81) : ℚ :=
  if hp : P ∈ pairs ∧ subset P m.val = true then pairCoeff m Q B R (toPair P hp.1) w z else 0

theorem norm_pairCoeff (p : ℕ) [Fact p.Prime] (m : Fin 16) (Q : ℤ)
    (hQ : (p:ℤ) ∣ Q) (B R : W → ℤ) (P : PairMask) (w z : Fin 81) :
    padicNorm p (pairCoeff m Q B R P w z) ≤ 1 := by
  classical
  unfold pairCoeff
  dsimp only
  split
  · apply padicNorm.sum_le' _ (by norm_num)
    intro x _
    split
    · exact (OA9Third.GraphCoefficient.norm_bounds p Q hQ _ _ _ _).1
    · simp
  · simp

theorem norm_coeff (p : ℕ) [Fact p.Prime] (m : Fin 16) (Q : ℤ)
    (hQ : (p:ℤ) ∣ Q) (B R : W → ℤ) (P : Nat) (w z : Fin 81) :
    padicNorm p (coeff m Q B R P w z) ≤ 1 := by
  unfold coeff
  split
  · exact norm_pairCoeff p m Q hQ B R _ _ _
  · simp

theorem fibre_pairCoeff (m : Fin 16) (Q : ℤ) (B R : W → ℤ) (P : PairMask) (w z : Fin 81)
    (h : ∀ x : Code TC, coordinate m (physicalCut P) (decode w) x ≠ z) :
    pairCoeff m Q B R P w z = 0 := by
  classical
  unfold pairCoeff
  dsimp only
  split
  · simp [h]
  · rfl

/-- Directly translate each actual stacked equation into the finite
certificate's difference equations, using the single padded coordinate map. -/
theorem graph_pairCoeff (m : Fin 16) (Q : ℤ) (B R : W → ℤ) (P : PairMask) (w : Fin 81)
    (sub : (physicalCut P).val ⊆ domain m)
    (hw : pairCode P w ∉ good (T:=TC) (OA9PairGraphStack.opposite (physicalCut P)) R)
    (he : coordinate m (physicalCut P) (decode w) (pairCode P w) = w)
    (h : graphSpace m Q B R) :
    h.val w = (Q:ℚ) * ∑ z, pairCoeff m Q B R P w z * h.val z := by
  classical
  let c := physicalCut P
  let G := good (T:=TC) (OA9PairGraphStack.opposite c) R
  let t : {a : Code TC // a ∉ G} := ⟨pairCode P w,hw⟩
  have eq := graph_equation m Q B R h c sub (decode w) t
  change h.val (coordinate m c (decode w) (pairCode P w)) = _ at eq
  rw [he] at eq
  rw [eq]
  congr 1
  unfold pairCoeff
  simp only [dite_eq_left hw, Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro x _
  simp [t,c]

/-- On a genuine safe coordinate in the same fibre, the padded coefficient
is exactly the single matrix graph coefficient. -/
theorem pairCoeff_at (m : Fin 16) (Q : ℤ) (B R : W → ℤ) (P : PairMask) (w z : Fin 81)
    (hw : pairCode P w ∉ good (T:=TC) (OA9PairGraphStack.opposite (physicalCut P)) R)
    (hz : pairCode P z ∈ good (T:=TC) (OA9PairGraphStack.opposite (physicalCut P)) R)
    (he : coordinate m (physicalCut P) (decode w) (pairCode P z) = z)
    (hinj : Function.Injective (coordinate m (physicalCut P) (decode w))) :
    pairCoeff m Q B R P w z =
      graphCoeff Q B R (physicalCut P) ⟨pairCode P z,hz⟩ ⟨pairCode P w,hw⟩ := by
  classical
  unfold pairCoeff
  rw [dite_eq_left hw]
  let G := good (T:=TC) (OA9PairGraphStack.opposite (physicalCut P)) R
  let x₀ : G := ⟨pairCode P z,hz⟩
  rw [Finset.sum_eq_single x₀]
  · simp [x₀,he]
  · intro x _ hneq
    have ne : coordinate m (physicalCut P) (decode w) x.val ≠ z := by
      intro e
      apply hneq
      apply Subtype.ext
      exact hinj (e.trans he.symm)
    simp [ne]
  · simp

#print axioms norm_coeff
#print axioms graph_pairCoeff
#print axioms pairCoeff_at
end OACanonicalActualCoefficients

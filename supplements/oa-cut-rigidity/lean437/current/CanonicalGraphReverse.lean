import CanonicalBlend
import CanonicalReverseNorm
import CanonicalPairGraphIndex
import GraphCoefficient

noncomputable section
open OA9Third OA9Third.TensorCleanGraph OAGeneralCuts OAGeneralRigidity OACanonicalCover
open OACanonicalPairGraphIndex OACanonicalBlend OAActualReverse
namespace OACanonicalGraphReverse

/-- The finite witness's blend addresses precisely the original shared
integer at the (clean, forbidden) matrix entry, not its transpose. -/
theorem graph_blend (P : PairMask) (w z : Fin 81) :
    decode (blend w.val (boundedSpec P.val.val z.val) P.val.val) =
    mix (physicalCut (opposite P)).val true (pairCode P z).val (pairCode P w).val := by
  have hx : boundedSpec P.val.val z.val < 81 := by
    rw [← lookupFunctions]
    simpa only [boundedFast, ite_eq_left (And.intro P.property z.isLt)] using pairCode_word_bounded P z
  let v : Fin 81 := ⟨boundedSpec P.val.val z.val,hx⟩
  have he := decode_blend P.val w v
  change decode (blend w.val (boundedSpec P.val.val z.val) P.val.val) = _ at he
  rw [he]
  funext i
  rw [pairCode_complement]
  by_cases hi : i ∈ (physicalCut P).val
  · have hs : sel P.val.val i.val = true := (Finset.mem_filter.mp hi).2
    simp [joinWord, mix, hi, hs, pairCode_coordinates P w i hi]
  · have hs : sel P.val.val i.val ≠ true := fun e => hi (Finset.mem_filter.mpr ⟨Finset.mem_univ _,e⟩)
    simp [joinWord, mix, hi, hs, v, pairCode_spec]

/-- For the actual six-dimensional graph matrix the certificate's selected
coefficient has norm strictly above Q. The two membership hypotheses are the
orientation-matched clean/forbidden row placements. -/
theorem actual_graph_reverse
    {d m : ℤ} (q : ℕ) (hq : 2 ≤ q) (hm : 2 ≤ m) (hd : d ≠ 0)
    (hmd : m ∣ d) (hmq : m ∣ (q:ℤ)) (B R : W → ℤ) (V : Tensor 2 (Fin 3))
    (model : ∀ w, (d:ℂ)*V w = (d:ℂ)*indicator TC w +
        (R w:ℂ) + ((d*(q:ℤ):ℤ):ℂ)*(B w:ℂ))
    (cp : CPAtMost V 6) (low : OAEnergy.energy R ≤ 3)
    (S : List (Fin 81)) (hS : ∀ r ∈ S, R (decode r) ≠ 0)
    (P : PairMask) (w z : Fin 81)
    (rev : isReverseWith boundedSpec (S.map Fin.val)
        (blend w.val (boundedSpec P.val.val z.val) P.val.val) = true)
    (p : ℕ) [Fact p.Prime] (hpq : (p:ℤ) ∣ (q:ℤ))
    (gap : (padicNorm p (q:ℚ))^2 < padicNorm p (d:ℚ))
    (hz : pairCode P z ∈ good (T:=TC) (physicalCut (opposite P)) R)
    (hw : pairCode P w ∉ good (T:=TC) (physicalCut (opposite P)) R) :
    let G := good (T:=TC) (physicalCut (opposite P)) R
    let incl : G → Code TC := Subtype.val
    let excl : {t // t ∉ G} → Code TC := Subtype.val
    let B₀ := intFlat (physicalCut (opposite P)) TC B
    padicNorm p (q:ℚ) < padicNorm p
      (GraphCoefficient.coef (q:ℤ) (B₀.submatrix incl incl) (B₀.submatrix incl excl)
        ⟨pairCode P z,hz⟩ ⟨pairCode P w,hw⟩) := by
  classical
  dsimp only
  let G := good (T:=TC) (physicalCut (opposite P)) R
  let incl : G → Code TC := Subtype.val
  let excl : {t // t ∉ G} → Code TC := Subtype.val
  let B₀ := intFlat (physicalCut (opposite P)) TC B
  let X := B₀.submatrix incl incl
  let Y := B₀.submatrix incl excl
  let l : G := ⟨pairCode P z,hz⟩
  let j : {t // t ∉ G} := ⟨pairCode P w,hw⟩
  let u := blend w.val (boundedSpec P.val.val z.val) P.val.val
  have hu : B (decode u) = Y l j := congrArg B (graph_blend P w z)
  apply certificate_reverse_norm_gap q hq hm hd hmd hmq B R V model cp low S hS u rev p gap
  rw [hu]
  simpa using (GraphCoefficient.norm_bounds p (q:ℤ) hpq X Y l j).2

#print axioms graph_blend
#print axioms actual_graph_reverse
end OACanonicalGraphReverse

import CanonicalPairGraphIndex

noncomputable section
open OA9Third OAGeneralCuts OAGeneralRigidity OACanonicalCover
namespace OACanonicalPairGraphIndex
set_option maxHeartbeats 3000000
set_option maxRecDepth 100000

theorem sub_axes : ∀ (D : Fin 16) (P : PairMask), subset P.val.val D.val = true →
    (physicalCut P).val ⊆ axisSet D.val := by decide

theorem axis_diff : ∀ (D : Fin 16) (P : PairMask), subset P.val.val D.val = true →
    axisSet (D.val - P.val.val) = axisSet D.val \ (physicalCut P).val := by decide

def placeIn (D : Fin 16) (P : PairMask) (w : Fin 81) (x : Code TC) : Fin 81 :=
  ⟨encode (fun i => if i ∈ axisSet D.val then mix (physicalCut P).val true x.val (decode w) i else 0),
    encode_bound (fun i => if i ∈ axisSet D.val then mix (physicalCut P).val true x.val (decode w) i else 0)⟩
theorem placeIn_decode (D : Fin 16) (P : PairMask) (w : Fin 81) (x : Code TC) (i : Fin 4) :
    decode (placeIn D P w x).val i =
      if i ∈ axisSet D.val then mix (physicalCut P).val true x.val (decode w) i else 0 :=
  congrFun (decode_encode (fun j => if j ∈ axisSet D.val then mix (physicalCut P).val true x.val (decode w) j else 0)) i

theorem placeIn_inj (D : Fin 16) (P : PairMask) (sub : subset P.val.val D.val = true)
    (w : Fin 81) : Function.Injective (placeIn D P w) := by
  intro x y e
  apply Subtype.ext
  apply determines code_full x.property y.property (physicalCut P).val (physicalCut P).property
  intro i hi
  have h := congrArg (fun u : Fin 81 => decode u.val i) e
  change decode (placeIn D P w x).val i = decode (placeIn D P w y).val i at h
  simpa [placeIn_decode, mix, hi, sub_axes D P sub hi] using h

theorem placeIn_suffix (D : Fin 16) (P : PairMask) (sub : subset P.val.val D.val = true)
    (w : Fin 81) (x : Code TC) :
    project (placeIn D P w x).val (D.val-P.val.val) = project w.val (D.val-P.val.val) := by
  let d : Fin 16 := ⟨D.val-P.val.val, by omega⟩
  apply (project_iff_axes d (placeIn D P w x) w).mpr
  intro i hi
  change i ∈ axisSet (D.val-P.val.val) at hi
  rw [axis_diff D P sub] at hi
  obtain ⟨hd,hp⟩ := Finset.mem_sdiff.mp hi
  simp [placeIn_decode,mix,hd,hp]

theorem placeIn_eq (D : Fin 16) (P : PairMask) (sub : subset P.val.val D.val = true)
    (w z : Fin 81) (hz : project z.val D.val = z.val)
    (hs : project z.val (D.val-P.val.val) = project w.val (D.val-P.val.val)) :
    placeIn D P w (pairCode P z) = z := by
  let d : Fin 16 := ⟨D.val-P.val.val, by omega⟩
  have suf := (project_iff_axes d z w).mp hs
  have den : decode (placeIn D P w (pairCode P z)).val = decode z.val := by
    funext i
    by_cases hd : i ∈ axisSet D.val
    · by_cases hp : i ∈ (physicalCut P).val
      · simp [placeIn_decode,hd,mix,hp,pairCode_coordinates P z i hp]
      · have hi : i ∈ axisSet d.val := by
          change i ∈ axisSet (D.val-P.val.val)
          rw [axis_diff D P sub]
          exact Finset.mem_sdiff.mpr ⟨hd,hp⟩
        simp [placeIn_decode,hd,mix,hp,suf i hi]
    · have t := digit_project D z i
      rw [hz] at t
      simp only [hd,reduceIte] at t
      simp [placeIn_decode,hd,t]
  apply Fin.ext
  exact (encode_decode (placeIn D P w (pairCode P z))).symm.trans ((congrArg encode den).trans (encode_decode z))

#print axioms sub_axes
#print axioms placeIn_inj
#print axioms placeIn_suffix
#print axioms placeIn_eq
end OACanonicalPairGraphIndex

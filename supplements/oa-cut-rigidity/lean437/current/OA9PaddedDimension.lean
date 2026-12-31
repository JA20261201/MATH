import OAPairDimension
import CanonicalGrid

/-! Domain words are indexed exactly as in the finite OA witness:
full words outside the selected axes are zero-padded, not repeated. -/
noncomputable section
open OAGeneralCuts OAGeneralRigidity OAPairDimension OACanonicalCover OA9Third Matrix
namespace OA9PaddedDimension
set_option maxHeartbeats 3000000
set_option maxRecDepth 32000

def domain (m : Fin 16) : Finset (Fin 4) := Finset.univ.filter fun i => sel m.val i.val

theorem onDomain : ∀ (m : Fin 16) (w : Fin 81),
    project w.val m.val = w.val ↔ ∀ i : Fin 4, i ∉ domain m → decode w.val i = 0 := by decide

def restrictWord (m : Fin 16) (w : Fin 81) : Dom (k:=2) (domain m) (Fin 3) :=
  fun i => decode w.val i.val

def extendWord (m : Fin 16) (v : Dom (k:=2) (domain m) (Fin 3)) : W :=
  fun i => if hi : i ∈ domain m then v ⟨i,hi⟩ else 0

def embedWord (m : Fin 16) (v : Dom (k:=2) (domain m) (Fin 3)) : Fin 81 :=
  ⟨encode (extendWord m v),encode_bound _⟩

theorem embedded_onDomain (m : Fin 16) (v : Dom (k:=2) (domain m) (Fin 3)) :
    project (embedWord m v).val m.val = (embedWord m v).val := by
  apply (onDomain _ _).mpr
  intro i hi
  simp [embedWord, decode_encode, extendWord, hi]

theorem restrict_embed (m : Fin 16) (v : Dom (k:=2) (domain m) (Fin 3)) :
    restrictWord m (embedWord m v) = v := by
  funext i
  simp [restrictWord, embedWord, decode_encode, extendWord, i.property]

def pad (K : Type) [Field K] (m : Fin 16) :
    (Dom (k:=2) (domain m) (Fin 3) → K) →ₗ[K] (Fin 81 → K) where
  toFun h w := if project w.val m.val = w.val then h (restrictWord m w) else 0
  map_add' x y := by funext w; split <;> simp_all
  map_smul' a x := by funext w; split <;> simp_all

theorem pad_inj (K : Type) [Field K] (m : Fin 16) : Function.Injective (pad K m) := by
  intro x y h
  funext v
  simpa [pad, embedded_onDomain, restrict_embed] using congrFun h (embedWord m v)

/-- Add zero-outside-domain equations to any rational system of graph equations. -/
def stack {ι : Type} (m : Fin 16) (C : Matrix ι (Fin 81) ℚ) :
    Matrix (Sum ι (Fin 81)) (Fin 81) ℚ :=
  Sum.elim C (fun i j => if project i.val m.val ≠ i.val ∧ i = j then 1 else 0)

theorem padding_kernel {ι : Type} (m : Fin 16) (C : Matrix ι (Fin 81) ℚ) (h : Fin 81 → ℚ) :
    h ∈ LinearMap.ker (stack m C).mulVecLin ↔
      h ∈ LinearMap.ker C.mulVecLin ∧ ∀ w, project w.val m.val ≠ w.val → h w = 0 := by
  constructor
  · intro e
    change (stack m C).mulVec h = 0 at e
    refine ⟨funext (fun i => congrFun e (Sum.inl i)), ?_⟩
    intro w hw
    have eq := congrFun e (Sum.inr w)
    change (∑ j, (if project w.val m.val ≠ w.val ∧ w = j then (1:ℚ) else 0) * h j) = 0 at eq
    simpa [hw,ite_mul] using eq
  · rintro ⟨e,z⟩
    change (stack m C).mulVec h = 0
    funext i
    cases i with
    | inl i => exact congrFun (show C.mulVec h = 0 from e) i
    | inr i =>
      change (∑ j, (if project i.val m.val ≠ i.val ∧ i = j then (1:ℚ) else 0) * h j) = 0
      by_cases hi : project i.val m.val = i.val
      · simp [hi]
      · simp [hi,ite_mul,z i hi]

theorem certificate_dimension {ι : Type} [Fintype ι] (m : Fin 16)
    {d Q : ℤ} (hd : 0 < d) (hQ : 2 ≤ Q) (Z B : W → ℤ) (E V : Tensor 2 (Fin 3))
    (grid : ∀ w, (Z w : ℂ) = (d:ℂ) * V w)
    (model : ∀ w, V w = indicator TC w + (Q:ℂ) * (B w:ℂ) + E w)
    (cp : CPAtMost V 6) (budget : (d:ℝ)^2 * (∑ w, Complex.normSq (E w)) < 4)
    (c₀ : Cut 2) (sub₀ : c₀.val ⊆ domain m) (C : Matrix ι (Fin 81) ℚ)
    (sound : ∀ h : joint V TC (domain m), (C.map (algebraMap ℚ ℂ)).mulVec (pad ℂ m h.val) = 0) :
    6 ≤ Module.finrank ℚ (LinearMap.ker (stack m C).mulVecLin) := by
  classical
  let U : W → ℤ := fun w => if TC w then 1 else 0
  have u (w : W) : (U w : ℂ) = indicator TC w := by
    by_cases h : TC w <;> simp [U, indicator, h]
  let R : W → ℤ := fun w => Z w - d * U w - d * Q * B w
  have hr : ∀ w, (R w : ℂ) = (d:ℂ)*E w :=
    OAEnergy.residual_integral d Q Z U B V E grid (by intro w; rw [u]; exact model w)
  have hl := OAEnergyThree.energy_lt_four_of_budget R E d hr budget
  have hm' (w : W) : (d:ℂ)*V w = (d:ℂ)*indicator TC w +
      (R w:ℂ) + ((d*Q:ℤ):ℂ)*(B w:ℂ) := by
    rw [model,hr]
    push_cast
    ring
  have n : Fintype.card (Code TC) = 9 := by rw [card_code TC code_full]; decide
  have dim := from_three_units (determines code_full) n hd hQ B R hm' (by omega) cp _ c₀ sub₀
  let Wc := joint V TC (domain m)
  let A := (stack m C).map (algebraMap ℚ ℂ)
  let F : Wc →ₗ[ℂ] LinearMap.ker A.mulVecLin :=
    ((pad ℂ m).comp Wc.subtype).codRestrict _ (by
      intro h
      change A.mulVec (pad ℂ m h.val) = 0
      funext i
      cases i with
      | inl i => exact congrFun (sound h) i
      | inr i =>
        change (∑ j, algebraMap ℚ ℂ (if project i.val m.val ≠ i.val ∧ i = j then 1 else 0) * (pad ℂ m h.val) j) = 0
        by_cases hi : project i.val m.val = i.val
        · simp [hi]
        · apply Finset.sum_eq_zero; intro j _; by_cases hij : i = j
          · subst j; simp [hi,pad]
          · simp [hi,hij])
  have hinj : Function.Injective F := by
    intro h g e
    exact Subtype.ext (pad_inj ℂ m (congrArg Subtype.val e))
  exact dim.trans ((LinearMap.finrank_le_finrank_of_injective hinj).trans
    (PairRank.ker_descent (L:=ℂ) (stack m C)))

end OA9PaddedDimension
#print axioms OA9PaddedDimension.certificate_dimension
#print axioms OA9PaddedDimension.padding_kernel

import OA9PaddedDimension
import TensorCleanFiber

noncomputable section
open OAGeneralCuts OAGeneralRigidity OACanonicalCover OAPairDimension OA9PaddedDimension
open OA9Third.TensorCleanGraph Matrix Submodule
open scoped BigOperators Classical Matrix
namespace OA9PairGraphStack
open OA9Third
set_option maxRecDepth 32000
set_option maxHeartbeats 3000000

def opposite (c : Cut 2) : Cut 2 := ⟨c.valᶜ, by rw [Finset.card_compl,c.property]; decide⟩

theorem transpose_flat (V : Tensor 2 (Fin 3)) (c : Cut 2) :
    (flat (opposite c) TC V)ᵀ = flat c TC V := by
  ext i j
  change V _ = V _
  apply congrArg V
  funext t
  by_cases ht : t ∈ c.val <;> simp [opposite,mix,ht]

def coordinate (m : Fin 16) (c : Cut 2) (b : W) (a : Code TC) : Fin 81 :=
  embedWord m (paste c a.val b)

def graphCoeff (Q : ℤ) (B R : W → ℤ) (c : Cut 2) :=
  let G := good (T:=TC) (opposite c) R
  let L : G → Code TC := Subtype.val
  let H : {a // a ∉ G} → Code TC := Subtype.val
  let A := intFlat (opposite c) TC B
  OA9Third.GraphCoefficient.coef Q (A.submatrix L L) (A.submatrix L H)

abbrev Idx (m : Fin 16) (R : W → ℤ) :=
  (c : {c : Cut 2 // c.val ⊆ domain m}) × W ×
    {a : Code TC // a ∉ good (T:=TC) (opposite c.val) R}

def functional {X : Type} [Fintype X] (z : Fin 81) (e : X → Fin 81) (a : X → ℚ)
    (Q : ℤ) (j : Fin 81) : ℚ :=
  (if z = j then 1 else 0) - Q * (∑ x, if e x = j then a x else 0)

theorem functional_eval {X K : Type} [Fintype X] [Field K] [CharZero K]
    (z : Fin 81) (e : X → Fin 81) (a : X → ℚ) (Q : ℤ) (h : Fin 81 → K) :
    (∑ j, (functional z e a Q j : K) * h j) = h z - Q * ∑ x, (a x:K) * h (e x) := by
  classical
  simp only [functional,Rat.cast_sub,Rat.cast_mul,apply_ite,Rat.cast_one,Rat.cast_zero,
    Rat.cast_intCast,Rat.cast_sum,sub_mul,ite_mul,one_mul,zero_mul,Finset.sum_sub_distrib,
    mul_assoc,Finset.sum_ite_eq,Finset.mem_univ,ite_true,← Finset.mul_sum]
  congr 1
  congr 1
  simp_rw [Finset.sum_mul,ite_mul,zero_mul]
  rw [Finset.sum_comm]
  simp

def rows (m : Fin 16) (Q : ℤ) (B R : W → ℤ) : Matrix (Idx m R) (Fin 81) ℚ :=
  fun ⟨⟨c,_⟩,b,t⟩ j => functional (coordinate m c b t.val)
    (fun x => coordinate m c b x.val) (fun x => graphCoeff Q B R c x t) Q j

/-- Concrete soundness for every physical pair and every suffix; no
user-supplied matrix or membership premise remains. -/
theorem sound (m : Fin 16) {d Q : ℤ} (hd : d ≠ 0) (p : ℕ) [Fact p.Prime] (hp : (p:ℤ) ∣ Q)
    (B R : W → ℤ) (V : Tensor 2 (Fin 3))
    (model : ∀ w, (d:ℂ)*V w = (d:ℂ)*indicator TC w + (R w:ℂ) + ((d*Q:ℤ):ℂ)*(B w:ℂ))
    (cp : CPAtMost V 6) (low : OAEnergy.energy R ≤ 3)
    (h : joint V TC (domain m)) :
    ((rows m Q B R).map (algebraMap ℚ ℂ)).mulVec (pad ℂ m h.val) = 0 := by
  classical
  funext i
  obtain ⟨⟨c,sub⟩,b,t⟩ := i
  let f : Code TC → ℂ := fun a => h.val (paste c a.val b)
  have hh := h.property c sub b
  change f ∈ LinearMap.range (flat c TC V).mulVecLin at hh
  rw [Matrix.range_mulVecLin, ← transpose_flat V c, Matrix.col_transpose] at hh
  have n : Fintype.card (Code TC) = 9 := by rw [card_code TC code_full]; decide
  have he := (actual_fiber_complex (determines code_full) (opposite c) n hd p hp B R V model cp low f hh).1 t
  change (∑ j, (functional (coordinate m c b t.val) (fun x => coordinate m c b x.val)
    (fun x => graphCoeff Q B R c x t) Q j : ℂ) * pad ℂ m h.val j) = 0
  rw [functional_eval]
  apply sub_eq_zero.mpr
  simpa only [coordinate,pad,LinearMap.coe_mk,AddHom.coe_mk,embedded_onDomain,ite_true,restrict_embed,f,graphCoeff] using he

def residual (d Q : ℤ) (Z B : W → ℤ) (w : W) : ℤ :=
  Z w - d * (if TC w then 1 else 0) - d * Q * B w

/-- The actual finite rational graph space used at this certificate mask. -/
def graphSpace (m : Fin 16) (Q : ℤ) (B R : W → ℤ) :=
  LinearMap.ker (stack m (rows m Q B R)).mulVecLin

theorem zero_outside (m : Fin 16) (Q : ℤ) (B R : W → ℤ) (h : graphSpace m Q B R) :
    ∀ w, project w.val m.val ≠ w.val → h.val w = 0 :=
  ((padding_kernel m _ h.val).mp h.property).2

theorem graph_equation (m : Fin 16) (Q : ℤ) (B R : W → ℤ) (h : graphSpace m Q B R)
    (c : Cut 2) (sub : c.val ⊆ domain m) (b : W)
    (t : {a : Code TC // a ∉ good (T:=TC) (opposite c) R}) :
    h.val (coordinate m c b t.val) = (Q:ℚ) * ∑ x,
      graphCoeff Q B R c x t * h.val (coordinate m c b x.val) := by
  have e := ((padding_kernel m _ h.val).mp h.property).1
  change (rows m Q B R).mulVec h.val = 0 at e
  have et := congrFun e (⟨⟨c,sub⟩,b,t⟩ : Idx m R)
  have hsum := functional_eval (coordinate m c b t.val) (fun x => coordinate m c b x.val)
    (fun x => graphCoeff Q B R c x t) Q h.val
  change (∑ j, functional (coordinate m c b t.val) (fun x => coordinate m c b x.val)
     (fun x => graphCoeff Q B R c x t) Q j * h.val j) = 0 at et
  apply sub_eq_zero.mp
  simpa only [Rat.cast_id] using hsum.symm.trans et

theorem concrete_dimension (m : Fin 16)
    {d Q : ℤ} (hd : 0 < d) (hQ : 2 ≤ Q) (p : ℕ) [Fact p.Prime] (hp : (p:ℤ) ∣ Q)
    (Z B : W → ℤ) (E V : Tensor 2 (Fin 3))
    (grid : ∀ w, (Z w : ℂ) = (d:ℂ) * V w)
    (model : ∀ w, V w = indicator TC w + (Q:ℂ) * (B w:ℂ) + E w)
    (cp : CPAtMost V 6) (budget : (d:ℝ)^2 * (∑ w, Complex.normSq (E w)) < 4)
    (c₀ : Cut 2) (sub₀ : c₀.val ⊆ domain m) :
    6 ≤ Module.finrank ℚ (graphSpace m Q B (residual d Q Z B)) := by
  classical
  let U : W → ℤ := fun w => if TC w then 1 else 0
  have u (w : W) : (U w : ℂ) = indicator TC w := by
    by_cases h : TC w <;> simp [U, indicator, h]
  let R := residual d Q Z B
  have hr : ∀ w, (R w : ℂ) = (d:ℂ)*E w :=
    OAEnergy.residual_integral d Q Z U B V E grid (by intro w; rw [u]; exact model w)
  have hl := OAEnergyThree.energy_lt_four_of_budget R E d hr budget
  have hmodel (w : W) : (d:ℂ)*V w = (d:ℂ)*indicator TC w +
      (R w:ℂ) + ((d*Q:ℤ):ℂ)*(B w:ℂ) := by
    rw [model,hr]
    push_cast
    ring
  exact certificate_dimension m hd hQ Z B E V grid model cp budget c₀ sub₀
    (rows m Q B R) (sound m (ne_of_gt hd) p hp B R V hmodel cp (by omega))

end OA9PairGraphStack
#print axioms OA9PairGraphStack.sound

#print axioms OA9PairGraphStack.concrete_dimension
#print axioms OA9PairGraphStack.graph_equation

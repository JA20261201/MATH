import Cycle16RealQR
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/- Transport a single nonzero measured minor through arbitrarily many
successive factors, allowing a rectangular terminal map.  There is one
nonzero-minor hypothesis, not one independence or determinant assumption
per stage. The residual terminal minor is retained explicitly. -/
open scoped BigOperators
open Cycle16.RealQR
namespace Cycle16.QRChain
variable {E G : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup G] [InnerProductSpace ℝ G] {r : ℕ}

def run : List (E →ₗ[ℝ] E) → E →ₗ[ℝ] E
  | [] => LinearMap.id
  | A::As => (run As).comp A

noncomputable def output (As : List (E →ₗ[ℝ] E)) (v : Fin r → E) : Fin r → E :=
  match As with
  | [] => v
  | A::tail => output tail (fun i => A (Q v i))

noncomputable def diagonals (As : List (E →ₗ[ℝ] E)) (v : Fin r → E) : List ℝ :=
  match As with
  | [] => []
  | A::tail => List.ofFn (fun i => R v i i) ++ diagonals tail (fun i => A (Q v i))

noncomputable def minor (F : E →ₗ[ℝ] G) (w : Fin r → G) (v : Fin r → E) : ℝ :=
  (Matrix.of (fun i j => inner ℝ (w i) (F (v j)))).det

theorem chain (As : List (E →ₗ[ℝ] E)) (F : E →ₗ[ℝ] G) (w : Fin r → G) (v : Fin r → E)
    (hn : minor (F.comp (run As)) w v ≠ 0) :
    minor F w (output As v) ≠ 0 ∧
    (∀ s ∈ diagonals As v, 0 < s) ∧
    minor (F.comp (run As)) w v = minor F w (output As v) * (diagonals As v).prod := by
  induction As generalizing v with
  | nil =>
    exact ⟨hn,by simp [diagonals],by simp [run,output,diagonals]⟩
  | cons A As ih =>
    obtain ⟨hnnext,hpos,he⟩ := nonzero_stage v (F.comp (run (A::As))) w hn
    let u := fun i => A (Q v i)
    change minor (F.comp (run As)) w u ≠ 0 at hnnext
    change minor (F.comp (run (A::As))) w v =
      minor (F.comp (run As)) w u * ∏ i, R v i i at he
    obtain ⟨h1,h2,h3⟩ := ih u hnnext
    refine ⟨h1,?_,?_⟩
    · intro s hs
      rcases List.mem_append.mp hs with hl|hr
      · obtain ⟨i,hi⟩ := List.mem_ofFn.mp hl
        exact hi ▸ (hpos i).1
      · exact h2 s hr
    · rw [he,h3]
      simp only [output,diagonals,List.prod_append,List.prod_ofFn]
      dsimp only [u]
      ring

theorem list_log (xs : List ℝ) (hp : ∀ x ∈ xs, 0 < x) :
    0 < xs.prod ∧ Real.log xs.prod = (xs.map Real.log).sum := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    have hx := hp x (by simp)
    obtain ⟨hs,he⟩ := ih (fun z hz => hp z (by simp [hz]))
    exact ⟨mul_pos hx hs, by simp [Real.log_mul hx.ne' hs.ne',he]⟩

/-- Exact *logarithmic* stage identity, retaining the measured determinant
of the final normalized boundary. -/
theorem log_chain (As : List (E →ₗ[ℝ] E)) (F : E →ₗ[ℝ] G) (w : Fin r → G) (v : Fin r → E)
    (hn : minor (F.comp (run As)) w v ≠ 0) :
    Real.log |minor (F.comp (run As)) w v| =
    Real.log |minor F w (output As v)| + ((diagonals As v).map Real.log).sum := by
  obtain ⟨hend,hpos,he⟩ := chain As F w v hn
  obtain ⟨hp,hl⟩ := list_log _ hpos
  rw [he,abs_mul,abs_of_pos hp,Real.log_mul (abs_ne_zero.mpr hend) hp.ne',hl]

#print axioms chain
#print axioms log_chain
end Cycle16.QRChain


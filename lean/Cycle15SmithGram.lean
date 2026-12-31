import Cycle15SmithPower

/-! Integer transpose and positive power bridge for the Smith transfer.
The proof uses exact finite sums, not real inner products or an SVD. -/
namespace Cycle15.SmithGram
open Cycle15.SmithPower

def zs (l : List I) (f : I → Int) : Int :=
  match l with
  | [] => 0
  | i :: t => f i + zs t f

private theorem zs_add (l : List I) (f g : I → Int) :
    zs l (fun i => f i + g i) = zs l f + zs l g := by
  induction l with
  | nil => simp [zs]
  | cons i l ih => simp only [zs, ih]; omega

private theorem zs_zero (l : List I) : zs l (fun _ => 0) = 0 := by
  induction l with
  | nil => rfl
  | cons i l ih => simp [zs,ih]

private theorem zs_scale (l : List I) (c : Int) (f : I → Int) :
    zs l (fun i => c*f i) = c * zs l f := by
  induction l with
  | nil => simp [zs]
  | cons i l ih => simp [zs,ih,Int.mul_add]

private theorem zs_swap (l : List I) (s : List J) (f : I → J → Int) :
    zs l (fun i => zs s (f i)) = zs s (fun j => zs l (fun i => f i j)) := by
  induction l with
  | nil => simp only [zs]; rw [zs_zero]
  | cons i l ih => simp only [zs,ih,zs_add]

private theorem sq_nonneg (x : Int) : 0 ≤ x*x := by
  by_cases h : 0≤x
  · exact Int.mul_nonneg h h
  · exact Int.le_of_lt (Int.mul_pos_of_neg_of_neg (by omega) (by omega))

private theorem sumsq_nonneg (l : List I) (f : I → Int) :
    0 ≤ zs l (fun i => f i * f i) := by
  induction l with
  | nil => simp [zs]
  | cons i l ih => simp only [zs]; exact Int.add_nonneg (sq_nonneg _) ih

private theorem sumsq_zero_coord (l : List I) (f : I → Int)
    (h : zs l (fun i => f i * f i) = 0) {i : I} (hi : i ∈ l) :
    f i = 0 := by
  induction l with
  | nil => simp at hi
  | cons j l ih =>
    have hleft := sq_nonneg (f j)
    have hright := sumsq_nonneg l f
    simp only [zs] at h
    rcases List.mem_cons.mp hi with hij | hil
    · subst i
      have he : f j * f j = 0 := by omega
      exact (Int.mul_eq_zero.mp he).elim id id
    · exact ih (by omega) hil

def matrixMap (B : Fin n → Fin m → Int) : ZMap (Fin m) (Fin n) where
  act x i := zs (List.finRange m) (fun j => B i j * x j)
  add x y := by
    funext i; dsimp [vadd]; simp only [Int.mul_add,zs_add]
  scale c x := by
    funext i; dsimp [vscale]
    simp only [Int.mul_left_comm (B i _) c, zs_scale]

def innerZ (x y : V (Fin n)) : Int := zs (List.finRange n) (fun i => x i * y i)

theorem transpose_pairing (B : Fin n → Fin m → Int) (x : V (Fin m)) (y : V (Fin n)) :
    innerZ ((matrixMap B).act x) y = innerZ x ((matrixMap (fun j i => B i j)).act y) := by
  dsimp [innerZ,matrixMap]
  calc
    _ = zs (List.finRange n) (fun i => zs (List.finRange m)
        (fun j => y i * (B i j * x j))) := by
      congr 1; funext i; rw [zs_scale,Int.mul_comm]
    _ = zs (List.finRange m) (fun j => zs (List.finRange n)
        (fun i => y i * (B i j * x j))) := zs_swap _ _ _
    _ = _ := by
      congr 1; funext j; rw [← zs_scale]
      congr 1; funext i; grind

theorem gram_kernel (B : Fin n → Fin m → Int) (x : V (Fin m)) :
    (matrixMap (fun j i => B i j)).act ((matrixMap B).act x) = vzero ↔
      (matrixMap B).act x = vzero := by
  constructor
  · intro h
    have hs := transpose_pairing B x ((matrixMap B).act x)
    rw [h] at hs
    have hzero : innerZ x vzero = 0 := by simp [innerZ,vzero,zs_zero]
    rw [hzero] at hs
    funext i
    exact sumsq_zero_coord _ _ hs (List.mem_finRange i)
  · intro h; rw [h]; exact ZMap.zero_act _

def compose (M : ZMap κ μ) (A : ZMap ι κ) : ZMap ι μ where
  act x := M.act (A.act x)
  add x y := by rw [A.add,M.add]
  scale c x := by rw [A.scale,M.scale]

def powMap (A : ZMap ι ι) : Nat → ZMap ι ι
  | 0 => ⟨id, fun _ _ => rfl, fun _ _ => rfl⟩
  | p+1 => compose A (powMap A p)

theorem powMap_act (A : ZMap ι ι) (p : Nat) (x : V ι) :
    (powMap A p).act x = iter A x p := by
  induction p with
  | zero => rfl
  | succ p ih => change A.act ((powMap A p).act x) = A.act (iter A x p); rw [ih]

/-- Actual integral operator M=Aᵀ A^(p+1). -/
def gramPower (B : Fin n → Fin n → Int) (p : Nat) :=
  compose (matrixMap (fun j i => B i j)) (powMap (matrixMap B) (p+1))

theorem gram_power_kernel (B : Fin n → Fin n → Int) (p : Nat) (v : V (Fin n)) :
    (gramPower B p).act v = vzero ↔ iter (matrixMap B) v (p+1) = vzero := by
  change (matrixMap (fun j i => B i j)).act ((powMap (matrixMap B) (p+1)).act v)
    = vzero ↔ _
  rw [powMap_act]
  exact gram_kernel B (iter (matrixMap B) v p)

/-- Canonical integer-matrix instance: cokernel collisions after applying
Aᵀ A^(p+1) separate every reduced Smith-box representative. The source
diagonalization interface is stated as integral probes and representative
lifts; the matrix-kernel implication is now entirely derived. -/
theorem matrix_smith_transfer {I X : Type} (B : Fin n → Fin n → Int)
    (d : Int) (p : Nat) (t : I → Nat) (ht : ∀ i, 0 < t i)
    (ρ : ZMap (Fin n) I)
    (hC : ∀ w i, (t i : Int) ∣ ρ.act ((shift (matrixMap B) d).act w) i)
    (z : ((i : I) → Fin (t i / (t i).gcd (d.natAbs^(p+1)))) → V (Fin n))
    (hz : ∀ x i, ρ.act (z x) i = ((x i).val : Int))
    (f : ((i : I) → Fin (t i / (t i).gcd (d.natAbs^(p+1)))) → X)
    (hf : ∀ x y, f x = f y → ∃ w, (gramPower B p).act (vsub (z x) (z y)) =
      (gramPower B p).act ((shift (matrixMap B) d).act w)) :
    ∀ x y, f x = f y → x = y :=
  smith_transfer_injective t ht (matrixMap B) (gramPower B p) d (p+1)
    (fun v => (gram_power_kernel B p v).mp) ρ hC z hz f hf

#print axioms transpose_pairing
#print axioms gram_kernel
#print axioms powMap_act
#print axioms gram_power_kernel
#print axioms matrix_smith_transfer
end Cycle15.SmithGram

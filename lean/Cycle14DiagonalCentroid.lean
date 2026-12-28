import Std

/-! # Coordinate rigidity of a diagonal tensor

Lean 4.37.1, standard library only. The scalar structure is the field
interface in Lean.Grind; in particular the result specializes to Rat.
An order-(3+m) tensor is evaluated from its finite sum, not by assuming
its evaluations on special inputs. The transferring operation need not
be linear. -/
namespace Cycle14Diagonal
open Lean.Grind
variable {K : Type u} [Field K]

def finSum : (d : Nat) → (Fin d → K) → K
  | 0, _ => 0
  | n+1, f => f 0 + finSum n (fun i => f i.succ)

private theorem finSum_zero (d : Nat) : finSum d (fun _ => (0 : K)) = 0 := by
  induction d with
  | zero => rfl
  | succ n ih => simp [finSum, ih, Semiring.add_zero]

private theorem finSum_pick (d : Nat) (j : Fin d) (v : K) :
    finSum d (fun i => if i = j then v else 0) = v := by
  induction d with
  | zero => exact Fin.elim0 j
  | succ n ih =>
    refine Fin.cases ?_ (fun k => ?_) j
    · simp [finSum, Fin.succ_ne_zero, finSum_zero, Semiring.add_zero]
    · simp [finSum, Ne.symm (Fin.succ_ne_zero k), ih, AddCommMonoid.zero_add]

abbrev Vec (K : Type u) (d : Nat) := Fin d → K

def basis {d} (j : Fin d) : Vec K d := fun i => if i = j then 1 else 0

def tailProduct {d} : List (Vec K d) → Fin d → K
  | [], _ => 1
  | v :: u, i => v i * tailProduct u i

private theorem tailProduct_ones {d} (m : Nat) (i : Fin d) :
    tailProduct (List.replicate m (fun _ : Fin d => (1 : K))) i = 1 := by
  induction m with
  | zero => rfl
  | succ m ih => simp [List.replicate_succ, tailProduct, ih, Semiring.one_mul]

def form {d} (w x y z : Vec K d) (u : List (Vec K d)) : K :=
  finSum d (fun i => w i * x i * y i * z i * tailProduct u i)

def Transfers {d} (w : Vec K d) (m : Nat) (N : Vec K d → Vec K d) : Prop :=
  ∀ x y z u, u.length = m → form w (N x) y z u = form w x (N y) z u

private theorem eval_probe {d} (w x y : Vec K d) (m : Nat) (j : Fin d) :
    form w x y (basis j) (List.replicate m (fun _ => 1)) = w j * x j * y j := by
  unfold form
  refine Eq.trans ?_ (finSum_pick d j (w j * x j * y j))
  apply congrArg (finSum d)
  funext i
  by_cases h : i = j
  · subst i; simp [basis, tailProduct_ones, Semiring.mul_one]
  · simp [basis, h, tailProduct_ones, Semiring.mul_zero, Semiring.mul_one]

/-- Exact characterization on the support of the weights; zero-weight
coordinates of the output have no restrictions. -/
theorem transfer_iff_coordinate {d m} (w : Vec K d) (N : Vec K d → Vec K d) :
    Transfers w m N ↔ ∀ j, w j ≠ 0 → ∀ x, N x j = x j * N (basis j) j := by
  constructor
  · intro ht j hj x
    have h := ht x (basis j) (basis j) (List.replicate m (fun _ => 1)) (by simp)
    rw [eval_probe, eval_probe] at h
    have h' : w j * N x j = w j * (x j * N (basis j) j) := by
      simpa [basis, Semiring.mul_one, Semiring.mul_assoc] using h
    have e := congrArg (fun b : K => (w j)⁻¹ * b) h'
    simpa only [← Semiring.mul_assoc, Field.inv_mul_cancel hj, Semiring.one_mul] using e
  · intro h x y z u _
    unfold form
    apply congrArg (finSum _)
    funext i
    by_cases hw : w i = 0
    · simp [hw, Semiring.zero_mul]
    · rw [h i hw x, h i hw y]
      simp only [CommSemiring.mul_comm, CommSemiring.mul_left_comm]

/-- With full support the only transferable operators are diagonal, even
among arbitrary functions. In particular every off-diagonal matrix entry
vanishes when evaluated on the standard basis. -/
theorem offDiagonal_zero {d m} {w : Vec K d} {N : Vec K d → Vec K d}
    (ht : Transfers w m N) {i j : Fin d} (hwj : w j ≠ 0) (hne : i ≠ j) :
    N (basis i) j = 0 := by
  rw [(transfer_iff_coordinate w N).mp ht j hwj (basis i)]
  simp [basis, Ne.symm hne, Semiring.zero_mul]

def iter {X : Type u} (N : X → X) : Nat → X → X
  | 0, x => x
  | n+1, x => N (iter N n x)

theorem iteration_coordinate {d m} {w : Vec K d} {N : Vec K d → Vec K d}
    (ht : Transfers w m N) {j : Fin d} (hj : w j ≠ 0)
    (n : Nat) (x : Vec K d) : iter N n x j = x j * (N (basis j) j)^n := by
  induction n with
  | zero => simp [iter, Semiring.pow_zero, Semiring.mul_one]
  | succ n ih =>
    rw [iter, (transfer_iff_coordinate w N).mp ht j hj, ih, Semiring.pow_succ,
      Semiring.mul_assoc]

/-- Nilpotence forces zero on every nonzero-weight output coordinate.
Setting all weights nonzero immediately implies N is the zero operator. -/
theorem nilpotent_support_zero {d m} {w : Vec K d} {N : Vec K d → Vec K d}
    (ht : Transfers w m N) (hn : ∃ n, ∀ x, iter N n x = (fun _ => 0))
    {j : Fin d} (hj : w j ≠ 0) (x : Vec K d) : N x j = 0 := by
  obtain ⟨n,hn⟩ := hn
  have he := congrFun (hn (basis j)) j
  rw [iteration_coordinate ht hj] at he
  have hp : (N (basis j) j)^n = 0 := by simpa [basis, Semiring.one_mul] using he
  rw [(transfer_iff_coordinate w N).mp ht j hj x,
      Field.of_pow_eq_zero _ _ hp, Semiring.mul_zero]

theorem nilpotent_fullSupport_zero {d m} {w : Vec K d} {N : Vec K d → Vec K d}
    (hw : ∀ j, w j ≠ 0) (ht : Transfers w m N)
    (hn : ∃ n, ∀ x, iter N n x = (fun _ => 0)) : N = (fun _ _ => 0) := by
  funext x j
  exact nilpotent_support_zero ht hn (hw j) x

#print axioms transfer_iff_coordinate
#print axioms offDiagonal_zero
#print axioms iteration_coordinate
#print axioms nilpotent_support_zero
#print axioms nilpotent_fullSupport_zero
end Cycle14Diagonal

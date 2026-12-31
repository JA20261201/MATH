import Std

namespace OA11Energy5
set_option maxRecDepth 20000
set_option maxHeartbeats 1600000

def data6 : List (List (List Int)) := [
  [[1,2,0], [0,1,0], [0,0,1], [1,2,1]],
  [[3,2,0], [0,1,2], [1,1,1], [0,2,1]],
  [[1,2,0], [1,1,2], [3,1,0], [0,0,1]],
  [[0,0,1], [0,0,1], [1,1,2], [2,1,0]],
  [[0,2,3], [1,2,1], [1,0,2], [2,1,0]],
  [[1,2,1], [1,2,0], [1,0,0], [2,1,1]]]

def f (i : Fin 6) (a : Fin 4) (j : Nat) : Int := data6[i.val]![a.val]![j]!
def first (n : Nat) := n/27%3
def second (n : Nat) := n/9%3
def third (n : Nat) := n/3%3
def fourth (n : Nat) := n%3
def term (i : Fin 6) (n : Nat) : Int :=
  f i 0 (first n) * f i 1 (second n) * f i 2 (third n) * f i 3 (fourth n)
def X (n : Nat) : Int := ((List.finRange 6).map (fun i => term i n)).sum
def T (n : Nat) : Int := if third n = (first n + second n)%3 ∧
  fourth n = (2*first n + second n)%3 then 1 else 0
def R (n : Nat) : Int := if n ∈ ([1,5,15,56,76] : List Nat) then 1 else 0
def B (n : Nat) : Int := (X n - 2*T n - R n)/4

theorem grid : ∀ n : Fin 81, X n.val = 2*T n.val + R n.val + 4*B n.val := by decide

theorem energy : ((List.range 81).map (fun n => R n * R n)).sum = 5 := by decide

#print axioms grid
#print axioms energy
end OA11Energy5


namespace OA11Energy5

def rs : List Nat := [0,1,2,3,4,8]
def cs : List Nat := [0,1,2,3,5,6]
def m6 : List (List Int) := [[2,1,4,0,1,0],[4,8,8,0,4,1],[0,12,12,0,8,0],
  [8,4,8,0,2,8],[16,12,12,0,4,18],[8,4,0,2,0,16]]

theorem selected_ab_cd_minor : ∀ i j : Fin 6,
  X (9*rs[i.val]! + cs[j.val]!) = m6[i.val]![j.val]! := by decide

def alternate : List Int → Int
  | [] => 0
  | n :: ns => n - alternate ns

/-- Ordinary Laplace expansion down successive rows and distinct ordered columns. -/
def laplace (M : Nat → Nat → Int) : List Nat → List Nat → Int
  | [], _ => 1
  | r :: rs, cs => alternate (cs.map (fun c => M r c * laplace M rs (cs.erase c)))

theorem selected_det :
  laplace (fun i j => m6[i]![j]!) (List.range 6) (List.range 6) = 128 := by decide

#print axioms selected_ab_cd_minor
#print axioms selected_det
end OA11Energy5



namespace OA11Energy5

def address (a b c e : Fin 3) : Nat := 27*a.val + 9*b.val + 3*c.val + e.val
def scaleA (n : Nat) : Rat := (X n : Rat) / 2
def scaleE (n : Nat) : Rat := (R n : Rat) / 2
def ratFactor (i : Fin 6) (k : Fin 4) (x : Fin 3) : Rat :=
  if k=0 then (f i k x.val : Rat) / 2 else (f i k x.val : Rat)

/-- An actual rational four-mode CP decomposition, with the global scale placed in
    its first factor only. Existence over the complex numbers follows by embedding. -/
theorem normalized_six_products :
    ∃ g : Fin 6 → Fin 4 → Fin 3 → Rat, ∀ a b c e : Fin 3,
      scaleA (address a b c e) = ((List.finRange 6).map
        (fun i => g i 0 a * g i 1 b * g i 2 c * g i 3 e)).sum := by
  exact ⟨ratFactor, by decide +kernel⟩

theorem normalized_model : ∀ n : Fin 81,
    scaleA n.val = (T n.val : Rat) + 2*(B n.val : Rat) + scaleE n.val := by decide +kernel

theorem normalized_error_energy :
    4 * ((List.range 81).map (fun n => scaleE n * scaleE n)).sum = 5 := by decide +kernel

#print axioms normalized_six_products
#print axioms normalized_model
#print axioms normalized_error_energy
end OA11Energy5


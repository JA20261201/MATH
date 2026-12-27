import Std
namespace OA11Universal
set_option maxRecDepth 20000
set_option maxHeartbeats 1400000
def baseF (d : Int) : Nat → Nat → Nat → Int
 | 0, 0, 0 => 1
 | 0, 1, 0 => 1
 | 0, 1, 2 => -1
 | 0, 2, 1 => -(d^2)
 | 0, 2, 2 => 1
 | 1, 0, 1 => 1
 | 1, 1, 0 => 1
 | 1, 1, 2 => -1
 | 1, 2, 1 => -(d^2)
 | 1, 2, 2 => 1
 | 2, 0, 0 => 1
 | 2, 0, 1 => d
 | 2, 1, 0 => 1
 | 2, 2, 1 => 1
 | 2, 2, 2 => d
 | 3, 0, 0 => 1
 | 3, 0, 1 => d
 | 3, 1, 2 => 1
 | 3, 2, 1 => 1
 | 3, 2, 2 => d
 | 4, 0, 0 => 1
 | 4, 0, 1 => d
 | 4, 1, 0 => 1
 | 4, 1, 2 => -1
 | 4, 2, 1 => 1-d^2
 | 4, 2, 2 => 1+d
 | 5, 0, 2 => 1
 | 5, 1, 1 => 1
 | 5, 2, 0 => 1
 | _, _, _ => 0
def dirF (d : Int) : Nat → Nat → Nat → Int
 | 0, 0, 2 => d^2
 | 0, 1, 1 => -(d^3)
 | 1, 1, 1 => 1
 | 1, 2, 0 => -(d*(1+d^3))
 | 2, 0, 2 => d^4
 | 2, 1, 1 => d^2
 | 2, 2, 0 => d*(1+d^3)
 | 3, 0, 2 => -d
 | _, _, _ => 0

def la (d : Int) : Nat → Int | 0 => 1 | 1 => d | 2 => 1 | 3 => -1 | 4 => -1 | _ => 0
def be (d : Int) : Nat → Int | 0 => -d | 1 => -(d^2) | 2 => 1 | 3 => d^3 | 5 => d*(1+d^3) | _ => 0
def P0 (d : Int) (i a b c : Nat) :=
  baseF d i 0 a * baseF d i 1 b * baseF d i 2 c
def P1 (d : Int) (i a b c : Nat) :=
  dirF d i 0 a * baseF d i 1 b * baseF d i 2 c +
  baseF d i 0 a * dirF d i 1 b * baseF d i 2 c +
  baseF d i 0 a * baseF d i 1 b * dirF d i 2 c
def sum6 (f : Nat → Int) := f 0 + f 1 + f 2 + f 3 + f 4 + f 5
def residual (n : Nat) : Int := if n ∈ ([1,5,43,76] : List Nat) then 1 else 0
def liftB (n : Nat) : Int := if n ∈ ([12,45,53,60] : List Nat) then 1 else 0
def target (a b c e : Nat) : Int := if c=(a+b)%3 ∧ e=(2*a+b)%3 then 1 else 0
def X (d : Int) (a b c e : Nat) := let n := 27*a+9*b+3*c+e; d*target a b c e + residual n + d^2*liftB n
def Coeffs (d : Int) (a b c : Nat) : Prop :=
  sum6 (fun i=> la d i * P0 d i a b c) = 0 ∧
  sum6 (fun i=> la d i * P1 d i a b c) = d*(1+d^3)*X d a b c 1 ∧
  sum6 (fun i=> be d i * P0 d i a b c) = (1+d^3)*X d a b c 2 ∧
  X d a b c 0 = d*X d a b c 1
theorem all_coefficients (d : Int) (a b c : Fin 3) : Coeffs d a.val b.val c.val := by
  have cases3 : ∀ i : Fin 3, i=0 ∨ i=1 ∨ i=2 := by decide
  rcases cases3 a with rfl|rfl|rfl <;> rcases cases3 b with rfl|rfl|rfl <;>
    rcases cases3 c with rfl|rfl|rfl <;>
    simp [Coeffs,sum6,la,be,P0,P1,baseF,dirF,X,target,residual,liftB] <;> grind

theorem energy_four : ((List.range 81).map (fun n => residual n * residual n)).sum = 4 := by decide

#print axioms all_coefficients
#print axioms energy_four
end OA11Universal

namespace OA11Universal
def P2 (d : Int) (i a b c : Nat) :=
 dirF d i 0 a * dirF d i 1 b * baseF d i 2 c +
 dirF d i 0 a * baseF d i 1 b * dirF d i 2 c +
 baseF d i 0 a * dirF d i 1 b * dirF d i 2 c
def P3 (d : Int) (i a b c : Nat) :=
 dirF d i 0 a * dirF d i 1 b * dirF d i 2 c
def pure3 (d s : Int) (i a b c : Nat) :=
 (baseF d i 0 a+s*dirF d i 0 a) * (baseF d i 1 b+s*dirF d i 1 b) *
 (baseF d i 2 c+s*dirF d i 2 c)
def weight (d : Int) (e : Nat) : Int := if e=0 then d else if e=1 then 1 else 0
def last (e : Nat) : Int := if e=2 then 1 else 0
def num (d s : Int) (a b c e : Nat) :=
 sum6 (fun i => pure3 d s i a b c * (la d i * weight d e + d*s*be d i * last e))
def rem (d s : Int) (a b c e : Nat) :=
 sum6 (fun i =>
   weight d e * la d i * (P2 d i a b c + s*P3 d i a b c) +
   d * last e * be d i * (P1 d i a b c + s*P2 d i a b c + s^2*P3 d i a b c))
theorem per_term (d s : Int) (i a b c e : Nat) :
  pure3 d s i a b c * (la d i * weight d e + d*s*be d i * last e) =
    weight d e * (la d i * P0 d i a b c) +
    s * (weight d e * (la d i * P1 d i a b c) + d * last e * (be d i * P0 d i a b c)) +
    s^2 * (weight d e * la d i * (P2 d i a b c + s*P3 d i a b c) +
    d * last e * be d i * (P1 d i a b c + s*P2 d i a b c + s^2*P3 d i a b c)) := by
  unfold pure3 P0 P1 P2 P3
  grind
theorem collect_six (d s : Int) (a b c e : Nat) :
  num d s a b c e = weight d e * sum6 (fun i => la d i * P0 d i a b c) +
    s * (weight d e * sum6 (fun i => la d i * P1 d i a b c)
      + d * last e * sum6 (fun i => be d i * P0 d i a b c)) + s^2 * rem d s a b c e := by
  simp only [num,sum6,per_term,rem]
  grind

theorem arc_polynomial (d s : Int) (a b c e : Fin 3) :
  num d s a.val b.val c.val e.val = s*d*(1+d^3)*X d a.val b.val c.val e.val +
    s^2 * rem d s a.val b.val c.val e.val := by
  obtain ⟨h0,h1,h2,h3⟩ := all_coefficients d a b c
  rw [collect_six,h0,h1,h2]
  have cf : ∀ j : Fin 3, j=0 ∨ j=1 ∨ j=2 := by decide
  rcases cf e with rfl|rfl|rfl <;> simp [weight,last] <;> grind

def time (d : Int) := d^3*(1+d^3)
def finalLift (d : Int) (a b c e : Nat) :=
 liftB (27*a+9*b+3*c+e) + rem d (time d) a b c e

/-- Scalar-cleared actual six-product grid identity. The six terms in num
   have explicitly separable integer factors. For d ≥ 2, the multiplier is
   nonzero, so division in Q or C gives an ordinary CP decomposition. -/
theorem specialized_grid (d : Int) (a b c e : Fin 3) :
    num d (time d) a.val b.val c.val e.val = time d*d*(1+d^3)*
    (d*target a.val b.val c.val e.val + residual (27*a.val+9*b.val+3*c.val+e.val) +
      d^2*finalLift d a.val b.val c.val e.val) := by
  rw [arc_polynomial]
  unfold X finalLift time
  grind

#print axioms per_term
#print axioms collect_six
#print axioms arc_polynomial
#print axioms specialized_grid
end OA11Universal

namespace OA11Universal
open Lean.Grind
structure IntMap (K : Type) [CommRing K] where
  f : Int → K
  mapAdd : ∀ x y, f (x+y) = f x + f y
  mapMul : ∀ x y, f (x*y) = f x * f y

def six {K : Type} [CommRing K] (f : Fin 6 → K) : K :=
  f 0 + f 1 + f 2 + f 3 + f 4 + f 5

def g {K : Type} [CommRing K] (φ : IntMap K) (alpha v : K) (d : Int)
    (i : Fin 6) (k : Fin 4) (x : Fin 3) : K :=
  if k.val < 3 then φ.f (baseF d i.val k.val x.val + time d * dirF d i.val k.val x.val)
  else (alpha*v)*φ.f (la d i.val * weight d x.val + d*time d*be d i.val*last x.val)

theorem term_eval {K : Type} [CommRing K] (φ : IntMap K) (alpha v : K) (d : Int)
    (i : Fin 6) (a b c e : Fin 3) :
  g φ alpha v d i 0 a * g φ alpha v d i 1 b * g φ alpha v d i 2 c * g φ alpha v d i 3 e =
  (alpha*v)*φ.f (pure3 d (time d) i.val a.val b.val c.val *
    (la d i.val * weight d e.val + d*time d*be d i.val*last e.val)) := by
  simp [g,pure3,φ.mapMul]
  grind

def Z (d : Int) (a b c e : Fin 3) : Int :=
  d*target a.val b.val c.val e.val + residual (27*a.val+9*b.val+3*c.val+e.val) +
  d^2*finalLift d a.val b.val c.val e.val

/-- If the scalar-clearing coefficient is invertible, the normalized integral grid
    has an ordinary six-product CP representation in the coefficient field.
    Choose alpha = 1/d for the original normalization. -/
theorem six_actual {K : Type} [CommRing K] (φ : IntMap K) (alpha v : K) (d : Int)
    (unit : φ.f (time d*d*(1+d^3))*v=1) :
    ∃ f : Fin 6 → Fin 4 → Fin 3 → K, ∀ a b c e : Fin 3,
      alpha*φ.f (Z d a b c e) = six (fun i =>
        f i 0 a * f i 1 b * f i 2 c * f i 3 e) := by
  refine ⟨g φ alpha v d, ?_⟩
  intro a b c e
  symm
  calc
    _ = (alpha*v)*φ.f (num d (time d) a.val b.val c.val e.val) := by
      simp only [six,term_eval,num,sum6,φ.mapAdd]
      grind
    _ = _ := by
      rw [specialized_grid,φ.mapMul]
      unfold Z
      grind

theorem scalar_pos {d : Int} (hd : 2 ≤ d) : 0 < time d*d*(1+d^3) := by
  have h : 0 < d := by omega
  have hh := Int.pow_pos (m:=3) h
  have hn : 0 < 1+d^3 := by omega
  exact Int.mul_pos (Int.mul_pos (Int.mul_pos hh hn) h) hn

theorem rational_normalized (d : Int) (hd : 2 ≤ d) :
    ∃ f : Fin 6 → Fin 4 → Fin 3 → Rat, ∀ a b c e : Fin 3,
      (1/(d:Rat))*(Z d a b c e : Rat) = six (fun i =>
        f i 0 a * f i 1 b * f i 2 c * f i 3 e) := by
  let φ : IntMap Rat := ⟨(fun n => (n : Rat)), Rat.intCast_add, Rat.intCast_mul⟩
  let C : Int := time d*d*(1+d^3)
  have hn : (↑C : Rat) ≠ 0 := by
    intro h
    have he : (↑C : Rat) = ((0:Int):Rat) := by simpa using h
    have hc := Rat.intCast_inj.mp he
    have hp : 0 < C := scalar_pos hd
    omega
  apply six_actual φ (1/(d:Rat)) (1/(C:Rat)) d
  change (↑C : Rat)*(1/(↑C:Rat))=1
  have h := Rat.div_mul_cancel (a:=(1:Rat)) hn
  grind

#print axioms six_actual
#print axioms rational_normalized
end OA11Universal

namespace OA11Universal
open Lean.Grind

theorem scaled_sum (t : Rat) (l : List Nat) :
  (l.map (fun n => (t*(residual n:Rat))*(t*(residual n:Rat)))).sum =
  t^2*(((l.map (fun n => residual n*residual n)).sum : Int):Rat) := by
  induction l with
  | nil =>
    simp only [List.map_nil,List.sum_nil,Rat.intCast_ofNat]
    grind
  | cons a ls ih =>
    simp only [List.map_cons,List.sum_cons,ih,Rat.intCast_add,Rat.intCast_mul]
    grind

/-- In one statement: one integer grid, one common integer lift, the normalized
    six-term *ordinary* rational CP witness, and exact squared error energy 4. -/
theorem matched_cost_four_upper (d : Int) (hd : 2 ≤ d) :
    ∃ (A : Fin 3 → Fin 3 → Fin 3 → Fin 3 → Rat)
      (f : Fin 6 → Fin 4 → Fin 3 → Rat)
      (L : Fin 3 → Fin 3 → Fin 3 → Fin 3 → Int) (E : Nat → Rat),
      (∀ a b c e : Fin 3, A a b c e = six (fun i =>
          f i 0 a * f i 1 b * f i 2 c * f i 3 e)) ∧
      (∀ a b c e : Fin 3, (d:Rat)*A a b c e = (Z d a b c e:Rat) ∧
        A a b c e = (target a.val b.val c.val e.val:Rat) + (d:Rat)*(L a b c e:Rat) +
          E (27*a.val+9*b.val+3*c.val+e.val)) ∧
      (d:Rat)^2 * ((List.range 81).map (fun n=> E n * E n)).sum = 4 := by
  let t : Rat := 1/(d:Rat)
  have hn : (d:Rat) ≠ 0 := by
    intro hh
    have he : (↑d : Rat) = ((0:Int):Rat) := by simpa using hh
    have hz := Rat.intCast_inj.mp he
    omega
  have inv : t*(d:Rat)=1 := Rat.div_mul_cancel hn
  obtain ⟨f,h⟩ := rational_normalized d hd
  refine ⟨fun a b c e=>t*(Z d a b c e:Rat),f,
    fun a b c e=>finalLift d a.val b.val c.val e.val,
    fun n=>t*(residual n:Rat),h,?_,?_⟩
  · intro a b c e
    constructor
    · grind
    · simp only [Z,Rat.intCast_add,Rat.intCast_mul,Rat.intCast_pow]
      grind
  · rw [scaled_sum,energy_four]
    simp only [Rat.intCast_ofNat]
    grind

#print axioms matched_cost_four_upper
end OA11Universal

namespace OA11Universal
def row6 (i : Fin 6) : Nat := [0,1,2,3,4,7][i.val]!
def col6 (j : Fin 6) : Nat := [0,3,8,5,6,2][j.val]!
def acell (i j : Fin 6) := 9*row6 i+col6 j
theorem flags : ∀ (i j : Fin 6), j ≤ i →
  (target (row6 i/3) (row6 i%3) (col6 j/3) (col6 j%3) =
    if i=j ∧ i≠1 then 1 else 0) ∧
  residual (27*(row6 i/3)+9*(row6 i%3)+3*(col6 j/3)+col6 j%3) = 0 ∧
  (liftB (27*(row6 i/3)+9*(row6 i%3)+3*(col6 j/3)+col6 j%3) =
    if i=j ∧ i=1 then 1 else 0) := by decide

/-- A selected AB|CD submatrix of the unspecialized exceptional tensor, all d. -/
theorem triangular_minor (d : Int) (i j : Fin 6) (h : j ≤ i) :
  X d (row6 i/3) (row6 i%3) (col6 j/3) (col6 j%3) =
    if i=j then (if i=1 then d^2 else d) else 0 := by
  obtain ⟨h1,h2,h3⟩ := flags i j h
  simp only [X,h1,h2,h3]
  by_cases hij : i=j <;> by_cases hi : i=1 <;> simp [hij,hi] <;> grind

theorem diagonal_product (d : Int) :
  d * d^2 * d * d * d * d = d^7 := by grind

#print axioms triangular_minor
#print axioms diagonal_product
end OA11Universal

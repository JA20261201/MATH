import Std
/- Exact small-alphabet certificates over the integers. No Mathlib, no native_decide.
The last statements certify data for the usual flattening lower and length-12 CP
upper arguments, not an abstract rank theorem, not the arbitrary-field classification. -/
namespace Cycle18EvenOA

/-- A scalar parametrized line cannot contain nonzero vectors on both axes.
The supplied laws are valid in any field; no characteristic restriction is used here. -/
theorem lineCannotContainBothAxes {K : Type} [Zero K] [Mul K]
    (mulZero : ∀ a : K, a * 0 = 0) (zeroMul : ∀ a : K, 0 * a = 0)
    (noZD : ∀ a b : K, a * b = 0 → a = 0 ∨ b = 0)
    (wx wy h v : K) (hh : h ≠ 0) (hv : v ≠ 0)
    (horizontal : ∃ r : K, r * wx = h ∧ r * wy = 0)
    (vertical : ∃ s : K, s * wx = 0 ∧ s * wy = v) : False := by
  obtain ⟨r, hrx, hry⟩ := horizontal
  obtain ⟨s, _, hsy⟩ := vertical
  rcases noZD r wy hry with hr | hy
  · exact hh (hrx.symm.trans (hr ▸ zeroMul wx))
  · exact hv (hsy.symm.trans (hy ▸ mulZero s))

abbrev F4 := Fin 4
private def plus (a b : F4) : F4 := ⟨(a.val ^^^ b.val) % 4, Nat.mod_lt _ (by decide)⟩
/-- Multiplication by λ modulo λ²+λ+1 with 0,1,λ,λ+1 encoded 0,1,2,3. -/
private def lam (a : F4) : F4 := if a=0 then 0 else if a=1 then 2 else if a=2 then 3 else 1
private def delta (a b : F4) : Int := if a=b then 1 else 0
private def firstPair (a : F4) : Int := if a.val<2 then 1 else 0
private def chi (h a : F4) : Int :=
  if (((h.val &&& a.val) % 2 + (h.val &&& a.val) / 2) % 2) = 0 then 1 else -1
private def cWord (a b : F4) := plus a b
private def dWord (a b : F4) := plus a (lam b)

def target (a b c d : F4) : Int := delta c (cWord a b) * delta d (dWord a b)
def X (a b c d : F4) : Int := delta c (cWord a b) *
  (if (dWord a b).val<2 then firstPair d else 2 * delta d (dWord a b))

structure RankOne where
  A : F4 → Int
  B : F4 → Int
  C : F4 → Int
  D : F4 → Int

private def value (f : RankOne) (a b c d : F4) : Int :=
  f.A a * f.B b * f.C c * f.D d
def factors : List RankOne := ((List.finRange 4).map fun h =>
  ⟨chi h,chi h,chi h,firstPair⟩) ++ ((List.finRange 4).flatMap fun a =>
      ((List.finRange 4).filter fun b => (dWord a b).val≥2).map fun b =>
      ⟨fun i => delta i a, fun i => delta i b, fun i => delta i (cWord a b),
        fun d => 4*(2*delta d (dWord a b)-firstPair d)⟩)
theorem twelveProductTerms : factors.length = 12 := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 3000000 in
theorem scaledDecomposition :
    ∀ a b c d : F4, ((factors.map (fun f => value f a b c d)).sum) = 4*X a b c d := by decide

private def coords : List (F4 × F4 × F4 × F4) := (List.finRange 4).flatMap fun a =>
  (List.finRange 4).flatMap fun b => (List.finRange 4).flatMap fun c =>
  (List.finRange 4).map fun d => (a,b,c,d)
def energy : Int := (coords.map fun (a,b,c,d) => (X a b c d - 2*target a b c d)^2).sum
set_option maxRecDepth 100000 in
theorem energySixteen : energy = 16 := by decide
theorem notCoordinate : target 0 0 0 1 = 0 ∧ X 0 0 0 1 = 1 := by decide

def retained (a b : F4) : Prop := dWord a b ≠ 1
instance (a b : F4) : Decidable (retained a b) := inferInstanceAs (Decidable (dWord a b ≠ 1))
def rows : List (F4 × F4) := (List.finRange 4).flatMap fun a =>
  ((List.finRange 4).filter fun b => decide (retained a b)).map fun b => (a,b)
theorem twelveRows : rows.length = 12 ∧ rows.Nodup := by decide
def cols : List (F4 × F4) := rows.map fun (a,b) => (cWord a b,dWord a b)
theorem twelveCols : cols.length = 12 ∧ cols.Nodup := by decide
set_option maxRecDepth 100000 in
theorem diagonalMinor : ∀ a b i j : F4, retained a b → retained i j →
  X a b (cWord i j) (dWord i j) =
     (if a=i ∧ b=j then (if (dWord a b).val < 2 then 1 else 2) else 0) := by decide

#print axioms lineCannotContainBothAxes
#print axioms twelveProductTerms
#print axioms scaledDecomposition
#print axioms energySixteen
#print axioms notCoordinate
#print axioms twelveRows
#print axioms twelveCols
#print axioms diagonalMinor
end Cycle18EvenOA

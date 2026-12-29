import Std

/-! Exact local certificates for the weighted 2 × 3 × 3 × 3 pencil.
The finite checks use kernel reduction, not native_decide. The geometric
incidence argument, diagonal normalization and actual tensor-rank statements
are not formalized in this module. -/
namespace Cycle20.WeightedIdentities

/-- Around an oriented triangle the product of its three ratios fixes its
initial coordinate. No commutativity or division is required. -/
theorem triangleHolonomy {K : Type} [Mul K]
    (assoc : ∀ a b c : K, (a*b)*c = a*(b*c))
    (p q r x y z : K) (hxy : y=p*x) (hyz : z=q*y) (hzx : x=r*z) :
    x = ((r*q)*p)*x := by
  calc
    x = r*z := hzx
    _ = r*(q*y) := congrArg (fun v => r*v) hyz
    _ = r*(q*(p*x)) := congrArg (fun v => r*(q*v)) hxy
    _ = ((r*q)*p)*x := by rw [assoc (r*q) p x, assoc r q (p*x)]

/-- In a field, nonidentity monodromy (product different from one) kills
all three coordinates; only the laws explicitly displayed are used. -/
theorem triangleKilled {K : Type} [Mul K] [OfNat K 0] [OfNat K 1]
    (assoc : ∀ a b c : K, (a*b)*c = a*(b*c))
    (unit : ∀ a : K, 1*a=a) (zeroR : ∀ a : K, a*0=0)
    (cancelR : ∀ a b t : K, t≠0 → a*t=b*t → a=b)
    (p q r x y z : K) (hxy : y=p*x) (hyz : z=q*y) (hzx : x=r*z)
    (hne : (r*q)*p ≠ 1) : x=0 ∧ y=0 ∧ z=0 := by
  have hol := triangleHolonomy assoc p q r x y z hxy hyz hzx
  have hx : x=0 := by
    by_cases h : x=0
    · exact h
    · exact False.elim (hne (cancelR _ _ x h (hol.symm.trans (unit x).symm)))
  have hy : y=0 := hxy.trans (hx ▸ zeroR p)
  exact ⟨hx,hy,hyz.trans (hy ▸ zeroR q)⟩

private def enc (i j k : Nat) : Nat := (3*i+j)*3+k
private def nxt (i : Nat) := (i+1)%3
private def pr (p q : Nat × Nat) : Bool :=
  p.1 < q.1 || (p.1 == q.1 && p.2 ≤ q.2)

/-- Direct coordinates of the three oriented pair-swap constraints
using cyclic slot orders (i,j), (j,k), (k,i). -/
private def raw : List (Nat × Nat) := (List.range 3).flatMap fun a =>
  (List.range 3).flatMap fun h =>
    let b := nxt a
    [(enc a b h, enc b a h),(enc h a b, enc h b a),(enc b h a, enc a h b)]
private def even : List Nat := (List.range 3).map (fun a => enc a (nxt a) (nxt (nxt a)))
private def odd : List Nat := (List.range 3).map (fun a => enc a (nxt (nxt a)) (nxt a))
private def singleton : List Nat := (List.range 3).map (fun a => enc a a a)
private def triangles : List (Nat × Nat × Nat) := (List.range 3).flatMap fun a =>
  let b := nxt a
  [(enc a a b,enc a b a,enc b a a), (enc a b b,enc b a b,enc b b a)]
private def atlasEdges : List (Nat × Nat) :=
  (even.flatMap (fun a => odd.map (fun b => (a,b)))) ++
    triangles.flatMap (fun (x,y,z) => [(x,y),(y,z),(z,x)])

private def insertOrdered {α : Type} (le : α → α → Bool) (x : α) : List α → List α
  | [] => [x]
  | y::ys => if le x y then x::y::ys else y::insertOrdered le x ys
private def sorted {α : Type} (le : α → α → Bool) (xs : List α) : List α :=
  xs.foldr (insertOrdered le) []

/-- Exact equality as directed edge multisets, not merely as undirected graphs. -/
theorem orientedEdges : sorted pr raw = sorted pr atlasEdges := by decide
/-- The diagonal isolates, K3,3 and six triangles partition all 27 cells. -/
theorem vertexPartition :
    sorted (fun a b => a ≤ b) (singleton ++ even ++ odd ++ triangles.flatMap (fun (x,y,z) => [x,y,z])) = List.range 27 := by decide

/-- Z[ω] represented by pairs (a,b) for a+bω, with ω² = -1-ω. -/
abbrev Eis := Int × Int
private def addE (z w : Eis) : Eis := (z.1+w.1,z.2+w.2)
private def mulE (z w : Eis) : Eis :=
  (z.1*w.1-z.2*w.2,z.1*w.2+z.2*w.1-z.2*w.2)
private def phase (s : Nat) : Eis :=
  if s%3=0 then (1,0) else if s%3=1 then (0,1) else (-1,-1)
abbrev Ix := Fin 3
private def charSum (i j k : Ix) : Eis :=
  let term (t : Nat) := mulE (mulE (phase (t*i.val)) (phase (t*j.val))) (phase (t*k.val))
  addE (addE (term 0) (term 1)) (term 2)
/-- All coordinates of the 3-character cyclic Fourier projector. -/
theorem fourierProjector : ∀ i j k : Ix,
    charSum i j k = if (i.val+j.val+k.val)%3=0 then (3,0) else (0,0) := by decide

abbrev Deg := Fin 4
private def mono (m : Deg) (n : Nat) (z : Eis) : Eis := if m.val=n then z else (0,0)
private def nzero (i : Ix) : Nat := if i=0 then 1 else 0
private def fourierCubeCoef (i j k : Ix) (m : Deg) : Eis :=
  mono m (nzero i+nzero j+nzero k) (charSum i j k)
private def correction (i j k : Ix) (m : Deg) : Eis :=
  if i=0 ∧ j=0 ∧ k=0 then addE (mono m 0 (3,0)) (mono m 3 (-3,0)) else (0,0)
private def symmetricCoef (i j k : Ix) (m : Deg) : Eis :=
  if i=j ∧ j=k then mono m 0 (3,0)
  else if i≠j ∧ j≠k ∧ k≠i then mono m 1 (3,0) else (0,0)

/-- Identity in Z[ω][x,u], checked coefficient by coefficient:
Σ_t(x e₀+uω^t e₁+uω^(2t)e₂)^⊗3 + 3(u³-x³)e₀^⊗3
= 3 u³ D + 3 x u² (E+O). m selects x^m u^(3-m). -/
theorem symmetricFourTerm : ∀ (i j k : Ix) (m : Deg),
    addE (fourierCubeCoef i j k m) (correction i j k m) = symmetricCoef i j k m := by decide

#print axioms triangleHolonomy
#print axioms triangleKilled
#print axioms orientedEdges
#print axioms vertexPartition
#print axioms fourierProjector
#print axioms symmetricFourTerm
end Cycle20.WeightedIdentities

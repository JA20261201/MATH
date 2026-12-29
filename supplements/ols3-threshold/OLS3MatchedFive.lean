import Std

/-! Finite integer coefficient certificates for the matched OLS3 five-term
construction. Vectors with entries 2 or -2 encode t or -t. No external
oracle, code generation trust, or `native_decide` is used. -/
namespace OLS3MatchedFive
set_option maxRecDepth 200000
set_option maxHeartbeats 0

structure Term where
  w : Int
  va : List Int
  vb : List Int
  vc : List Int
  vd : List Int

def terms : List Term :=
  [⟨-1,[1,2,-1],[1,2,1],[0,1,2],[2,-1,0]⟩,
   ⟨1,[1,-2,1],[1,2,-1],[0,1,2],[-2,-1,0]⟩,
   ⟨2,[1,2,0],[0,-2,1],[1,0,0],[0,0,1]⟩,
   ⟨2,[0,0,1],[1,2,0],[1,1,2],[2,1,1]⟩,
   ⟨2,[1,0,-1],[1,2,0],[1,1,0],[2,0,1]⟩]

def entries (t : Term) (p : Nat) : List Int :=
  [t.va.getD (p/27) 0,t.vb.getD (p/9%3) 0,t.vc.getD (p/3%3) 0,t.vd.getD (p%3) 0]

def target (p : Nat) : Int :=
  let a := p/27
  let b := p/9%3
  if p/3%3 == (a+b)%3 && p%3 == (a+2*b)%3 then 1 else 0

def baseCell (p : Nat) : Int := if [2,5,20,22,55].contains p then 1 else 0
def miss (p : Nat) : Int := if p == 42 then 1 else 0
def quadratic (p : Nat) : Int :=
  if [9,34,40,60,71,78].contains p then 1 else
  if [6,38,48].contains p then -1 else 0
def cubic (p : Nat) : Int :=
  if [43,69].contains p then 1 else if [15,51].contains p then -1 else 0

def matchR (p : Nat) := baseCell p - 2*miss p
def matchB (p : Nat) := quadratic p + 2*cubic p
def rawAtTwo (p : Nat) := (terms.map fun t => t.w * (entries t p).prod).sum

def coeff (x : Int) : Int := if x == 2 then 1 else if x == -2 then -1 else x
def degree (x : Int) : Nat := if x.natAbs == 2 then 1 else 0
def coeffTerm (t : Term) (p k : Nat) : Int :=
  let es := entries t p
  if (es.map degree).sum == k then t.w * (es.map coeff).prod else 0
def expected (p k : Nat) : Int :=
  match k with
  | 0 => baseCell p
  | 1 => target p - miss p
  | 2 => quadratic p
  | 3 => cubic p
  | _ => 0

theorem five_terms : terms.length = 5 := by decide
theorem full_witness (p : Fin 81) :
    rawAtTwo p = 2 * (matchR p + 2*target p + 4*matchB p) :=
  (by decide : ∀ i : Fin 81, rawAtTwo i = 2 * (matchR i + 2*target i + 4*matchB i)) p
theorem full_energy : ((List.range 81).map fun p => (matchR p)^2).sum = 9 := by decide
theorem removed_cell : target 42 = 1 := by decide
theorem puncture_energy : ((List.range 81).map fun p => (baseCell p)^2).sum = 5 := by decide
theorem lift_bound (p : Fin 81) : (matchB p).natAbs ≤ 2 :=
  (by decide : ∀ i : Fin 81, (matchB i).natAbs ≤ 2) p
theorem polynomial_coefficients (p : Fin 81) (k : Fin 5) :
    (terms.map fun t => coeffTerm t p k).sum = 2 * expected p k :=
  (by decide : ∀ i : Fin 81, ∀ j : Fin 5,
    (terms.map fun t => coeffTerm t i j).sum = 2 * expected i j) p k

#print axioms five_terms
#print axioms full_witness
#print axioms full_energy
#print axioms removed_cell
#print axioms puncture_energy
#print axioms lift_bound
#print axioms polynomial_coefficients
end OLS3MatchedFive

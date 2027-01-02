import Std

/-!
Removal of a compatible off-diagonal term over a commutative ring of
characteristic two.  The alphabet I indexes coordinates.  A word denotes
a monomial, and a list of weighted words denotes a polynomial presentation.
We allow coefficients in R; coefficients originally in a subring can
first be sent to R.  The response on words must respect commutativity and
multiplication by a letter, starting at the indicated degree threshold.

The graded splitting, the cohomological origin of the response, and
unimodularity of the test coordinates are inputs, not conclusions.
-/

namespace Shear

class Ring2 (R : Type) extends Add R, Mul R, Zero R, OfNat R 1 where
  aa : ∀ x y z : R, (x + y) + z = x + (y + z)
  ac : ∀ x y : R, x + y = y + x
  az : ∀ x : R, x + 0 = x
  cancel : ∀ x : R, x + x = 0
  ma : ∀ x y z : R, (x * y) * z = x * (y * z)
  mc : ∀ x y : R, x * y = y * x
  mu : ∀ x : R, x * 1 = x
  mz : ∀ x : R, x * 0 = 0
  dist : ∀ x y z : R, x * (y + z) = x*y + x*z

open Ring2

variable {R I X B : Type} [Ring2 R]

theorem leftUnit (x : R) : 1*x = x := (mc _ _).trans (mu x)
theorem leftZero (x : R) : 0*x = 0 := (mc _ _).trans (mz x)

theorem shuffle (a b c d : R) :
    (a+b)+(c+d) = (a+c)+(b+d) := by
  rw [aa, ← aa b, ac b c, aa c, aa a]

theorem commute (a b c : R) : a*(b*c) = b*(a*c) := by
  rw [← ma, mc a b, ma]

def sq (x : R) := x*x
def fourth (x : R) := sq (sq x)

theorem sqAdd (x y : R) : sq (x+y) = sq x + sq y := by
  unfold sq
  rw [dist, mc (x+y) x, mc (x+y) y, dist, dist, mc y x]
  rw [aa, ← aa (x*y), cancel, ac 0, az]

theorem sqMul (x y : R) : sq (x*y) = sq x * sq y := by
  unfold sq
  rw [ma, commute y x, ← ma]

theorem fourthAdd (x y : R) : fourth (x+y) = fourth x + fourth y := by
  unfold fourth
  rw [sqAdd, sqAdd]

theorem fourthMul (x y : R) : fourth (x*y) = fourth x * fourth y := by
  unfold fourth
  rw [sqMul, sqMul]

def weight (f : X → R) : List (R × X) → R
  | [] => 0
  | (b,x)::xs => b * f x + weight f xs

def ev (a : I → R) : List I → R
  | [] => 1
  | i::p => a i * ev a p

def allowed (n : Nat) (ps : List (R × List I)) :=
  ∀ t ∈ ps, n ≤ t.2.length

structure Response (n : Nat) (a : I → R) (L : List I → R) : Prop where
  step : ∀ (i : I) (p : List I), n ≤ p.length → L (i::p) = a i * L p
  rotate : ∀ (p q : List I), n ≤ p.length → n ≤ q.length → L (p++q) = L (q++p)

variable {n : Nat} {a : I → R} {L : List I → R}

theorem prefixAction (h : Response n a L) (p q : List I) (hq : n ≤ q.length) :
    L (p++q) = ev a p * L q := by
  induction p with
  | nil => simp only [List.nil_append, ev, leftUnit]
  | cons i p ih =>
    rw [List.cons_append, h.step, ih, ev, ma]
    simp only [List.length_append]
    omega

theorem exchange (h : Response n a L) (p q : List I)
    (hp : n ≤ p.length) (hq : n ≤ q.length) :
    ev a p * L q = ev a q * L p := by
  rw [← prefixAction h p q hq, h.rotate p q hp hq, prefixAction h q p hp]

theorem weightSwap (h : Response n a L) (ws : List (R × List I))
    (hw : allowed n ws) (p : List I) (hp : n ≤ p.length) :
    weight (ev a) ws * L p = weight L ws * ev a p := by
  induction ws with
  | nil => simp only [weight, leftZero]
  | cons w ws ih =>
    obtain ⟨b,q⟩ := w
    have hwq := hw (b,q) (List.mem_cons_self ..)
    have htail : allowed n ws := fun t ht => hw t (List.mem_cons_of_mem _ ht)
    rw [weight, weight, mc _ (L p), dist, mc _ (ev a p), dist]
    rw [commute (L p) b, commute (ev a p) b, mc (L p) (ev a q),
      exchange h q p hwq hp, mc (L p) (weight (ev a) ws), ih htail,
      mc (weight L ws)]

/-- A finite witness to the unit ideal gives the same coefficient in all degrees. -/
theorem factorWord (h : Response n a L) (ws : List (R × List I))
    (hw : allowed n ws) (hu : weight (ev a) ws = 1)
    (p : List I) (hp : n ≤ p.length) :
    L p = weight L ws * ev a p := by
  have h' := weightSwap h ws hw p hp
  rwa [hu, leftUnit] at h'

theorem extendWeight (c : R) (hf : ∀ p : List I, n ≤ p.length → L p = c * ev a p)
    (ps : List (R × List I)) (hp : allowed n ps) :
    weight L ps = c * weight (ev a) ps := by
  induction ps with
  | nil => simp only [weight, mz]
  | cons w ws ih =>
    obtain ⟨b,p⟩ := w
    have hhead := hp (b,p) (List.mem_cons_self ..)
    have ht : allowed n ws := fun t hm => hp t (List.mem_cons_of_mem _ hm)
    rw [weight, weight, hf p hhead, ih ht, commute b c, dist]

def raise4 (us : List (R × I)) : List (R × List I) :=
  us.map fun e => (fourth e.1, [e.2, e.2, e.2, e.2])

theorem raisedDegree (us : List (R × I)) : allowed 4 (raise4 us) := by
  intro t ht
  obtain ⟨e, _, rfl⟩ := List.mem_map.mp ht
  simp

theorem raisedValue (a : I → R) (us : List (R × I)) :
    weight (ev a) (raise4 us) = fourth (weight a us) := by
  induction us with
  | nil => simp [raise4, weight, fourth, sq, mz]
  | cons u us ih =>
    obtain ⟨b,i⟩ := u
    change weight (ev a) ((fourth b, [i,i,i,i])::raise4 us) = _
    rw [weight, weight, fourthAdd, fourthMul, ih]
    simp only [ev, fourth, sq, mu, ma]

theorem raisedUnit (us : List (R × I)) (h : weight a us = 1) :
    weight (ev a) (raise4 us) = 1 := by
  rw [raisedValue, h]
  simp only [fourth, sq, mu]

theorem factor (h : Response 4 a L) (us : List (R × I)) (hu : weight a us = 1)
    (ps : List (R × List I)) (hp : allowed 4 ps) :
    weight L ps = weight L (raise4 us) * weight (ev a) ps :=
  extendWeight _ (factorWord h _ (raisedDegree us) (raisedUnit us hu)) ps hp

theorem uniqueCoeff (h : Response 4 a L) (us : List (R × I)) (hu : weight a us = 1)
    (vs : List (R × I)) (hv : weight a vs = 1) :
    weight L (raise4 us) = weight L (raise4 vs) := by
  rw [factor h vs hv _ (raisedDegree us), raisedUnit us hu, mu]

/-! The correcting matrix works for every positive degree, and hence for
any collection of homogeneous rows, with coefficients shared as desired. -/

def plus (v w : R × R) := (v.1+w.1, v.2+w.2)
def scale (r : R) (v : R × R) := (r*v.1, r*v.2)
def fix (c : R) (v : R × R) := (v.1+c*v.2, v.2)

theorem involution (c : R) (v : R × R) : fix c (fix c v) = v := by
  simp only [fix, aa, cancel, az]

theorem fixZero (c : R) : fix c (0,0) = (0,0) := by
  simp only [fix, mz, az]

theorem fixAdd (c : R) (v w : R × R) :
    fix c (plus v w) = plus (fix c v) (fix c w) := by
  simp only [fix, plus, dist, shuffle v.1 w.1]

theorem fixScale (c r : R) (v : R × R) :
    fix c (scale r v) = scale r (fix c v) := by
  simp only [fix, scale, dist, commute c r]

theorem fixInj (c : R) (v w : R × R) : fix c v = fix c w ↔ v = w := by
  constructor
  · intro he
    have e := congrArg (fix c) he
    rwa [involution, involution] at e
  · intro he
    rw [he]

def raw (a : I → R) (L : List I → R) (f : R) (ps : List (R × List I)) : R × R :=
  (f + weight L ps, weight (ev a) ps)

theorem diagonal (h : Response 4 a L) (us : List (R × I)) (hu : weight a us = 1)
    (f : R) (ps : List (R × List I)) (hp : allowed 4 ps) :
    fix (weight L (raise4 us)) (raw a L f ps) = (f, weight (ev a) ps) := by
  unfold raw fix
  simp only [factor h us hu ps hp, aa, cancel, az]

/-- Use the same coefficients from B for the images before and after correction.
In particular the map from B need not be onto; it may be a diagonal embedding. -/
def combine (ι : B → R) (v : X → R × R) : List (B × X) → R × R
  | [] => (0,0)
  | (b,x)::ys => plus (scale (ι b) (v x)) (combine ι v ys)

def span (ι : B → R) (v : X → R × R) (u : R × R) : Prop :=
  ∃ l, combine ι v l = u

theorem fixSum (c : R) (ι : B → R) (v w : X → R × R)
    (h : ∀ x, fix c (v x) = w x) (l : List (B × X)) :
    fix c (combine ι v l) = combine ι w l := by
  induction l with
  | nil => exact fixZero c
  | cons t l ih =>
    obtain ⟨b,x⟩ := t
    rw [combine, combine, fixAdd, fixScale, h, ih]

theorem sameRelations (c : R) (ι : B → R) (v w : X → R × R)
    (h : ∀ x, fix c (v x) = w x) (l : List (B × X)) (u : R × R) :
    combine ι v l = u ↔ combine ι w l = fix c u := by
  rw [← fixInj c (combine ι v l) u, fixSum c ι v w h]

theorem sameSpan (c : R) (ι : B → R) (v w : X → R × R)
    (h : ∀ x, fix c (v x) = w x) (u : R × R) :
    span ι v u ↔ span ι w (fix c u) :=
  exists_congr fun l => sameRelations c ι v w h l u

theorem shared (h : Response 4 a L) (us : List (R × I)) (hu : weight a us = 1)
    (ι : B → R) (f : X → R) (p : X → List (R × List I))
    (hp : ∀ x, allowed 4 (p x)) (u : R × R) :
    span ι (fun x => raw a L (f x) (p x)) u ↔
      span ι (fun x => (f x, weight (ev a) (p x))) (fix (weight L (raise4 us)) u) :=
  sameSpan _ _ _ _ (fun x => diagonal h us hu _ _ (hp x)) u

theorem sharedZero (h : Response 4 a L) (us : List (R × I)) (hu : weight a us = 1)
    (ι : B → R) (f : X → R) (p : X → List (R × List I))
    (hp : ∀ x, allowed 4 (p x)) (l : List (B × X)) :
    combine ι (fun x => raw a L (f x) (p x)) l = (0,0) ↔
      combine ι (fun x => (f x, weight (ev a) (p x))) l = (0,0) := by
  rw [sameRelations (weight L (raise4 us)) ι _
    (fun x => (f x, weight (ev a) (p x))) (fun x => diagonal h us hu _ _ (hp x)), fixZero]

/-! Uniqueness on changing test coefficients. It suffices to agree on
the diagonalized degree-one images of x_i in the first summand and
x_i^4 in the shifted summand. This statement does not presume a choice
of inverses for the a_i, nor a flat map between the coefficient rings. -/

variable {T : Type} [Ring2 T]

structure Compatible (ι : R → T) (F : R × R → T × T) : Prop where
  zero : F (0,0) = (0,0)
  add : ∀ v w, F (plus v w) = plus (F v) (F w)
  smul : ∀ r v, F (scale r v) = scale (ι r) (F v)

variable {ι : R → T} {F G : R × R → T × T}

theorem onWeight (f : Compatible ι F) (g : Compatible ι G)
    (b : I → R) (v : R × R)
    (h : ∀ i, F (scale (b i) v) = G (scale (b i) v)) (us : List (R × I)) :
    F (scale (weight b us) v) = G (scale (weight b us) v) := by
  induction us with
  | nil => simp only [weight, scale, leftZero, f.zero, g.zero]
  | cons u us ih =>
    obtain ⟨r,i⟩ := u
    have he : scale (weight b ((r,i)::us)) v =
        plus (scale r (scale (b i) v)) (scale (weight b us) v) := by
      unfold scale plus
      simp only [weight]
      rw [mc (r * b i + weight b us) v.1, dist, mc v.1, mc v.1, ma,
          mc (r * b i + weight b us) v.2, dist, mc v.2, mc v.2, ma]
    rw [he, f.add, g.add, f.smul, g.smul, h i, ih]

theorem raisedLetters (a : I → R) (us : List (R × I)) :
    weight (fun i => fourth (a i)) (us.map fun u => (fourth u.1, u.2)) =
    fourth (weight a us) := by
  induction us with
  | nil => simp only [List.map_nil, weight, fourth, sq, mz]
  | cons u us ih =>
    obtain ⟨r,i⟩ := u
    simp only [List.map_cons, weight, ih, fourthAdd, fourthMul]

theorem forced (f : Compatible ι F) (g : Compatible ι G)
    (a : I → R) (us : List (R × I)) (hu : weight a us = 1)
    (left : ∀ i, F (a i,0) = G (a i,0))
    (right : ∀ i, F (0,fourth (a i)) = G (0,fourth (a i))) : F = G := by
  have hl := onWeight f g a (1,0)
    (fun i => by simp only [scale, mu, mz, left]) us
  have hr := onWeight f g (fun i => fourth (a i)) (0,1)
    (fun i => by simp only [scale, mu, mz, right]) (us.map fun u => (fourth u.1, u.2))
  rw [raisedLetters, hu] at hr
  rw [hu] at hl
  simp only [scale, fourth, sq, mu, mz] at hl hr
  funext v
  have he : v = plus (scale v.1 (1,0)) (scale v.2 (0,1)) := by
    simp only [plus, scale, mz, mu, az, ac (0:R)]
  exact (congrArg F he).trans (by
    rw [f.add, f.smul, f.smul, hl, hr, ← g.smul, ← g.smul, ← g.add, ← he])

end Shear

#print axioms Shear.leftUnit
#print axioms Shear.leftZero
#print axioms Shear.shuffle
#print axioms Shear.commute
#print axioms Shear.sqAdd
#print axioms Shear.sqMul
#print axioms Shear.fourthAdd
#print axioms Shear.fourthMul
#print axioms Shear.prefixAction
#print axioms Shear.exchange
#print axioms Shear.weightSwap
#print axioms Shear.factorWord
#print axioms Shear.extendWeight
#print axioms Shear.raisedDegree
#print axioms Shear.raisedValue
#print axioms Shear.raisedUnit
#print axioms Shear.factor
#print axioms Shear.uniqueCoeff
#print axioms Shear.involution
#print axioms Shear.fixZero
#print axioms Shear.fixAdd
#print axioms Shear.fixScale
#print axioms Shear.fixInj
#print axioms Shear.diagonal
#print axioms Shear.fixSum
#print axioms Shear.sameRelations
#print axioms Shear.sameSpan
#print axioms Shear.shared
#print axioms Shear.sharedZero
#print axioms Shear.onWeight
#print axioms Shear.raisedLetters
#print axioms Shear.forced

import Std

/- Arithmetic and finite-dimensional steps of the excess estimate.
   Span laws are abstract; independence is tested relative to a base.
   We do not formalize the DVR, the construction of its Smith bases,
   or the cohomological interpretation of their lengths. -/
namespace Price

variable {V : Type} {cl : List V → V → Prop}

structure SpanLaws (cl : List V → V → Prop) : Prop where
  mem : ∀ {x xs}, x ∈ xs → cl xs x
  trans : ∀ {x xs ys}, cl xs x → (∀ y ∈ xs, cl ys y) → cl ys x
  exchange : ∀ {x y xs}, cl (y :: xs) x → ¬ cl xs x → cl (x :: xs) y

def Indep (cl : List V → V → Prop) (base : List V) : List V → Prop
  | [] => True
  | x :: xs => ¬ cl base x ∧ Indep cl (x :: base) xs

theorem replaceOne (L : SpanLaws cl) {base supply : List V} {x : V}
    (used : cl (supply ++ base) x) (fresh : ¬ cl base x) :
    ∃ rest : List V, supply.length = rest.length + 1 ∧
      ∀ y ∈ supply ++ base, cl (rest ++ x :: base) y := by
  induction supply with
  | nil => exact (fresh used).elim
  | cons a s ih =>
    by_cases h : cl (s ++ base) x
    · obtain ⟨r,n,T⟩ := ih h
      refine ⟨a :: r, by simp [n], ?_⟩
      intro y hy
      rcases List.mem_cons.mp hy with rfl | hy'
      · exact L.mem (List.mem_cons_self ..)
      · exact L.trans (T y hy') (fun _ e => L.mem (List.mem_cons_of_mem _ e))
    · refine ⟨s, rfl, ?_⟩
      have inc : ∀ y ∈ s ++ base, y ∈ s ++ x :: base := by
        intro y hy
        simp only [List.mem_append, List.mem_cons] at *
        exact hy.imp_right Or.inr
      intro y hy
      rcases List.mem_cons.mp hy with rfl | hy'
      · apply L.trans (L.exchange used h)
        intro z hz
        rcases List.mem_cons.mp hz with rfl | hz'
        · exact L.mem (by simp)
        · exact L.mem (inc z hz')
      · exact L.mem (inc y hy')

theorem dimension (L : SpanLaws cl) {xs base supply : List V}
    (ind : Indep cl base xs) (gen : ∀ x ∈ xs, cl (supply ++ base) x) :
    xs.length ≤ supply.length := by
  induction xs generalizing base supply with
  | nil => simp
  | cons x xs ih =>
    obtain ⟨fresh,ind'⟩ := ind
    obtain ⟨r,n,T⟩ := replaceOne L (gen x (List.mem_cons_self ..)) fresh
    rw [List.length_cons, n]
    exact Nat.succ_le_succ (ih ind' (supply := r)
      (fun y hy => L.trans (gen y (List.mem_cons_of_mem _ hy)) T))

def shift (t : V → V) : Nat → V → V
  | 0, x => x
  | n+1, x => t (shift t n x)

theorem twice {t : V → V} {z : V} (sq : ∀ y, t (t y) = z)
    (n : Nat) (x : V) : shift t (n+2) x = z := sq _

def cols (t : V → V) : List V → List V
  | [] => []
  | y :: ys => y :: t y :: cols t ys

theorem colsLength (t : V → V) (ys : List V) : (cols t ys).length = 2*ys.length := by
  induction ys with
  | nil => rfl
  | cons y ys ih => simp [cols, ih, Nat.mul_succ]

/- A pair (d,v) stands for the valuation of a selected elementary
   divisor of D^(r-1), and K applied to its source vector mod t^2.
   The corresponding image under D is t^(s-d) v, s=q*r. -/
def selected (t : V → V) (s : Nat) (data : List (Nat × V)) : List V :=
  data.map (fun P => shift t (s-P.1) P.2)

theorem selectedSpan {t : V → V} {z : V} {common : List V}
    {s : Nat} {data : List (Nat × V)}
    (sq : ∀ y, t (t y) = z) (zero : cl common z)
    (live : ∀ P ∈ data, P.1 < s)
    (small : ∀ P ∈ data, cl common (t P.2)) :
    ∀ x ∈ cols t (selected t s data), cl common x := by
  induction data with
  | nil => simp [selected, cols]
  | cons P ps ih =>
    have d := live P (List.mem_cons_self ..)
    have k := small P (List.mem_cons_self ..)
    have tail := ih (fun Q h => live Q (List.mem_cons_of_mem _ h))
      (fun Q h => small Q (List.mem_cons_of_mem _ h))
    intro x hx
    change x ∈ shift t (s-P.1) P.2 :: t (shift t (s-P.1) P.2) ::
      cols t (selected t s ps) at hx
    generalize e : s - P.1 = n at hx
    cases n with
    | zero => omega
    | succ n =>
      rcases List.mem_cons.mp hx with rfl | hx'
      · cases n with
        | zero => exact k
        | succ n => rw [twice sq]; exact zero
      · rcases List.mem_cons.mp hx' with rfl | hx''
        · change cl common (shift t (n+2) P.2)
          rw [twice sq]
          exact zero
        · exact tail x hx''

theorem truncatedRank (L : SpanLaws cl) {t : V → V} {z : V}
    {common other basis : List V} {s h : Nat} {data : List (Nat × V)}
    (sq : ∀ y, t (t y) = z) (zero : cl common z)
    (live : ∀ P ∈ data, P.1 < s)
    (small : ∀ P ∈ data, cl common (t P.2))
    (cost : common.length ≤ h) (extra : other.length = h)
    (ind : Indep cl [] basis)
    (imD : ∀ x ∈ basis, cl (cols t (selected t s data) ++ cols t other) x) :
    basis.length ≤ 3*h := by
  have sub := selectedSpan sq zero live small
  have b : basis.length ≤ (common ++ cols t other).length := by
    apply dimension L ind
    rw [List.append_nil]
    intro x hx
    apply L.trans (imD x hx)
    intro y hy
    rcases List.mem_append.mp hy with e | e
    · exact L.trans (sub y e) (fun _ m => L.mem (List.mem_append.mpr (Or.inl m)))
    · exact L.mem (List.mem_append.mpr (Or.inr e))
  rw [List.length_append, colsLength, extra] at b
  omega

/- At precision q, D's Smith exponents may be capped at q:
   a zero diagonal entry contributes zero, as does any exponent ≥ q. -/
def mass (q : Nat) (smith : List Nat) : Nat :=
  (smith.map (fun d => q - d)).sum

theorem massGrowth (q : Nat) (smith : List Nat) :
    mass q smith ≤ (q-2)*smith.length + mass 2 smith := by
  induction smith with
  | nil => simp [mass]
  | cons d ds ih =>
    change q-d + mass q ds ≤ (q-2)*(ds.length+1) + (2-d + mass 2 ds)
    rw [Nat.mul_succ]
    omega

theorem poleBound (L : SpanLaws cl) {t : V → V} {z : V}
    {common other basis : List V} {s h : Nat} {data : List (Nat × V)}
    (sq : ∀ y, t (t y) = z) (zero : cl common z)
    (live : ∀ P ∈ data, P.1 < s)
    (small : ∀ P ∈ data, cl common (t P.2))
    (cost : common.length ≤ h) (extra : other.length = h)
    (ind : Indep cl [] basis)
    (imD : ∀ x ∈ basis, cl (cols t (selected t s data) ++ cols t other) x)
    (q : Nat) {smith : List Nat} (smithRank : basis.length = mass 2 smith) :
    mass q smith ≤ (q-2)*smith.length + 3*h := by
  have b := truncatedRank L sq zero live small cost extra ind imD
  rw [smithRank] at b
  exact Nat.le_trans (massGrowth q smith) (Nat.add_le_add_left b _)

theorem upperSum {s : Nat} {data : List (Nat × V)}
    (live : ∀ P ∈ data, P.1 < s) :
    (data.map Prod.fst).sum ≤ (s-1)*data.length := by
  induction data with
  | nil => simp
  | cons P ps ih =>
    have d := live P (List.mem_cons_self ..)
    have b := ih (fun Q h => live Q (List.mem_cons_of_mem _ h))
    rw [List.map_cons, List.sum_cons, List.length_cons, Nat.mul_succ]
    omega

variable {q r g h l H B : Nat}

theorem lowerFromMinor {data : List (Nat × V)}
    (hq : 2 ≤ q) (hr : 1 ≤ r) (hl : l = g+h)
    (number : data.length = g) (live : ∀ P ∈ data, P.1 < q*r)
    (minor : ((r-1)/l)*g + ((r-1)%l - h) + q*(r-1)*g ≤
      (data.map Prod.fst).sum + min g h * B) :
    r-1 ≤ (q-1)*g + ((r-1)/l + 1 + B)*h := by
  have up := upperSum live
  have eq : q*r-1 = q*(r-1) + (q-1) := by
    have e := Nat.mul_succ q (r-1)
    rw [show (r-1).succ = r by omega] at e
    omega
  rw [number, eq, Nat.add_mul] at up
  have mod := Nat.div_add_mod (r-1) l
  rw [Nat.mul_comm l, hl, Nat.mul_add, ← hl] at mod
  have loss := Nat.mul_le_mul_right B (Nat.min_le_right g h)
  rw [Nat.mul_comm h B] at loss
  rw [Nat.add_mul, Nat.add_mul, Nat.one_mul]
  omega

theorem eliminateQuotient (hg : 1 ≤ g) (hl : l = g+h)
    (rows : r ≤ q*l*(h+1))
    (bound : r-1 ≤ (q-1)*g + ((r-1)/l + 1 + B)*h)
    (hr : 1 ≤ r) :
    r-1 ≤ (q-1)*g + (q*(h+1) + B)*h := by
  rw [Nat.mul_assoc, Nat.mul_comm l, ← Nat.mul_assoc] at rows
  have b : (r-1)/l < q*(h+1) :=
    (Nat.div_lt_iff_lt_mul (show l > 0 by omega)).mpr (by omega)
  exact Nat.le_trans bound
    (Nat.add_le_add_left (Nat.mul_le_mul_right h (by omega)) _)

/- This interface records the input reduction for l<r. It includes
   the independent Smith family and its spanning columns but neither
   the desired dimension inequality nor the pole bound. -/
structure Witness (V : Type) (q r g h : Nat) where
  cl : List V → V → Prop
  L : SpanLaws cl
  t : V → V
  z : V
  sq : ∀ y, t (t y) = z
  common : List V
  other : List V
  basis : List V
  data : List (Nat × V)
  smith : List Nat
  zero : cl common z
  number : data.length = g
  live : ∀ P ∈ data, P.1 < q*r
  small : ∀ P ∈ data, cl common (t P.2)
  cost : common.length ≤ h
  extra : other.length = h
  ind : Indep cl [] basis
  imD : ∀ x ∈ basis, cl (cols t (selected t (q*r) data) ++ cols t other) x
  smithRank : basis.length = mass 2 smith
  size : smith.length = g+h
  minor : ((r-1)/(g+h))*g + ((r-1)%(g+h) - h) + q*(r-1)*g ≤
    (data.map Prod.fst).sum + min g h * mass q smith

theorem price (hq : 2 ≤ q) (hr : 1 ≤ r) (hg : 1 ≤ g)
    (rows : r ≤ q*(g+h)*(h+1)) (W : Witness V q r g h) :
    r-1 ≤ (q-1)*g + (q*(h+1) + ((q-2)*(g+h) + 3*h))*h := by
  have Bp := poleBound W.L W.sq W.zero W.live W.small W.cost W.extra
    W.ind W.imD q W.smithRank
  rw [W.size] at Bp
  have b := lowerFromMinor hq hr rfl W.number W.live W.minor
  have p := eliminateQuotient hg rfl rows b hr
  exact Nat.le_trans p
    (Nat.add_le_add_left (Nat.mul_le_mul_right h (Nat.add_le_add_left Bp _)) _)

theorem squareBarrier (hr : 1 ≤ r) (hg : 1 ≤ g) (rank : h ≤ H)
    (short : g+h < r → r ≤ 2*(g+h)*(h+1) ∧ Nonempty (Witness V 2 r g h)) :
    r-1 ≤ g + (5*H+2)*H := by
  by_cases c : g+h < r
  · obtain ⟨rows, ⟨W⟩⟩ := short c
    have p := price (by decide : 2 ≤ 2) hr hg rows W
    simp only [Nat.reduceSub, Nat.one_mul, Nat.zero_mul, Nat.zero_add] at p
    exact Nat.le_trans p (Nat.add_le_add_left (Nat.mul_le_mul (by omega) rank) _)
  · have b : 1*H ≤ (5*H+2)*H := Nat.mul_le_mul_right H (by omega)
    rw [Nat.one_mul] at b
    omega
end Price
#print axioms Price.Indep
#print axioms Price.replaceOne
#print axioms Price.dimension
#print axioms Price.shift
#print axioms Price.twice
#print axioms Price.cols
#print axioms Price.colsLength
#print axioms Price.selected
#print axioms Price.selectedSpan
#print axioms Price.truncatedRank
#print axioms Price.mass
#print axioms Price.massGrowth
#print axioms Price.poleBound
#print axioms Price.upperSum
#print axioms Price.lowerFromMinor
#print axioms Price.eliminateQuotient
#print axioms Price.price
#print axioms Price.squareBarrier

import Std

/-!
An integer row-minor after a supplied r-slot integral diagonal factorization.
The arbitrary-r proof uses ONLY the elementary row laws of a determinant:
linearity in each row and vanishing on repeated rows.  It does not assume
multiplicativity, Cauchy--Binet, a determinantal divisor, or the result.
Ambient row vectors are allowed arbitrary coordinates.
-/
namespace Cycle16.Minor

abbrev V (J : Type) := J → Int
def zs (l : List I) (f : I → Int) : Int := match l with
  | [] => 0 | i :: t => f i + zs t f
def prod (l : List I) (f : I → Int) : Int := match l with
  | [] => 1 | i :: t => f i * prod t f
def lin (l : List I) (c : I → Int) (w : I → V J) : V J :=
  fun j => zs l (fun i => c i * w i j)

private theorem prod_perm (f : I → Int) (h : a.Perm b) :
    prod a f = prod b f := by
  induction h with
  | nil => rfl
  | cons _ _ ih => simp only [prod, ih]
  | swap x y t => simp only [prod, Int.mul_left_comm]
  | trans _ _ ih ih' => exact ih.trans ih'

private theorem prod_snoc (l : List I) (i : I) (f : I → Int) :
    prod (l ++ [i]) f = prod l f * f i := by
  induction l with
  | nil => simp [prod]
  | cons j l ih => simp [prod, ih, Int.mul_assoc]

private theorem perm_of_full_length [DecidableEq I] {a b : List I}
    (ha : a.Nodup) (hs : ∀ i ∈ a, i ∈ b) (hl : a.length=b.length) :
    a.Perm b := by
  induction a generalizing b with
  | nil => cases b <;> simp_all
  | cons i a ih =>
    have hi : i ∈ b := hs i (by simp)
    have ht : a.Nodup := (List.nodup_cons.mp ha).2
    have hp := ih (b:=b.erase i) ht (by
      intro j hj
      have hne : j ≠ i := by rintro rfl; exact (List.nodup_cons.mp ha).1 hj
      exact (List.mem_erase_of_ne hne).2 (hs j (by simp [hj]))) (by
      rw [List.length_erase_of_mem hi]; simp at hl; omega)
    exact (List.Perm.cons i hp).trans (List.perm_cons_erase hi).symm

private theorem preimage_nodup (f : I → J) (l : List I)
    (h : (l.map f).Nodup) : l.Nodup := by
  induction l with
  | nil => simp
  | cons i l ih =>
    simp only [List.map_cons, List.nodup_cons] at h ⊢
    exact ⟨fun hi => h.1 (List.mem_map_of_mem hi), ih h.2⟩

structure RowDet (J : Type) where
  eval : List (V J) → Int
  add : ∀ (pre post : List (V J)) (v w : V J), eval (pre ++ (fun j => v j + w j) :: post) =
    eval (pre ++ v :: post) + eval (pre ++ w :: post)
  scale : ∀ (pre post : List (V J)) (a : Int) (v : V J),
    eval (pre ++ (fun j => a*v j) :: post) = a*eval (pre ++ v :: post)
  alternating : ∀ l, ¬l.Nodup → eval l = 0

private theorem lin_eval (D : RowDet J) (pre post : List (V J)) (l : List I)
    (c : I → Int) (v : I → V J) :
    D.eval (pre ++ lin l c v :: post) =
    zs l (fun i => c i * D.eval (pre ++ v i :: post)) := by
  induction l with
  | nil =>
    have h := D.scale pre post 0 (fun _ => 0)
    change D.eval (pre ++ (fun _ => 0) :: post) = 0
    simpa using h
  | cons i l ih =>
    change D.eval (pre ++ (fun j => c i * v i j + lin l c v j) :: post) = _
    rw [D.add, D.scale, ih]; rfl

private theorem dvd_scaled_sum (a b : Int) (l : List I) (f : I → Int)
    (h : ∀ i ∈ l, a ∣ b * f i) : a ∣ b * zs l f := by
  induction l with
  | nil => simp [zs]
  | cons i l ih =>
    rw [zs, Int.mul_add]
    exact Int.dvd_add (h i (by simp)) (ih (fun j hj => h j (by simp [hj])))

private theorem divide_aux (D : RowDet J) (s : Fin r → Int) (v : Fin r → V J)
    (coeff : List (Fin r → Int)) (p : List (Fin r)) (hsize : p.length+coeff.length=r) :
    prod (List.finRange r) s ∣ prod p s * D.eval (p.map v ++
      coeff.map (fun c => lin (List.finRange r) (fun i => c i * s i) v)) := by
  induction coeff generalizing p with
  | nil =>
    simp only [List.map_nil, List.append_nil]
    by_cases h : p.Nodup
    · have hp : p.Perm (List.finRange r) := perm_of_full_length h
        (fun i _ => List.mem_finRange i) (by simp_all)
      rw [prod_perm s hp]; exact ⟨_, rfl⟩
    · have hz := D.alternating (p.map v) (fun hn => h (preimage_nodup v p hn))
      rw [hz]; simp
  | cons c tail ih =>
    simp only [List.map_cons]
    rw [lin_eval]
    apply dvd_scaled_sum
    intro i _
    have hi := ih (p ++ [i]) (by simp at hsize ⊢; omega)
    simp only [prod_snoc, List.map_append, List.map_cons, List.map_nil,
      List.append_assoc, List.singleton_append] at hi
    obtain ⟨z,hz⟩ := hi
    refine ⟨c i * z, ?_⟩
    rw [Int.mul_left_comm _ (c i), ← hz]
    grind

/-- Every maximal row minor through r supplied diagonal slots is divisible by
their product. Select the r columns in the row vectors v before applying this
lemma; coeff supplies the r selected left rows, and slots s need not form a
divisibility chain. The conditional datum D consists solely of determinant
linearity and alternation laws, not any Smith, rank or divisibility law. -/
theorem maximal_minor_dvd (D : RowDet J) (s : Fin r → Int) (v : Fin r → V J)
    (coeff : List (Fin r → Int)) (hsize : coeff.length = r) :
    prod (List.finRange r) s ∣ D.eval (coeff.map (fun c =>
      lin (List.finRange r) (fun i => c i * s i) v)) := by
  simpa [prod] using divide_aux D s v coeff [] (by simpa using hsize)

#print axioms maximal_minor_dvd

/-! The signed contraction on a column list is the Laplace expansion along
the first row. The empty-list terminal functional is the 0×0 determinant.
This gives a concrete arbitrary-size integer determinant with no external
determinant API assumptions. -/
abbrev Form (J : Type) := List J → Int

def contract (x : V J) (F : Form J) : List J → Int
  | [] => 0
  | j :: t => x j * F t - contract x (fun u => F (j :: u)) t

private theorem act_addF (x : V J) (F G : Form J) (l : List J) :
    contract x (fun t => F t + G t) l = contract x F l + contract x G l := by
  induction l generalizing F G with
  | nil => simp [contract]
  | cons j t ih =>
    simp only [contract, Int.mul_add]
    rw [ih (fun u => F (j::u)) (fun u => G (j::u))]
    omega

private theorem act_scaleF (x : V J) (a : Int) (F : Form J) (l : List J) :
    contract x (fun t => a * F t) l = a * contract x F l := by
  induction l generalizing F with
  | nil => simp [contract]
  | cons j t ih =>
    simp only [contract]
    rw [ih (fun u => F (j::u))]
    grind

private theorem act_subF (x : V J) (F G : Form J) (l : List J) :
    contract x (fun t => F t - G t) l = contract x F l - contract x G l := by
  induction l generalizing F G with
  | nil => simp [contract]
  | cons j t ih =>
    simp only [contract, Int.mul_sub]
    rw [ih (fun u => F (j::u)) (fun u => G (j::u))]
    omega

private theorem act_addV (x y : V J) (F : Form J) (l : List J) :
    contract (fun j => x j + y j) F l = contract x F l + contract y F l := by
  induction l generalizing F with
  | nil => simp [contract]
  | cons j t ih =>
    simp only [contract, Int.add_mul, ih]
    omega

private theorem act_scaleV (a : Int) (x : V J) (F : Form J) (l : List J) :
    contract (fun j => a * x j) F l = a * contract x F l := by
  induction l generalizing F with
  | nil => simp [contract]
  | cons j t ih =>
    simp only [contract, ih]
    grind

/-- Swapping adjacent row contractions reverses sign; proved for every tail
functional. There is no distinct-column, distinct-row, or invertibility
hypothesis. -/
theorem contract_anticomm (x y : V J) (F : Form J) (l : List J) :
    contract x (contract y F) l + contract y (contract x F) l = 0 := by
  induction l generalizing F with
  | nil => rfl
  | cons j t ih =>
    simp only [contract, act_subF, act_scaleF]
    have h := ih (fun u => F (j :: u))
    omega

private theorem act_zeroF (x : V J) (l : List J) : contract x (fun _ => 0) l = 0 := by
  simpa using act_scaleF x 0 (fun _ => 0) l

def laplace : List (V J) → Form J
  | [] => fun l => if l.isEmpty then 1 else 0
  | x :: t => contract x (laplace t)

private theorem lap_add (p q : List (V J)) (x y : V J) (l : List J) :
    laplace (p ++ (fun j => x j + y j) :: q) l =
    laplace (p ++ x :: q) l + laplace (p ++ y :: q) l := by
  induction p generalizing l with
  | nil => exact act_addV _ _ _ _
  | cons z p ih =>
    change contract z (laplace (p ++ (fun j => x j + y j) :: q)) l = _
    rw [funext ih]
    exact act_addF _ _ _ _

private theorem lap_scale (p q : List (V J)) (a : Int) (x : V J) (l : List J) :
    laplace (p ++ (fun j => a*x j) :: q) l = a*laplace (p ++ x :: q) l := by
  induction p generalizing l with
  | nil => exact act_scaleV _ _ _ _
  | cons z p ih =>
    change contract z (laplace (p ++ (fun j => a*x j) :: q)) l = _
    rw [funext ih]
    exact act_scaleF _ _ _ _

private theorem lap_repeat_front (x : V J) (p : List (V J)) (h : x ∈ p) (l : List J) :
    laplace (x :: p) l = 0 := by
  induction p generalizing l with
  | nil => simp at h
  | cons y p ih =>
    have hs := contract_anticomm x y (laplace p) l
    change contract x (contract y (laplace p)) l = 0
    rcases List.mem_cons.mp h with he | hm
    · subst y; omega
    · have hz : contract x (laplace p) = (fun _ => 0) := funext (ih hm)
      rw [hz, act_zeroF] at hs
      omega

private theorem lap_alternating (p : List (V J)) (h : ¬p.Nodup) (l : List J) :
    laplace p l = 0 := by
  induction p generalizing l with
  | nil => simp at h
  | cons x p ih =>
    by_cases hx : x ∈ p
    · exact lap_repeat_front x p hx l
    · have hp : ¬p.Nodup := fun ht => h (List.nodup_cons.mpr ⟨hx,ht⟩)
      change contract x (laplace p) l = 0
      rw [funext (ih hp), act_zeroF]

/-- The ordinary Laplace determinant, evaluated on exactly the selected column
list. The RowDet laws have now all been PROVED, not requested from a caller. -/
def laplaceRowDet (cols : List J) : RowDet J where
  eval p := laplace p cols
  add p q v w := lap_add p q v w cols
  scale p q a v := lap_scale p q a v cols
  alternating p h := lap_alternating p h cols

/-- Main concrete result for arbitrary r. The selected rows are the integer
linear combinations of right rows v with coefficients cᵢδᵢ.  Thus this is an
actual maximal minor of a supplied integer diagonal factorization. -/
theorem laplace_maximal_minor_dvd (s : Fin r → Int) (v : Fin r → V J)
    (coeff : List (Fin r → Int)) (cols : List J) (hr : coeff.length = r) :
    prod (List.finRange r) s ∣ laplace (coeff.map (fun c =>
      lin (List.finRange r) (fun i => c i * s i) v)) cols :=
  maximal_minor_dvd (laplaceRowDet cols) s v coeff hr

/-- Convention check: 2×2 determinant with rows x,y and columns a,b. -/
theorem laplace_two (x y : V J) (a b : J) :
    laplace [x,y] [a,b] = x a*y b - x b*y a := by simp [laplace, contract]

#print axioms contract_anticomm
#print axioms laplace_maximal_minor_dvd
#print axioms laplace_two


/-- A selected square minor with row and column selectors (repetitions are
permitted; they are harmless). Row order and column order are preserved. -/
def selectedMinor (M : I → J → Int) (rows : Fin r → I) (cols : Fin r → J) : Int :=
  laplace ((List.finRange r).map (fun a => M (rows a))) ((List.finRange r).map cols)

/-- If the integer matrix is supplied as L diag(s) R through r slots, the
product of the entries of s divides EVERY selected r×r minor of the actual
matrix M, regardless of ambient rectangular shape or zero diagonal entries. -/
theorem diagonal_factorization_minor_dvd (M : I → J → Int) (L : I → Fin r → Int)
    (s : Fin r → Int) (R : Fin r → J → Int)
    (h : ∀ i j, M i j = zs (List.finRange r) (fun k => (L i k*s k)*R k j))
    (rows : Fin r → I) (cols : Fin r → J) :
    prod (List.finRange r) s ∣ selectedMinor M rows cols := by
  let c := (List.finRange r).map (fun a => L (rows a))
  have he : (List.finRange r).map (fun a => M (rows a)) =
      c.map (fun t => lin (List.finRange r) (fun k => t k*s k) R) := by
    simp only [c, List.map_map, Function.comp_def]
    congr 1; funext a j; exact h (rows a) j
  unfold selectedMinor
  rw [he]
  exact laplace_maximal_minor_dvd s R c _ (by simp [c])

/-- In particular, a nonzero maximal minor has absolute value at least the
absolute product of the supplied diagonal entries. -/
theorem nonzero_minor_size (M : I → J → Int) (L : I → Fin r → Int)
    (s : Fin r → Int) (R : Fin r → J → Int)
    (h : ∀ i j, M i j = zs (List.finRange r) (fun k => (L i k*s k)*R k j))
    (rows : Fin r → I) (cols : Fin r → J) (hne : selectedMinor M rows cols ≠ 0) :
    (prod (List.finRange r) s).natAbs ≤ (selectedMinor M rows cols).natAbs := by
  apply Nat.le_of_dvd (Int.natAbs_pos.mpr hne)
  exact Int.natAbs_dvd_natAbs.mpr (diagonal_factorization_minor_dvd M L s R h rows cols)

#print axioms diagonal_factorization_minor_dvd
#print axioms nonzero_minor_size


private theorem contract_zero_on (x : V J) (F : Form J) (l : List J)
    (h : ∀ j ∈ l, x j = 0) : contract x F l = 0 := by
  induction l generalizing F with
  | nil => rfl
  | cons j t ih =>
    rw [contract, h j (by simp), ih (fun u => F (j::u)) (fun k hk => h k (by simp [hk]))]
    simp

/-- Arbitrary-order normalization: a diagonal submatrix with distinct selected
indices has determinant the signed integer product (in the identical row and
column ordering). In particular, the determinant of the identity is 1. -/
theorem laplace_diagonal [DecidableEq I] (l : List I) (s : I → Int) (hn : l.Nodup) :
    laplace (l.map (fun i j => if i=j then s i else 0)) l = prod l s := by
  induction l with
  | nil => rfl
  | cons i t ih =>
    simp only [List.map_cons, laplace, contract, prod]
    rw [contract_zero_on _ _ t (by
      intro j hj
      have hij : i ≠ j := by rintro rfl; exact (List.nodup_cons.mp hn).1 hj
      simp [hij])]
    simp [ih (List.nodup_cons.mp hn).2]

#print axioms laplace_diagonal

end Cycle16.Minor

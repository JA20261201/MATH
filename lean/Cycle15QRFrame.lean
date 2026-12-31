import Std

/- Finite coordinate frames and partial-isometry Frobenius test bounds. All sums
   are finite and explicit. Coordinates need not carry a decidable equality. -/
open Lean.Grind Std
namespace Cycle15.QRFrame
variable {K : Type} [Field K] [LE K] [LT K] [LawfulOrderLT K]
    [IsLinearOrder K] [OrderedRing K]
open OrderedRing

def total {I : Type} (xs : List I) (f : I → K) : K :=
  match xs with
  | [] => 0
  | i::is => f i + total is f

omit [LE K] [LT K] [LawfulOrderLT K] [IsLinearOrder K] [OrderedRing K] in
theorem total_congr {I : Type} (xs : List I) {f g : I → K}
    (h : ∀ x ∈ xs, f x = g x) : total xs f = total xs g := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    have h1 := h x (by simp)
    have h2 := ih (fun y hy => h y (by simp [hy]))
    simp only [total]; rw [h1,h2]

theorem total_add {I : Type} (xs : List I) (f g : I → K) :
    total xs (fun i => f i + g i) = total xs f + total xs g := by
  induction xs with
  | nil => simp [total] <;> grind
  | cons x xs ih => simp only [total]; grind

theorem total_mul {I : Type} (xs : List I) (c : K) (f : I → K) :
    total xs (fun i => c * f i) = c * total xs f := by
  induction xs with
  | nil => simp [total] <;> grind
  | cons x xs ih => simp only [total]; grind

theorem total_swap {I J : Type} (xs : List I) (ys : List J) (f : I → J → K) :
    total xs (fun i => total ys (f i)) = total ys (fun j => total xs (fun i => f i j)) := by
  induction xs with
  | nil =>
    simp only [total]
    induction ys with
    | nil => rfl
    | cons y ys ih => simp only [total]; grind
  | cons x xs ih =>
    simp only [total]
    rw [total_add, ih]

theorem total_mono {I : Type} (xs : List I) (f g : I → K)
    (h : ∀ x ∈ xs, f x ≤ g x) : total xs f ≤ total xs g := by
  induction xs with
  | nil => simp [total] <;> grind
  | cons x xs ih =>
    have h1 := h x (by simp)
    have h2 := ih (fun y hy => h y (by simp [hy]))
    simp only [total]; grind

def dot {I : Type} (xs : List I) (u v : I → K) : K := total xs (fun i => u i * v i)

omit [LE K] [LT K] [LawfulOrderLT K] [IsLinearOrder K] [OrderedRing K] in
theorem dot_sym {I : Type} (xs : List I) (u v : I → K) :
    dot xs u v = dot xs v u := total_congr xs (by intros; grind)

theorem dot_pos {I : Type} (xs : List I) (u : I → K) : 0 ≤ dot xs u u := by
  induction xs with
  | nil => simp [dot,total] <;> grind
  | cons x xs ih =>
    have hp := sq_nonneg (a:=u x)
    change 0 ≤ u x * u x + dot xs u u
    grind

def remove {I : Type} (xs : List I) (u v : I → K) (i : I) : K :=
  v i - dot xs u v * u i

theorem dot_shift {I : Type} (xs : List I) (c : K) (w u v : I → K) :
    dot xs w (fun i => v i - c*u i) = dot xs w v - c * dot xs w u := by
  induction xs with
  | nil => simp [dot,total] <;> grind
  | cons x xs ih =>
    change w x*(v x - c*u x) + dot xs w (fun i => v i - c*u i) =
      w x*v x+dot xs w v - c*(w x*u x+dot xs w u)
    grind

theorem remove_norm {I : Type} (xs : List I) (u v : I → K)
    (h : dot xs u u = 1) :
    dot xs (remove xs u v) (remove xs u v) + (dot xs u v)^2 = dot xs v v := by
  let c := dot xs u v
  have hu := dot_shift xs c u u v
  have hv := dot_shift xs c v u v
  have hr := dot_shift xs c (remove xs u v) u v
  have h1 := dot_sym xs v u
  have h2 := dot_sym xs (remove xs u v) v
  have h3 := dot_sym xs (remove xs u v) u
  change dot xs u (remove xs u v) = _ at hu
  change dot xs v (remove xs u v) = _ at hv
  change dot xs (remove xs u v) (remove xs u v) = _ at hr
  dsimp [c] at hu hv hr
  grind

def Frame {I : Type} (xs : List I) : List (I → K) → Prop
  | [] => True
  | u::us => dot xs u u = 1 ∧ (∀ w ∈ us, dot xs w u = 0) ∧ Frame xs us

theorem bessel {I : Type} (xs : List I) (us : List (I → K)) (v : I → K)
    (hf : Frame xs us) : total us (fun w => (dot xs w v)^2) ≤ dot xs v v := by
  induction us generalizing v with
  | nil => exact dot_pos xs v
  | cons u us ih =>
    obtain ⟨h1,h2,h3⟩ := hf
    have hnorm := remove_norm xs u v h1
    have hr := ih (remove xs u v) h3
    have heq : total us (fun w => (dot xs w (remove xs u v))^2) =
               total us (fun w => (dot xs w v)^2) := by
      apply total_congr
      intro w hw
      have hs := dot_shift xs (dot xs u v) w u v
      change dot xs w (remove xs u v) = _ at hs
      have hz := h2 w hw
      grind
    simp only [total]
    grind

variable {I J : Type}
abbrev Dyad (I J K : Type) := (I → K) × (J → K)
def Good (xs : List I) (ys : List J) (f : List (Dyad I J K)) : Prop :=
  Frame xs (f.map Prod.fst) ∧ Frame ys (f.map Prod.snd)

omit [LE K] [LT K] [LawfulOrderLT K] [IsLinearOrder K] [OrderedRing K] in
theorem total_map {I J : Type} (xs : List I) (a : I → J) (f : J → K) :
    total (xs.map a) f = total xs (fun x => f (a x)) := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp [total,ih]

def matOf (f : List (Dyad I J K)) (i : I) (j : J) : K :=
  total f (fun z => z.1 i * z.2 j)

def frob (xs : List I) (ys : List J) (A B : I → J → K) : K :=
  total xs (fun i => total ys (fun j => A i j * B i j))

theorem frob_dyad (xs : List I) (ys : List J) (f : List (Dyad I J K)) (x : I → K) (y : J → K) :
    frob xs ys (matOf f) (fun i j => x i * y j) =
      total f (fun z => dot xs z.1 x * dot ys z.2 y) := by
  induction f with
  | nil =>
    unfold frob matOf
    simp only [total]
    induction xs with
    | nil => rfl
    | cons i xs ih =>
      have hz : total ys (fun j => (0:K) * (x i * y j)) = 0 := by
        rw [total_mul]; grind
      simp only [total]; grind
  | cons z f ih =>
    let G := fun i j => (z.1 i * x i) * (z.2 j * y j)
    let F := fun i j => matOf f i j * (x i * y j)
    have hs (i : I) : total ys (fun j => matOf (z::f) i j*(x i*y j)) =
        (z.1 i*x i) * dot ys z.2 y + total ys (F i) := by
      calc
        _ = total ys (fun j => G i j + F i j) := by
          apply total_congr; intro j _; dsimp [G,F,matOf,total]; grind
        _ = _ := by rw [total_add]; dsimp [G,dot]; rw [total_mul]
    unfold frob at ih ⊢
    rw [total_congr xs (fun i _ => hs i), total_add]
    have hd : total xs (fun i => z.1 i*x i*dot ys z.2 y) =
        dot xs z.1 x * dot ys z.2 y := by
      rw [total_congr xs (g:=fun i => dot ys z.2 y * (z.1 i * x i)) (by intros; grind), total_mul]
      unfold dot; grind
    dsimp only [F] at *
    simp only [total]
    grind

theorem rank_one_control (xs : List I) (ys : List J) (f : List (Dyad I J K)) (x : I → K) (y : J → K)
    (hf : Good xs ys f) (hx : dot xs x x = 1) (hy : dot ys y y = 1) :
    frob xs ys (matOf f) (fun i j => x i * y j) ≤ 1 := by
  rw [frob_dyad]
  have hu := bessel xs (f.map Prod.fst) x hf.1
  have hv := bessel ys (f.map Prod.snd) y hf.2
  rw [total_map] at hu hv
  have hh := total_mono f (fun z => (2:K)*(dot xs z.1 x * dot ys z.2 y))
    (fun z => (dot xs z.1 x)^2 + (dot ys z.2 y)^2) (by
      intro z _
      have hp := sq_nonneg (a:=dot xs z.1 x - dot ys z.2 y)
      grind)
  rw [total_mul,total_add] at hh
  grind

#print axioms remove_norm
#print axioms bessel
#print axioms frob_dyad
#print axioms rank_one_control

omit [LE K] [LT K] [LawfulOrderLT K] [IsLinearOrder K] [OrderedRing K] in
theorem frob_sym (xs : List I) (ys : List J) (A B : I → J → K) :
    frob xs ys A B = frob xs ys B A := by
  apply total_congr; intro i _; apply total_congr; intro j _; grind

theorem frob_add_right (xs : List I) (ys : List J) (A B C : I → J → K) :
    frob xs ys A (fun i j => B i j + C i j) = frob xs ys A B + frob xs ys A C := by
  unfold frob
  rw [← total_add]
  apply total_congr; intro i _
  rw [← total_add]
  apply total_congr; intro j _; grind

theorem frob_scale_right (xs : List I) (ys : List J) (A B : I → J → K) (c : K) :
    frob xs ys A (fun i j => c * B i j) = c * frob xs ys A B := by
  unfold frob
  rw [← total_mul]
  apply total_congr; intro i _
  rw [← total_mul]
  apply total_congr; intro j _; grind

theorem frob_zero_right (xs : List I) (ys : List J) (A : I → J → K) :
    frob xs ys A (fun _ _ => (0:K)) = 0 := by
  have hh := frob_scale_right xs ys A (fun _ _ => (1:K)) 0
  have hfun : (fun (_:I) (_:J) => (0:K)*1) = (fun _ _ => 0) := by funext i j; grind
  rw [hfun] at hh; grind

def countK : Nat → K
  | 0 => 0
  | n+1 => countK n + 1

theorem pairing_bound (xs : List I) (ys : List J) (f g : List (Dyad I J K))
    (hf : Good xs ys f) (hg : Good xs ys g) :
    frob xs ys (matOf f) (matOf g) ≤ countK g.length := by
  induction g with
  | nil =>
    change frob xs ys (matOf f) (fun _ _ => (0:K)) ≤ _
    rw [frob_zero_right]; change (0:K) ≤ 0; grind
  | cons z g ih =>
    obtain ⟨ha,hb⟩ := hg
    obtain ⟨hx,_,hxs⟩ := ha
    obtain ⟨hy,_,hys⟩ := hb
    have hz := rank_one_control xs ys f z.1 z.2 hf hx hy
    have hrest := ih ⟨hxs,hys⟩
    change frob xs ys (matOf f) (fun i j => z.1 i*z.2 j + matOf g i j) ≤ _
    rw [frob_add_right]
    simp only [List.length_cons,countK]
    grind

theorem pairing_bound_left (xs : List I) (ys : List J) (f g : List (Dyad I J K))
    (hf : Good xs ys f) (hg : Good xs ys g) :
    frob xs ys (matOf f) (matOf g) ≤ countK f.length := by
  rw [frob_sym]; exact pairing_bound xs ys g f hg hf

#print axioms pairing_bound
#print axioms pairing_bound_left

/-- A list of nonnegative scaled frame tests, e.g. the p unit-weight
X stages and the final eta-weighted factor in the QR proof. -/
abbrev Test (I J K : Type) := K × List (Dyad I J K)
def mix : List (Test I J K) → I → J → K
  | [], _, _ => 0
  | z::zs, i, j => z.1*matOf z.2 i j + mix zs i j

def mass (ws : List (Test I J K)) : K := total ws Prod.fst

theorem mix_bound_right (xs : List I) (ys : List J) (A : I → J → K)
    (ws : List (Test I J K)) (r : K)
    (h : ∀ z ∈ ws, 0 ≤ z.1 ∧ frob xs ys A (matOf z.2) ≤ r) :
    frob xs ys A (mix ws) ≤ mass ws * r := by
  induction ws with
  | nil =>
    change frob xs ys A (fun _ _ => 0) ≤ 0*r
    rw [frob_zero_right]; grind
  | cons z zs ih =>
    obtain ⟨hn,hv⟩ := h z (by simp)
    have hb := ih (fun t ht => h t (by simp [ht]))
    have hp := mul_nonneg hn (OrderedAdd.sub_nonneg_iff.mpr hv)
    change frob xs ys A (fun i j => z.1*matOf z.2 i j + mix zs i j) ≤ (z.1 + mass zs)*r
    rw [frob_add_right,frob_scale_right]; grind

def Valid (xs : List I) (ys : List J) (ws : List (Test I J K)) : Prop :=
  ∀ z ∈ ws, 0 ≤ z.1 ∧ Good xs ys z.2

theorem mix_pairing_bound (xs : List I) (ys : List J) (as bs : List (Test I J K))
    (r : K) (ha : Valid xs ys as) (hb : Valid xs ys bs)
    (hr : ∀ z ∈ bs, countK z.2.length ≤ r) :
    frob xs ys (mix as) (mix bs) ≤ mass as * (mass bs * r) := by
  rw [frob_sym]
  apply mix_bound_right
  intro z hz
  refine ⟨(ha z hz).1, ?_⟩
  rw [frob_sym]
  apply mix_bound_right
  intro w hw
  refine ⟨(hb w hw).1, ?_⟩
  have hz' := pairing_bound xs ys z.2 w.2 (ha z hz).2 (hb w hw).2
  exact Std.le_trans hz' (hr w hw)

theorem joint_test_norm (xs : List I) (ys : List J) (as bs : List (Test I J K))
    (r s : K) (ha : Valid xs ys as) (hb : Valid xs ys bs)
    (hr : ∀ z ∈ as, countK z.2.length ≤ r) (hs : ∀ z ∈ bs, countK z.2.length ≤ s) :
    let Z := fun i j => mix as i j + mix bs i j
    frob xs ys Z Z ≤ s*(mass as+mass bs)^2 + (r-s)*(mass as)^2 := by
  dsimp only
  let A := mix as
  let B := mix bs
  have haa := mix_pairing_bound xs ys as as r ha ha hr
  have hab := mix_pairing_bound xs ys as bs s ha hb hs
  have hbb := mix_pairing_bound xs ys bs bs s hb hb hs
  have hba := frob_sym xs ys B A
  have e1 := frob_add_right xs ys (fun i j => A i j+B i j) A B
  have ea := frob_add_right xs ys A A B
  have eb := frob_add_right xs ys B A B
  have sa := frob_sym xs ys (fun i j => A i j+B i j) A
  have sb := frob_sym xs ys (fun i j => A i j+B i j) B
  dsimp [A,B] at hba e1 ea eb sa sb
  grind

#print axioms mix_bound_right
#print axioms mix_pairing_bound
#print axioms joint_test_norm
end Cycle15.QRFrame

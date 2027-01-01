import Std

namespace OptimalDeficit

def total {I : Type} (xs : List I) (f : I → Nat) : Nat := (xs.map f).sum

private theorem total_add {I : Type} (xs : List I) (f g : I → Nat) :
    total xs (fun i=>f i+g i)=total xs f+total xs g := by
  induction xs with
  | nil => rfl
  | cons i is ih =>
    change f i+g i+total is (fun j=>f j+g j)=f i+total is f+(g i+total is g)
    rw [ih]
    omega

private theorem total_mono {I : Type} (xs : List I) (f g : I → Nat)
    (h : ∀ i∈xs, f i≤g i) : total xs f≤total xs g := by
  induction xs with
  | nil => exact Nat.le_refl 0
  | cons i is ih =>
    change f i+total is f≤g i+total is g
    exact Nat.add_le_add (h i (by simp)) (ih (fun j hj=>h j (by simp [hj])))

private theorem total_const {I : Type} (xs : List I) (a : Nat) :
    total xs (fun _=>a)=xs.length*a := by
  induction xs with
  | nil => simp [total]
  | cons i is ih =>
    change a+total is (fun _=>a)=(is.length+1)*a
    rw [ih,Nat.add_mul,Nat.one_mul]
    omega

theorem total_swap {I J : Type} (xs : List I) (ys : List J) (f : I → J → Nat) :
    total xs (fun i=>total ys (f i))=total ys (fun j=>total xs (fun i=>f i j)) := by
  induction xs with
  | nil =>
    change 0=total ys (fun _=>0)
    rw [total_const,Nat.mul_zero]
  | cons i is ih =>
    change total ys (f i)+total is (fun x=>total ys (f x)) =
      total ys (fun j=>f i j+total is (fun x=>f x j))
    rw [total_add,ih]

/-- Actual threshold count among the listed weights. -/
def count (ws : List Nat) (t : Nat) : Nat := (ws.filter (fun w=>decide (w≤t))).length
def capacity (ds : List Nat) (t : Nat) : Nat := total ds (fun d=>if d≤t then d+1 else 0)

theorem count_as_sum (ws : List Nat) (t : Nat) :
    count ws t=total ws (fun w=>if w≤t then 1 else 0) := by
  induction ws with
  | nil => rfl
  | cons w ws ih =>
    by_cases h : w≤t <;> simp [count,total,h] at ih ⊢ <;> omega

theorem threshold_sum (L w c : Nat) :
    total (List.range L) (fun t=>if w≤t then c else 0)=(L-w)*c := by
  induction L with
  | zero => simp [total]
  | succ L ih =>
    rw [List.range_succ]
    unfold total at *
    rw [List.map_append,List.sum_append,ih]
    simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Nat.add_zero]
    by_cases h : w≤L
    · have he : L+1-w=(L-w)+1 := by omega
      rw [ite_eq_left h,he,Nat.add_mul,Nat.one_mul]
    · have he : L+1-w=0 := by omega
      have hh : L-w=0 := by omega
      rw [ite_eq_right h,he,hh,Nat.zero_mul,Nat.add_zero]

/-- Layer-cake identity for the actual list of axis weights. -/
theorem deficit_layers (ws : List Nat) (L : Nat) :
    total ws (fun w=>L-w)=total (List.range L) (count ws) := by
  have H : count ws = fun t=>total ws (fun w=>if w≤t then 1 else 0) :=
    funext (count_as_sum ws)
  rw [H,total_swap]
  apply Nat.le_antisymm <;> apply total_mono <;> intro w hw <;>
    rw [threshold_sum,Nat.mul_one] <;> exact Nat.le_refl _

theorem capacity_layers (ds : List Nat) (L : Nat) :
    total (List.range L) (capacity ds)=total ds (fun d=>(d+1)*(L-d)) := by
  unfold capacity
  rw [total_swap]
  apply Nat.le_antisymm <;> apply total_mono <;> intro d hd <;>
    rw [threshold_sum,Nat.mul_comm (L-d) (d+1)] <;> exact Nat.le_refl _

private theorem four_product_add (x z : Nat) :
    4*x*(x+z)≤(x+(x+z))*(x+(x+z)) := by
  simp only [Nat.mul_add,Nat.add_mul]
  have H : x*z=z*x := Nat.mul_comm _ _
  have HH : 4*x=x+x+x+x := by omega
  rw [HH,Nat.add_mul,Nat.add_mul,Nat.add_mul,Nat.add_mul,Nat.add_mul,Nat.add_mul]
  omega

theorem four_product (x y : Nat) : 4*x*y≤(x+y)*(x+y) := by
  by_cases h : x≤y
  · have he : y=x+(y-x) := by omega
    calc
      4*x*y = 4*x*(x+(y-x)) := congrArg (fun t=>4*x*t) he
      _ ≤ (x+(x+(y-x)))*(x+(x+(y-x))) := four_product_add x (y-x)
      _ = (x+y)*(x+y) := by rw [← he]
  · have he : x=y+(x-y) := by omega
    calc
      4*x*y = 4*y*x := by simp [Nat.mul_comm,Nat.mul_left_comm]
      _ = 4*y*(y+(x-y)) := congrArg (fun t=>4*y*t) he
      _ ≤ (y+(y+(x-y)))*(y+(y+(x-y))) := four_product_add y (x-y)
      _ = (x+y)*(x+y) := by rw [← he,Nat.add_comm y x]

theorem one_basis_bound (L d : Nat) :
    (d+1)*(L-d)≤((L+1)*(L+1))/4 := by
  by_cases h : d≤L
  · apply (Nat.le_div_iff_mul_le (by decide : 0<4)).mpr
    have H := four_product (d+1) (L-d)
    have he : d+1+(L-d)=L+1 := by omega
    rw [he] at H
    simpa [Nat.mul_comm,Nat.mul_left_comm,Nat.mul_assoc] using H
  · have he : L-d=0 := by omega
    simp [he]

/-- Weighted axis deficit bound from actual threshold inequalities. -/
theorem deficit_bound (L b : Nat) (ws ds : List Nat) (hd : ds.length≤b)
    (h : ∀ t<L, count ws t≤capacity ds t) :
    total ws (fun w=>L-w)≤b*(((L+1)*(L+1))/4) := by
  rw [deficit_layers]
  have H := total_mono (List.range L) (count ws) (capacity ds)
    (fun t ht=>h t (List.mem_range.mp ht))
  rw [capacity_layers] at H
  let c := ((L+1)*(L+1))/4
  have HH := total_mono ds (fun d=>(d+1)*(L-d)) (fun _=>c)
    (fun d _=>one_basis_bound L d)
  rw [total_const] at HH
  exact Nat.le_trans H (Nat.le_trans HH (Nat.mul_le_mul_right c hd))

#print axioms OptimalDeficit.total_swap
#print axioms OptimalDeficit.count_as_sum
#print axioms OptimalDeficit.threshold_sum
#print axioms OptimalDeficit.deficit_layers
#print axioms OptimalDeficit.capacity_layers
#print axioms OptimalDeficit.four_product
#print axioms OptimalDeficit.one_basis_bound
#print axioms OptimalDeficit.deficit_bound
end OptimalDeficit

namespace OptimalDeficit

def envelope (L : Nat) : Nat := ((L+1)*(L+1))/4

private theorem total_map_comp {I J : Type} (xs : List I) (f : I→J) (g : J→Nat) :
    total (xs.map f) g=total xs (fun i=>g (f i)) := by
  simp [total,List.map_map,Function.comp_def]

private theorem total_scale {I : Type} (xs : List I) (f : I→Nat) (a : Nat) :
    total xs (fun i=>a*f i)=a*total xs f := by
  induction xs with
  | nil => simp [total]
  | cons i is ih =>
    change a*f i+total is (fun j=>a*f j)=a*(f i+total is f)
    rw [ih,Nat.mul_add]

/-- Sum the genuine per-mode deficit bounds across a common target list.
The full degree budget M may have slack relative to m. -/
theorem sum_deficit {J H : Type} (slots : List J) (labels : List H)
    (L : J→Nat) (w : J→H→Nat) (ds : J→List Nat) (b m K : Nat)
    (hK : K≤m)
    (hM : total slots L≤m)
    (hd : ∀ j∈slots, (ds j).length≤b)
    (hprefix : ∀ j∈slots, ∀ t<L j, count (labels.map (w j)) t≤capacity (ds j) t)
    (hweight : ∀ h∈labels, total slots (fun j=>w j h)≤m-K) :
    labels.length*K≤labels.length*(m-total slots L)+
      b*total slots (fun j=>envelope (L j)) := by
  let M := total slots L
  have hlocal : ∀ h∈labels, K≤(m-M)+total slots (fun j=>L j-w j h) := by
    intro h hh
    have H := total_mono slots L (fun j=>w j h+(L j-w j h))
      (fun j _=>by omega)
    rw [total_add] at H
    change M≤_ at H
    have HW := hweight h hh
    change M≤m at hM
    omega
  have HS := total_mono labels (fun _=>K)
    (fun h=>(m-M)+total slots (fun j=>L j-w j h)) hlocal
  rw [total_const,total_add,total_const,total_swap] at HS
  have HB : ∀ j∈slots, total labels (fun h=>L j-w j h)≤b*envelope (L j) := by
    intro j hj
    have H := deficit_bound (L j) b (labels.map (w j)) (ds j) (hd j hj) (hprefix j hj)
    rw [total_map_comp] at H
    exact H
  have HT := total_mono slots
    (fun j=>total labels (fun h=>L j-w j h))
    (fun j=>b*envelope (L j)) HB
  rw [total_scale] at HT
  change labels.length*K≤labels.length*(m-M)+_
  omega

/-- The sharp full-budget form (M=m). -/
theorem sum_deficit_full {J H : Type} (slots : List J) (labels : List H)
    (L : J→Nat) (w : J→H→Nat) (ds : J→List Nat) (b m K : Nat)
    (hK : K≤m) (hM : total slots L=m)
    (hd : ∀ j∈slots, (ds j).length≤b)
    (hprefix : ∀ j∈slots, ∀ t<L j, count (labels.map (w j)) t≤capacity (ds j) t)
    (hweight : ∀ h∈labels, total slots (fun j=>w j h)≤m-K) :
    labels.length*K≤b*total slots (fun j=>envelope (L j)) := by
  have H := sum_deficit slots labels L w ds b m K hK (Nat.le_of_eq hM) hd hprefix hweight
  simpa [hM] using H

#print axioms OptimalDeficit.sum_deficit
#print axioms OptimalDeficit.sum_deficit_full
end OptimalDeficit



namespace Balanced

/-- The triangular capacity of a bin of length L, rounded down. -/
def g (L : Nat) : Nat := ((L+1)*(L+1))/4

theorem g_even (q : Nat) : g (2*q)=q*q+q := by
  unfold g
  have he : (2*q+1)*(2*q+1)=4*(q*q+q)+1 := by
    simp only [Nat.mul_add,Nat.add_mul,Nat.mul_assoc,Nat.mul_comm,Nat.mul_left_comm,Nat.one_mul,Nat.mul_one]
    simp only [show 2*2=4 by decide]
    omega
  rw [he,Nat.mul_add_div (by decide : 0<4)]
  omega

theorem g_odd (q : Nat) : g (2*q+1)=(q+1)*(q+1) := by
  unfold g
  have he : (2*q+1+1)*(2*q+1+1)=4*((q+1)*(q+1)) := by
    simp only [Nat.mul_add,Nat.add_mul,Nat.mul_assoc,Nat.mul_comm,Nat.mul_left_comm,Nat.one_mul,Nat.mul_one]
    simp only [show 2*2=4 by decide]
    omega
  rw [he,Nat.mul_div_cancel_left _ (by decide : 0<4)]

/-- Both lengths of a balanced pair lie on the same affine branch,
with slope p=floor(l/2)+1. -/
theorem affine_branch (l L : Nat) (hlo : l≤L) (hhi : L≤l+1) :
    g L+(l/2+1)*(l/2+1)=(l/2+1)*(L+1) := by
  let q := l/2
  change g L+(q+1)*(q+1)=(q+1)*(L+1)
  have hpar : l=2*q ∨ l=2*q+1 := by
    dsimp [q]
    omega
  rcases hpar with he | he
  · have hL : L=2*q ∨ L=2*q+1 := by omega
    rcases hL with e | e
    · rw [e,g_even]
      simp only [Nat.mul_add,Nat.mul_comm,Nat.mul_left_comm,Nat.one_mul,Nat.mul_one]
      omega
    · rw [e,g_odd]
      simp only [Nat.mul_add,Nat.mul_comm,Nat.mul_left_comm,Nat.one_mul,Nat.mul_one]
      omega
  · have hL : L=2*q+1 ∨ L=2*(q+1) := by omega
    rcases hL with e | e
    · rw [e,g_odd]
      simp only [Nat.mul_add,Nat.mul_comm,Nat.mul_left_comm,Nat.one_mul,Nat.mul_one]
      omega
    · rw [e,g_even]
      simp only [Nat.mul_add,Nat.mul_comm,Nat.mul_left_comm,Nat.one_mul,Nat.mul_one]
      omega

/-- Actual summation of the affine identity over an arbitrary finite
balanced length list, including repeated lengths. -/
theorem affine_sum (l : Nat) (lengths : List Nat)
    (h : ∀ L ∈ lengths, l≤L ∧ L≤l+1) :
    (lengths.map g).sum+lengths.length*(l/2+1)*(l/2+1)=
      (l/2+1)*(lengths.sum+lengths.length) := by
  let p := l/2+1
  change (lengths.map g).sum+lengths.length*p*p=p*(lengths.sum+lengths.length)
  induction lengths with
  | nil => simp
  | cons L rest ih =>
    have hL := h L (by simp)
    have ht := ih (fun z hz => h z (by simp [hz]))
    have hb : g L+p*p=p*(L+1) := affine_branch l L hL.1 hL.2
    change g L+(rest.map g).sum+(rest.length+1)*p*p=
      p*(L+rest.sum+(rest.length+1))
    simp only [Nat.add_mul,Nat.one_mul,Nat.mul_add] at hb ht ⊢
    omega

/-- Use the actual balanced length total M and count r to obtain
the stated identity without any averaging or division assumptions. -/
theorem balanced_identity (l M r : Nat) (lengths : List Nat)
    (hM : lengths.sum=M) (hr : lengths.length=r)
    (h : ∀ L ∈ lengths, l≤L ∧ L≤l+1) :
    (lengths.map g).sum+r*(l/2+1)*(l/2+1)=(l/2+1)*(M+r) := by
  have H := affine_sum l lengths h
  rwa [hM,hr] at H

/-- The balanced capacity inequality feeds the precise arithmetic
hypothesis needed for the sharp integer lower bound. -/
theorem rounding_hypothesis (l M r b n K : Nat) (lengths : List Nat)
    (hM : lengths.sum=M) (hr : lengths.length=r)
    (h : ∀ L ∈ lengths, l≤L ∧ L≤l+1)
    (cap : n*K≤b*(lengths.map g).sum) :
    n*K+b*r*(l/2+1)*(l/2+1)≤b*(l/2+1)*(M+r) := by
  let p := l/2+1
  have he : (lengths.map g).sum+r*p*p=p*(M+r) := balanced_identity l M r lengths hM hr h
  have hm := congrArg (b*·) he
  have hleft : b*((lengths.map g).sum+r*p*p)=b*(lengths.map g).sum+b*r*p*p := by
    rw [Nat.mul_add]
    simp only [Nat.mul_assoc]
  have hright : b*(p*(M+r))=b*p*(M+r) := by rw [Nat.mul_assoc]
  rw [hleft,hright] at hm
  change n*K+b*r*p*p≤b*p*(M+r)
  omega

#print axioms Balanced.g_even
#print axioms Balanced.g_odd
#print axioms Balanced.affine_branch
#print axioms Balanced.affine_sum
#print axioms Balanced.balanced_identity
#print axioms Balanced.rounding_hypothesis

end Balanced



namespace Rounding

/-- Polynomial rearrangements over Nat, avoiding signed products. -/
theorem right_identity (a n K t : Nat) :
    (n+t)*(K+a*n)+t*(a*n+a*t) =
      n*K+a*(n+t)*(n+t)+t*K := by
  simp only [Nat.mul_add,Nat.add_mul]
  simp [Nat.mul_comm,Nat.mul_left_comm,
    Nat.add_assoc,Nat.add_comm,Nat.add_left_comm]

theorem left_identity (a x K t : Nat) :
    x*(K+a*(x+t))+t*K =
      (x+t)*K+a*x*x+t*(a*x) := by
  simp only [Nat.mul_add,Nat.add_mul]
  simp [Nat.mul_comm,Nat.mul_left_comm,
    Nat.add_assoc,Nat.add_comm,Nat.add_left_comm]

/-- At the integer threshold K=a(n−1)+1, the weighted quadratic
cost has its strict minimum at x=n. The two identities account for
the signs on either side without integer casts. -/
theorem convex_cost (a n x K : Nat) (ha : 1≤a) (hn : 1≤n)
    (hK : K=a*(n-1)+1) :
    x*(K+a*n)≤n*K+a*x*x ∧
      (x≠n → x*(K+a*n)<n*K+a*x*x) := by
  have hkn : K≤a*n := by
    have he : a*n=a*(n-1)+a := by
      calc
        a*n = a*((n-1)+1) := by congr 1; omega
        _ = a*(n-1)+a := by rw [Nat.mul_add,Nat.mul_one]
    omega
  by_cases hx : n≤x
  · obtain ⟨t,rfl⟩ := Nat.exists_eq_add_of_le hx
    have hi := right_identity a n K t
    have hle := Nat.mul_le_mul_left t (show K≤a*n+a*t by omega)
    constructor
    · omega
    · intro hne
      have ht : 0<t := by omega
      have hap : 0<a*t := Nat.mul_pos (by omega) ht
      have hlt := Nat.mul_lt_mul_of_pos_left (show K<a*n+a*t by omega) ht
      omega
  · obtain ⟨t,he⟩ := Nat.exists_eq_add_of_le (show x≤n by omega)
    have ht : 0<t := by omega
    have hm := Nat.mul_le_mul_left a (show x≤n-1 by omega)
    have hk : a*x<K := by omega
    have hlt := Nat.mul_lt_mul_of_pos_left hk ht
    have hi := left_identity a x K t
    rw [← he] at hi
    constructor
    · omega
    · intro _
      omega

/-- The necessary width inequality implies the integer lower bound;
if bp does not equal n, the bound is strict. -/
theorem sharp_lower (a b n p m r K : Nat)
    (ha : 1≤a) (hb : 1≤b) (hn : 1≤n) (hp : 1≤p)
    (hr : r=a*b) (hK : K=a*(n-1)+1)
    (H : n*K+b*r*p*p≤b*p*(m+r)) :
    K+a*n≤m+r ∧ (b*p≠n → K+a*n<m+r) := by
  have he : b*r*p*p=a*(b*p)*(b*p) := by
    rw [hr]
    simp [Nat.mul_comm,Nat.mul_left_comm]
  rw [he] at H
  have h := convex_cost a n (b*p) K ha hn hK
  have hpos : 0<b*p := Nat.mul_pos (by omega) (by omega)
  constructor
  · exact Nat.le_of_mul_le_mul_left (Nat.le_trans h.1 H) hpos
  · intro hne
    exact Nat.lt_of_mul_lt_mul_left (Nat.lt_of_lt_of_le (h.2 hne) H)

/-- Divisibility is the only possible equality location, irrespective
of the chosen positive p. -/
theorem sharp_lower_not_dvd (a b n p m r K : Nat)
    (ha : 1≤a) (hb : 1≤b) (hn : 1≤n) (hp : 1≤p)
    (hr : r=a*b) (hK : K=a*(n-1)+1)
    (H : n*K+b*r*p*p≤b*p*(m+r)) :
    K+a*n≤m+a*b ∧ (¬ b∣n → K+a*n<m+a*b) := by
  have h := sharp_lower a b n p m r K ha hb hn hp hr hK H
  rw [hr] at h
  refine ⟨h.1,?_⟩
  intro hd
  apply h.2
  intro he
  exact hd (he ▸ Nat.dvd_mul_right b p)

#print axioms Rounding.right_identity
#print axioms Rounding.left_identity
#print axioms Rounding.convex_cost
#print axioms Rounding.sharp_lower
#print axioms Rounding.sharp_lower_not_dvd

end Rounding


namespace Sharp
open OptimalDeficit

/-- Whole lower bound in the number domain from the two polynomial
inputs: degree-prefix counts by mode and a degree budget at each target. -/
theorem under_balanced_split {J H : Type} (m a b K l : Nat)
    (slots : List J) (labels : List H) (L : J → Nat)
    (w : J → H → Nat) (ds : J → List Nat)
    (ha : 1≤a) (hb : 1≤b) (hn : 1≤labels.length) (hr : slots.length=a*b)
    (hK : K=a*(labels.length-1)+1) (hKm : K≤m)
    (hM : total slots L=m) (bal : ∀ j∈slots, l≤L j ∧ L j≤l+1)
    (hd : ∀ j∈slots, (ds j).length≤b)
    (hprefix : ∀ j∈slots, ∀ t<L j, count (labels.map (w j)) t≤capacity (ds j) t)
    (hweight : ∀ h∈labels, total slots (fun j=>w j h)≤m-K) :
    K+a*labels.length≤m+a*b ∧
       (¬ b ∣ labels.length → K+a*labels.length<m+a*b) := by
  have cap := sum_deficit_full slots labels L w ds b m K hKm hM hd hprefix hweight
  have bound : labels.length*K ≤ b*((slots.map L).map Balanced.g).sum := by
    rw [List.map_map]
    exact cap
  have he := Balanced.rounding_hypothesis l m slots.length b labels.length K
    (slots.map L) hM (List.length_map L) (by
      intro z hz
      obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hz
      exact bal j hj) bound
  exact Rounding.sharp_lower_not_dvd a b labels.length (l/2+1) m slots.length K
    ha hb hn (by omega) hr hK he

#print axioms Sharp.under_balanced_split
end Sharp

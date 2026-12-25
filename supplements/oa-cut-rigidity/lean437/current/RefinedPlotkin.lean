import PlotkinBound

namespace OAPlotkin
open scoped BigOperators
open Finset

variable {ι α β : Type*} [Fintype ι] [Fintype α] [Fintype β] [DecidableEq α]

/-- Number of codewords differing from the distinguished letter at one
coordinate. -/
def differentCount (f : β → α) (a : α) : ℕ :=
  ((univ : Finset β).filter fun x => f x ≠ a).card

/-- A refined column inequality using the actual distinguished-letter
frequency and a Cauchy inequality on the remaining alphabet. -/
theorem column_distinguished (f : β → α) (a : α) :
    (Fintype.card α - 1) * unequalPairs f +
      Fintype.card α * (differentCount f a)^2 ≤
      2 * (Fintype.card α - 1) * Fintype.card β * differentCount f a := by
  classical
  let h := Fintype.card α
  let m := Fintype.card β
  let g := h-1
  let E := (univ : Finset (β × β)).filter fun z => f z.1 = f z.2
  let c := fun v : α => ((univ : Finset β).filter fun b => f b = v).card
  let A := (univ : Finset α).erase a
  let b := differentCount f a
  let S := ∑ v ∈ A, c v ^ 2
  have hg : g+1=h := by
    dsimp [g,h]
    have hp := Fintype.card_pos_iff.mpr ⟨a⟩
    omega
  have hm : (∑ v : α, c v) = m := by
    simpa [c,m] using (sum_card_fiberwise_eq_card_filter (univ : Finset β) (univ : Finset α) f)
  have hE : E.card = ∑ v : α, c v ^ 2 := by
    calc
      _ = ∑ v : α, (E.filter fun z => f z.1 = v).card :=
        card_eq_sum_card_fiberwise (fun _ _ => mem_univ _)
      _ = _ := by
        apply sum_congr rfl
        intro v _
        have he : E.filter (fun z => f z.1 = v) =
            ((univ : Finset β).filter fun b => f b = v) ×ˢ
              ((univ : Finset β).filter fun b => f b = v) := by
          ext z
          simp only [E,mem_filter,mem_univ,true_and,mem_product]
          exact ⟨fun ⟨hh,hh'⟩ => ⟨hh',hh.symm.trans hh'⟩,
            fun ⟨hh,hh'⟩ => ⟨hh.trans hh'.symm,hh⟩⟩
        rw [he,card_product,pow_two]
  have hcb : c a + b = m := by
    simpa [c,b,differentCount,m] using
      (card_filter_add_card_filter_not (s := (univ : Finset β)) (fun v => f v=a))
  have hsum : (∑ v ∈ A, c v) = b := by
    have hh : (∑ v ∈ A, c v) + c a = m := by
      dsimp [A]
      rw [sum_erase_add _ _ (mem_univ a),hm]
    omega
  have split : S + c a ^ 2 = E.card := by
    dsimp [S,A]
    rw [sum_erase_add _ _ (mem_univ a),←hE]
  have hA : A.card = g := by simp [A,g,h]
  have hsq : b^2 ≤ g*S := by
    simpa [hsum, hA, S] using (sum_mul_sq_le_sq_mul_sq (R := ℕ) A 1 c)
  have ht : E.card + unequalPairs f = m^2 := by
    simpa [E, unequalPairs,m,pow_two] using
      (card_filter_add_card_filter_not (s := (univ : Finset (β × β)))
        (fun z => f z.1 = f z.2))
  have H : g * unequalPairs f + g * (c a)^2 + b^2 ≤ g*m^2 := by
    calc
      _ ≤ g * unequalPairs f + g * (c a)^2 + g*S := Nat.add_le_add_left hsq _
      _ = g*(S+c a ^ 2+unequalPairs f) := by ring
      _ = _ := by rw [split,ht]
  have hh : g*m^2 + g*b^2 = g*(c a)^2 + 2*g*m*b := by
    rw [←hcb]
    ring
  change g*unequalPairs f + h*b^2 ≤ 2*g*m*b
  have hc : g*unequalPairs f + h*b^2 + g*(c a)^2 ≤ g*(c a)^2 + 2*g*m*b := by
    calc
      _ = (g*unequalPairs f + g*(c a)^2+b^2) + g*b^2 := by rw [←hg]; ring
      _ ≤ g*m^2 + g*b^2 := Nat.add_le_add_right H _
      _ = _ := hh
  omega

/-- Refined ordered-pair distance bound for a region on which every word has
exactly t differences from a specified reference word. -/
theorem constant_weight_bound (word : β → ι → α) (ref : ι → α) (t : ℕ)
    (hWeight : ∀ b, ((univ : Finset ι).filter fun i => word b i ≠ ref i).card = t) :
    Fintype.card ι * (Fintype.card α - 1) *
        (∑ z : β × β, dist word z.1 z.2) +
      Fintype.card α * (Fintype.card β*t)^2 ≤
      2 * Fintype.card ι * (Fintype.card α - 1) * Fintype.card β ^ 2 * t := by
  classical
  let n := Fintype.card ι
  let h := Fintype.card α
  let m := Fintype.card β
  let g := h-1
  let b := fun i : ι => differentCount (fun v => word v i) (ref i)
  let U := fun i : ι => unequalPairs (fun v => word v i)
  let S := ∑ i : ι, b i ^ 2
  let total := ∑ z : β × β, dist word z.1 z.2
  have ht : total = ∑ i : ι, U i := total_distance_columns word
  have hb : (∑ i : ι, b i) = m*t := by
    calc
      _ = ∑ v : β, ((univ : Finset ι).filter fun i => word v i ≠ ref i).card := by
        simp only [b, differentCount, Finset.card_filter]
        exact sum_comm
      _ = _ := by simp [hWeight,m]
  have H : g*total + h*S ≤ 2*g*m*(m*t) := by
    rw [ht,show S = ∑ i : ι, b i ^ 2 from rfl,mul_sum,mul_sum,←sum_add_distrib,←hb,mul_sum]
    apply sum_le_sum
    intro i _
    exact column_distinguished (fun v => word v i) (ref i)
  have hsq : (m*t)^2 ≤ n*S := by
    simpa [hb,n,S] using (sum_mul_sq_le_sq_mul_sq (R := ℕ) (univ : Finset ι) 1 b)
  change n*g*total+h*(m*t)^2 ≤ 2*n*g*m^2*t
  calc
    _ ≤ n*g*total+h*(n*S) := Nat.add_le_add_left (Nat.mul_le_mul_left h hsq) _
    _ = n*(g*total+h*S) := by ring
    _ ≤ n*(2*g*m*(m*t)) := Nat.mul_le_mul_left _ H
    _ = _ := by ring

/-- Common denominator of the two-region Plotkin estimate. -/
def refinedDen (h nOut : ℕ) : ℕ := h*(h-1)*nOut

/-- Natural numerator of the refined maximum average pair-distance. -/
def refinedCapNum (h nIn nOut t : ℕ) : ℕ :=
  (h-1)^2*nOut*nIn + 2*refinedDen h nOut*t - h^2*t^2

/-- Exact positive-gap numerator, computed by one final natural subtraction.
This definition does not truncate a potentially signed intermediate term. -/
def refinedGapNum (h nIn nOut D t : ℕ) : ℕ :=
  refinedDen h nOut*D + h^2*t^2 - ((h-1)^2*nOut*nIn + 2*refinedDen h nOut*t)

/-- The two-region theorem: arbitrary words with a genuine lower bound on
their full pair distance and a common Hamming weight in the second region.
It gives a meaningful multiplicity bound whenever the gap is positive. -/
theorem two_region_bound_gap {κ : Type*} [Fintype κ]
    (inside : β → ι → α) (outside : β → κ → α) (ref : κ → α) (D t : ℕ)
    (hD : ∀ x y, x ≠ y → D ≤ dist inside x y + dist outside x y)
    (hWeight : ∀ b, ((univ : Finset κ).filter fun i => outside b i ≠ ref i).card = t) :
    Fintype.card β * refinedGapNum (Fintype.card α) (Fintype.card ι)
      (Fintype.card κ) D t ≤ refinedDen (Fintype.card α) (Fintype.card κ)*D := by
  classical
  let n := Fintype.card ι
  let N := Fintype.card κ
  let h := Fintype.card α
  let m := Fintype.card β
  let g := h-1
  let den := refinedDen h N
  let a := h^2*t^2
  let c := den*D
  let u := g^2*N*n+2*den*t
  let P := ∑ z : β × β, dist inside z.1 z.2
  let Q := ∑ z : β × β, dist outside z.1 z.2
  let Z := (univ : Finset β).offDiag
  have hZ : Z.card = m*(m-1) := by simp [Z,m,Nat.mul_sub_left_distrib]
  have hlo : D*m*(m-1) ≤ P+Q := by
    rw [mul_assoc,←hZ,Nat.mul_comm]
    calc
      Z.card*D = ∑ _z ∈ Z, D := by simp
      _ ≤ ∑ z ∈ Z, (dist inside z.1 z.2+dist outside z.1 z.2) :=
        sum_le_sum (fun z hz => hD z.1 z.2 (mem_offDiag.mp hz).2.2)
      _ ≤ ∑ z : β × β, (dist inside z.1 z.2+dist outside z.1 z.2) :=
        sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _ => Nat.zero_le _)
      _ = _ := by rw [sum_add_distrib]
  have hin : h*P ≤ g*n*m^2 := by
    rw [show P = ∑ i : ι, unequalPairs (fun x => inside x i) from total_distance_columns inside, mul_sum]
    calc
      _ ≤ ∑ _i : ι, g*m^2 := sum_le_sum (fun i _ => column_bound (fun x => inside x i))
      _ = _ := by simp [n]; ring
  have hout : N*g*Q+h*(m*t)^2 ≤ 2*N*g*m^2*t :=
    constant_weight_bound outside ref t hWeight
  have hall : den*(P+Q)+a*m^2 ≤ u*m^2 := by
    calc
      _ = (N*g)*(h*P)+h*(N*g*Q+h*(m*t)^2) := by dsimp [den,refinedDen,a,g]; ring
      _ ≤ (N*g)*(g*n*m^2)+h*(2*N*g*m^2*t) :=
        Nat.add_le_add (Nat.mul_le_mul_left _ hin) (Nat.mul_le_mul_left _ hout)
      _ = _ := by dsimp [u,den,refinedDen,g]; ring
  have hc : c*m*(m-1)+a*m^2 ≤ u*m^2 := by
    calc
      _ = den*(D*m*(m-1))+a*m^2 := by dsimp [c]; ring
      _ ≤ den*(P+Q)+a*m^2 := Nat.add_le_add_right (Nat.mul_le_mul_left _ hlo) _
      _ ≤ _ := hall
  change m*(c+a-u) ≤ c
  by_cases hm : m=0
  · simp [hm]
  have hpos : 0<m := by omega
  have hh : m*(c*(m-1)+a*m) ≤ m*(u*m) := by
    calc
      _ = c*m*(m-1)+a*m^2 := by ring
      _ ≤ u*m^2 := hc
      _ = _ := by ring
  have hcancel := Nat.le_of_mul_le_mul_left hh hpos
  by_cases hgap : c+a ≤ u
  · simp [Nat.sub_eq_zero_of_le hgap]
  have h1 : c*(m-1)+c = c*m := by rw [← Nat.mul_succ,show (m-1).succ=m by omega]
  have h2 : (c+a)*m = (c*(m-1)+a*m)+c := by
    rw [Nat.add_mul,←h1]
    ring
  have h3 : m*(c+a-u)+u*m = (c+a)*m := by
    rw [Nat.mul_comm m (c+a-u),←Nat.add_mul,Nat.sub_add_cancel (by omega : u ≤ c+a)]
  omega

end OAPlotkin

#print axioms OAPlotkin.column_distinguished
#print axioms OAPlotkin.constant_weight_bound

#print axioms OAPlotkin.two_region_bound_gap

import OAGeneralRigidity
import OAGeneralPairBound
import OASmallPairBound
import ThreeRigidity

/-! The incidence argument for three errors. The pair-incidence bound is
abstracted so that small fixed k need only establish its combinatorial bound.
No numerical enumeration of alphabet values is used. -/
noncomputable section
open scoped BigOperators
open OAGeneralCuts OAGeneralRigidity Finset
namespace OAThree
universe u
variable {α : Type u} {k : ℕ}

private theorem cap_inequality (hk : 3 ≤ k) :
    6 * (2*k-2).choose (k-1) < 2 * (2*k).choose k := by
  let C := (2*k-2).choose (k-1)
  let B := (2*k-1).choose (k-1)
  let A := (2*k).choose k
  have Cpos : 0 < C := Nat.choose_pos (by omega)
  have h1 := Nat.choose_mul_succ_eq (2*k-2) (k-1)
  have h2 := Nat.add_one_mul_choose_eq (2*k-1) (k-1)
  have e1 : C*(2*k-1) = B*k := by
    simpa [C,B,show 2*k-2+1=2*k-1 by omega,show 2*k-1-(k-1)=k by omega] using h1
  have e2 : 2*k*B = A*k := by
    simpa [B,A,show 2*k-1+1=2*k by omega,show k-1+1=k by omega] using h2
  have e3 : A = 2*B := by
    apply Nat.eq_of_mul_eq_mul_right (show 0 < k by omega)
    simpa [Nat.mul_assoc,Nat.mul_comm,Nat.mul_left_comm] using e2.symm
  have hh : 3*C < A := by
    have h0 : 3*k < 2*(2*k-1) := by omega
    have ht := Nat.mul_lt_mul_of_pos_right h0 Cpos
    have hh : 3*C*k < A*k := by
      calc
        3*C*k < (2*(2*k-1))*C := by simpa [Nat.mul_assoc,Nat.mul_comm,Nat.mul_left_comm] using ht
        _ = 2*(C*(2*k-1)) := by ring
        _ = A*k := by rw [e1,e3]; ring
    exact Nat.lt_of_mul_lt_mul_right hh
  change 6*C < 2*A
  omega

/-- A simple three-edge matrix path supplies three distinct nonzero
entries of the common global residual, all off support, plus two oriented
adjacent joins in the same half-cut. -/
theorem path_cells {T : Word k α → Prop} [Fintype (Code T)] [DecidableEq (Code T)]
    (D : ProjectionInjective T) (R : Word k α → ℤ) (c : Cut k)
    (h : ¬ ThreeRigidity.NoPath (intFlat c T R)) :
    ∃ x y z : Word k α, x ≠ y ∧ x ≠ z ∧ y ≠ z ∧
      R x ≠ 0 ∧ R y ≠ 0 ∧ R z ≠ 0 ∧ ¬ T x ∧ ¬ T y ∧ ¬ T z ∧
      T (mix c.val true y x) ∧ T (mix c.val true z y) := by
  classical
  unfold ThreeRigidity.NoPath at h
  push Not at h
  obtain ⟨a,b,p,q,hab,hbp,hpq,hab',hap',haq',hbp',hbq',hpq',_⟩ := h
  let x := mix c.val true a.val b.val
  let y := mix c.val true b.val p.val
  let z := mix c.val true p.val q.val
  have inj := mix_injective_of_partial D c
  have hxy : x ≠ y := fun he => hab' (congrArg Prod.fst (@inj (a,b) (b,p) he))
  have hxz : x ≠ z := fun he => hap' (congrArg Prod.fst (@inj (a,b) (p,q) he))
  have hyz : y ≠ z := fun he => hbp' (congrArg Prod.fst (@inj (b,p) (p,q) he))
  have hx : ¬ T x := edge_off D c.property a.property b.property (fun e => hab' (Subtype.ext e))
  have hy : ¬ T y := edge_off D c.property b.property p.property (fun e => hbp' (Subtype.ext e))
  have hz : ¬ T z := edge_off D c.property p.property q.property (fun e => hpq' (Subtype.ext e))
  have j1 : mix c.val true y x = b.val := by
    funext i; by_cases hi : i ∈ c.val <;> simp [mix, x,y,hi]
  have j2 : mix c.val true z y = p.val := by
    funext i; by_cases hi : i ∈ c.val <;> simp [mix, y,z,hi]
  exact ⟨x,y,z,hxy,hxz,hyz,hab,hbp,hpq,hx,hy,hz,j1.symm ▸ b.property,j2.symm ▸ p.property⟩

private theorem count_pairs {β : Type*} [DecidableEq β] (s : Finset β) (hc : s.card ≤ 3) :
    ((s ×ˢ s).filter fun p => p.1 ≠ p.2).card ≤ 6 := by
  let f : β → β × β := fun x => (x,x)
  have hinj : Function.Injective f := fun x y h => congrArg Prod.fst h
  have hsub : s.image f ⊆ s ×ˢ s := by
    intro p hp
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hp
    simp [f,hx]
  have hcard := card_image_of_injective s hinj
  have heq : (s ×ˢ s).filter (fun p => p.1 ≠ p.2) = (s ×ˢ s) \ (s.image f) := by
    ext p
    rcases p with ⟨x,y⟩
    simp only [mem_filter,mem_product,mem_sdiff,mem_image,f,Prod.mk.injEq]
    constructor
    · rintro ⟨h,hn⟩
      refine ⟨h,?_⟩
      rintro ⟨z,_,h1,h2⟩
      exact hn (h1.symm.trans h2)
    · rintro ⟨h,hn⟩
      exact ⟨h, fun e => hn ⟨x,h.1,rfl,e⟩⟩
  rw [heq,card_sdiff_of_subset hsub,card_product,hcard]
  have ht : s.card ≤ 3 := hc
  interval_cases h : s.card <;> omega

/-- General incidence closure: pair bound plus k>2 suffice for a balanced
cut without a simple 3-path. -/
theorem exists_good_cut_of_bound [Fintype α] {T : Word k α → Prop}
    [Fintype (Code T)] [DecidableEq (Code T)] (hk : 3 ≤ k)
    (D : ProjectionInjective T) (R : Word k α → ℤ)
    (cap : (univ.filter (fun w : Word k α => R w ≠ 0)).card ≤ 3)
    (pairBound : ∀ x y : Word k α, ¬ T x → ¬ T y →
       (orientedJoins T x y).card ≤ (2*k-2).choose (k-1)) :
    ∃ c : Cut k, ThreeRigidity.NoPath (intFlat c T R) := by
  classical
  by_contra! H
  let F := univ.filter (fun w : Word k α => R w ≠ 0)
  let C := (univ : Finset (Fin (2*k))).powersetCard k
  let P := (F ×ˢ F).filter (fun p => p.1 ≠ p.2)
  let J := P.sigma (fun p => orientedJoins T p.1 p.2)
  have hC (c : Finset (Fin (2*k))) : c ∈ C ↔ c.card = k := by simp [C]
  have hP (x y : Word k α) : (x,y) ∈ P ↔ R x ≠ 0 ∧ R y ≠ 0 ∧ x ≠ y := by
    simp [P,F,and_assoc]
  have hcap : k ≤ (univ : Finset (Fin (2*k))).card := by simp; omega
  obtain ⟨S,_,hS⟩ := exists_subset_card_eq hcap
  obtain ⟨x,y,z,hxy,hxz,hyz,hRx,hRy,hRz,hx,hy,hz,_,_⟩ := path_cells D R ⟨S,hS⟩ (H ⟨S,hS⟩)
  have hF : ({x,y,z} : Finset (Word k α)) = F := by
    apply eq_of_subset_of_card_le
    · intro w hw
      simp only [mem_insert,mem_singleton] at hw
      rcases hw with rfl | rfl | rfl <;> simp [F,hRx,hRy,hRz]
    · simpa [hxy,hxz,hyz,F] using cap
  have off (w : Word k α) (hw : w ∈ F) : ¬ T w := by
    rw [←hF] at hw
    simp only [mem_insert,mem_singleton] at hw
    rcases hw with rfl | rfl | rfl <;> assumption
  have pairs (c : C) : ∃ p q : Word k α × Word k α,
      p ∈ P ∧ q ∈ P ∧ p ≠ q ∧
      c.val ∈ orientedJoins T p.1 p.2 ∧ c.val ∈ orientedJoins T q.1 q.2 := by
    let B : Cut k := ⟨c.val,(hC _).mp c.property⟩
    obtain ⟨u,v,w,huv,huw,hvw,hu,hv,hw,_,_,_,j1,j2⟩ := path_cells D R B (H B)
    refine ⟨(v,u),(w,v),(hP _ _).mpr ⟨hv,hu,huv.symm⟩,
      (hP _ _).mpr ⟨hw,hv,hvw.symm⟩, ?_,
      mem_orientedJoins.mpr ⟨B.property,j1⟩,mem_orientedJoins.mpr ⟨B.property,j2⟩⟩
    exact fun e => hvw (congrArg Prod.fst e)
  choose p q hp hq hpq jp jq using pairs
  let f : C × Bool → J := fun cb =>
    if cb.2 then ⟨⟨p cb.1,cb.1.val⟩,mem_sigma.mpr ⟨hp cb.1,jp cb.1⟩⟩
    else ⟨⟨q cb.1,cb.1.val⟩,mem_sigma.mpr ⟨hq cb.1,jq cb.1⟩⟩
  have hf : Function.Injective f := by
    intro a b he
    have e : a.1 = b.1 := by
      apply Subtype.ext
      have e' := congrArg (fun v : J => v.val.2) he
      cases ha : a.2 <;> cases hb : b.2 <;> simpa [f,ha,hb] using e'
    apply Prod.ext e
    have e' := congrArg (fun v : J => v.val.1) he
    cases ha : a.2 <;> cases hb : b.2
    · rfl
    · exact (hpq a.1 (by simpa [f,ha,hb,←e] using e'.symm)).elim
    · exact (hpq a.1 (by simpa [f,ha,hb,←e] using e')).elim
    · rfl
  have low : 2 * (2*k).choose k ≤ J.card := by
    have h := Fintype.card_le_of_injective f hf
    simpa [C,card_powersetCard,Nat.mul_comm] using h
  have up : J.card ≤ 6*(2*k-2).choose (k-1) := by
    change (P.sigma _).card ≤ _
    rw [card_sigma]
    calc
      ∑ p ∈ P, (orientedJoins T p.1 p.2).card ≤ ∑ _p ∈ P, (2*k-2).choose (k-1) := by
        apply sum_le_sum
        intro p hp
        have hp' := (hP p.1 p.2).mp (by simpa using hp)
        exact pairBound _ _ (off _ (by simp [F,hp'.1])) (off _ (by simp [F,hp'.2.1]))
      _ = P.card * (2*k-2).choose (k-1) := by simp
      _ ≤ _ := Nat.mul_le_mul_right _ (count_pairs F cap)
  exact (not_le_of_gt (cap_inequality hk)) (low.trans up)

/-- The uniform k≥3 case, using the general bound for k≥4 and its
small k=3 endpoint. -/
theorem exists_good_cut [Fintype α] {T : Word k α → Prop}
    [Fintype (Code T)] [DecidableEq (Code T)] (hk : 3 ≤ k)
    (D : ProjectionInjective T) (R : Word k α → ℤ)
    (cap : (univ.filter (fun w : Word k α => R w ≠ 0)).card ≤ 3) :
    ∃ c : Cut k, ThreeRigidity.NoPath (intFlat c T R) := by
  apply exists_good_cut_of_bound hk D R cap
  intro x y hx hy
  by_cases h : 4 ≤ k
  · exact oriented_bound_k_ge_four h D hx hy
  · have hk3 : k = 3 := by omega
    subst k
    exact oriented_bound_k_three D hx hy

end OAThree
#print axioms OAThree.exists_good_cut_of_bound

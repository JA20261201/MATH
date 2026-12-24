import OAK2FinitePatterns
import OAThree
import Mathlib.Tactic.FinCases

noncomputable section
namespace OAK2Transfer
open Finset OAGeneralCuts OAGeneralRigidity OAK2FinitePatterns
universe u
variable {A : Type u}

abbrev AW (A : Type u) := OAGeneralCuts.Word 2 A
def src (x y z : AW A) (s : Cell) : AW A :=
  if s=0 then x else if s=1 then y else z

def kind (x y z : AW A) (i : Position) : Kind := by
  classical
  exact if x i=y i then (if y i=z i then 0 else 1)
    else if x i=z i then 2 else if y i=z i then 3 else 4

theorem label_iff (x y z : AW A) (i : Position) (s t : Cell) :
    label (kind x y z i) s=label (kind x y z i) t ↔
      src x y z s i=src x y z t i := by
  classical
  fin_cases s <;> fin_cases t <;>
    by_cases hxy : x i=y i <;> by_cases hxz : x i=z i <;> by_cases hyz : y i=z i <;>
      simp [kind,label,src,hxy,hxz,hyz,eq_comm] at *

def real (x y z : AW A) (f : Position→Cell) : AW A := fun i => src x y z (f i) i

def enc (x y z : AW A) (f : Position→Cell) : OAK2FinitePatterns.Word :=
  fun i => label (kind x y z i) (f i)

theorem wordEq_iff (x y z : AW A) (f g : Position→Cell) :
    wordEq (enc x y z f) (enc x y z g)=true ↔ real x y z f=real x y z g := by
  simp only [wordEq,Bool.and_eq_true,beq_iff_eq,enc,label_iff]
  constructor
  · intro h; funext i
    rcases h with ⟨⟨⟨h0,h1⟩,h2⟩,h3⟩
    fin_cases i <;> assumption
  · intro h
    exact ⟨⟨⟨congrFun h 0,congrFun h 1⟩,congrFun h 2⟩,congrFun h 3⟩

theorem compatible_real {T : AW A→Prop} (D : ProjectionInjective T)
    (x y z : AW A) (f g : Position→Cell)
    (hf : T (real x y z f)) (hg : T (real x y z g)) :
    compatible (enc x y z f) (enc x y z g)=true := by
  by_cases he : real x y z f=real x y z g
  · simp [compatible,(wordEq_iff x y z f g).2 he]
  · have HH (i j : Position) (hne : i≠j) :
        ¬ (enc x y z f i=enc x y z g i ∧ enc x y z f j=enc x y z g j) := by
      intro h
      apply he
      refine D hf hg {i,j} (by simp [hne]) ?_
      intro l hl
      rcases mem_insert.mp hl with e | e
      · subst l; exact (label_iff x y z i _ _).mp h.1
      · rw [mem_singleton] at e
        subst l; exact (label_iff x y z j _ _).mp h.2
    have h : agreeAtLeastTwo (enc x y z f) (enc x y z g)=false := by
      simpa [agreeAtLeastTwo,beq_iff_eq] using
        And.intro (And.intro (And.intro (And.intro (And.intro
          (HH 0 1 (by decide)) (HH 0 2 (by decide))) (HH 0 3 (by decide)))
          (HH 1 2 (by decide))) (HH 1 3 (by decide))) (HH 2 3 (by decide))
    simp [compatible,h]

theorem off_real {T : AW A→Prop} (x y z : AW A) (f : Position→Cell)
    (hx : ¬T x) (hy : ¬T y) (hz : ¬T z) (hf : T (real x y z f)) :
    offOriginal (kind x y z) (enc x y z f)=true := by
  have hn : ∀ s : Cell, real x y z f ≠ real x y z (fun _=>s) := by
    intro s he
    have ht := he ▸ hf
    fin_cases s <;> simp [real,src] at ht
    · exact hx ht
    · exact hy ht
    · exact hz ht
  have HH (s : Cell) : wordEq (enc x y z f) (word (kind x y z) s)=false := by
    cases h : wordEq (enc x y z f) (word (kind x y z) s)
    · rfl
    · exact ((hn s) ((wordEq_iff x y z f (fun _ => s)).mp h)).elim
  simp [offOriginal,HH]

private def f₁ (c : Fin 3) (o : Order) : Position→Cell :=
  fun i => if left c i then psecond o else pfirst o
private def f₂ (c : Fin 3) (o : Order) : Position→Cell :=
  fun i => if left c i then pthird o else psecond o

/-- Universal transfer of the finite equality-pattern check to arbitrary
alphabets and arbitrary projection-injective supports. -/
theorem no_three_orders {T : AW A→Prop} (D : ProjectionInjective T)
    (x y z : AW A) (hx : ¬T x) (hy : ¬T y) (hz : ¬T z)
    (H : ∀ c : Fin 3, ∃ o : Order,
      T (real x y z (f₁ c o)) ∧ T (real x y z (f₂ c o)) ∧
        real x y z (f₁ c o) ≠ real x y z (f₂ c o)) : False := by
  classical
  choose o ha hb hn using H
  have path (c : Fin 3) : pathOk (kind x y z) c (o c)=true := by
    have hh : wordEq (enc x y z (f₁ c (o c))) (enc x y z (f₂ c (o c)))=false := by
      cases he : wordEq (enc x y z (f₁ c (o c))) (enc x y z (f₂ c (o c)))
      · rfl
      · exact (hn c ((wordEq_iff _ _ _ _ _).mp he)).elim
    change (!wordEq (enc x y z (f₁ c (o c))) (enc x y z (f₂ c (o c))) &&
      offOriginal (kind x y z) (enc x y z (f₁ c (o c))) &&
      offOriginal (kind x y z) (enc x y z (f₂ c (o c))) &&
      compatible (enc x y z (f₁ c (o c))) (enc x y z (f₂ c (o c))))=true
    simp only [hh,off_real x y z _ hx hy hz (ha c),off_real x y z _ hx hy hz (hb c),
      compatible_real D x y z _ _ (ha c) (hb c),Bool.not_false,Bool.and_self]
  have cr (c d : Fin 3) : across (kind x y z) c d (o c) (o d)=true := by
    change (compatible (enc x y z (f₁ c (o c))) (enc x y z (f₁ d (o d))) &&
      compatible (enc x y z (f₁ c (o c))) (enc x y z (f₂ d (o d))) &&
      compatible (enc x y z (f₂ c (o c))) (enc x y z (f₁ d (o d))) &&
      compatible (enc x y z (f₂ c (o c))) (enc x y z (f₂ d (o d))))=true
    simp only [compatible_real D x y z _ _ (ha c) (ha d),
      compatible_real D x y z _ _ (ha c) (hb d),compatible_real D x y z _ _ (hb c) (ha d),
      compatible_real D x y z _ _ (hb c) (hb d),Bool.and_self]
  have hord : ∀ a : Order, a ∈ orders := by decide
  have hp : possible (kind x y z)=true := by
    unfold possible
    apply List.any_eq_true.mpr
    refine ⟨o 0,hord _,?_⟩
    simp only [path 0,Bool.true_and]
    apply List.any_eq_true.mpr
    refine ⟨o 1,hord _,?_⟩
    simp only [path 1,cr 0 1,Bool.true_and]
    apply List.any_eq_true.mpr
    refine ⟨o 2,hord _,?_⟩
    simp [path 2,cr 0 2,cr 1 2]
  have hk : mkPattern (kind x y z 0) (kind x y z 1)
      (kind x y z 2) (kind x y z 3) = kind x y z := by
    funext i; fin_cases i <;> simp [mkPattern]
  have hf := no_pattern (kind x y z 0) (kind x y z 1) (kind x y z 2) (kind x y z 3)
  rw [hk,hp] at hf
  contradiction


private def cut (c : Fin 3) : Cut 2 := by
  let j : Fin 4 := ⟨c.val+1,by omega⟩
  have h : (0 : Fin 4) ≠ j := by
    intro e
    have he := congrArg Fin.val e
    simp [j] at he
  exact ⟨{0,j},by simp [h]⟩

private theorem cut_side (c : Fin 3) (i : Position) :
    i ∈ (cut c).val ↔ left c i = true := by
  fin_cases c <;> fin_cases i <;> decide

private theorem order_complete :
    ∀ s t u : Cell, s ≠ t → s ≠ u → t ≠ u →
      ∃ o : Order, pfirst o=s ∧ psecond o=t ∧ pthird o=u := by decide

theorem exists_good_cut_two [Fintype A] {T : AW A→Prop}
    [Fintype (Code T)] [DecidableEq (Code T)]
    (D : ProjectionInjective T) (R : AW A→ℤ)
    (cap : (univ.filter (fun w => R w ≠ 0)).card ≤ 3) :
    ∃ c : Cut 2, ThreeRigidity.NoPath (intFlat c T R) := by
  classical
  by_contra! H
  obtain ⟨x,y,z,hxy,hxz,hyz,hRx,hRy,hRz,hx,hy,hz,_,_⟩ :=
    OAThree.path_cells D R (cut 0) (H (cut 0))
  let F := univ.filter (fun w : AW A => R w ≠ 0)
  have hF : ({x,y,z} : Finset (AW A)) = F := by
    apply eq_of_subset_of_card_le
    · intro w hw
      simp only [mem_insert,mem_singleton] at hw
      rcases hw with rfl | rfl | rfl <;> simp [F,hRx,hRy,hRz]
    · simpa [hxy,hxz,hyz,F] using cap
  have getSource (w : AW A) (hw : R w≠0) : ∃ s : Cell, src x y z s=w := by
    have hh : w ∈ F := by simp [F,hw]
    rw [←hF] at hh
    simp only [mem_insert,mem_singleton] at hh
    rcases hh with rfl | rfl | rfl
    · exact ⟨0,by simp [src]⟩
    · exact ⟨1,by simp [src]⟩
    · exact ⟨2,by simp [src]⟩
  apply no_three_orders D x y z hx hy hz
  intro c
  have hc := H (cut c)
  unfold ThreeRigidity.NoPath at hc
  push_neg at hc
  obtain ⟨a,b,p,q,hab,hbp,hpq,hab',hap',haq',hbp',hbq',hpq',_⟩ := hc
  let v₁ := mix (cut c).val true a.val b.val
  let v₂ := mix (cut c).val true b.val p.val
  let v₃ := mix (cut c).val true p.val q.val
  have inj := mix_injective_of_partial D (cut c)
  have h12 : v₁ ≠ v₂ := fun he => hab' (congrArg Prod.fst (@inj (a,b) (b,p) he))
  have h13 : v₁ ≠ v₃ := fun he => hap' (congrArg Prod.fst (@inj (a,b) (p,q) he))
  have h23 : v₂ ≠ v₃ := fun he => hbp' (congrArg Prod.fst (@inj (b,p) (p,q) he))
  obtain ⟨s,hs⟩ := getSource v₁ hab
  obtain ⟨t,ht⟩ := getSource v₂ hbp
  obtain ⟨u,hu⟩ := getSource v₃ hpq
  have hst : s≠t := by intro e; subst t; exact h12 (hs.symm.trans ht)
  have hsu : s≠u := by intro e; subst u; exact h13 (hs.symm.trans hu)
  have htu : t≠u := by intro e; subst u; exact h23 (ht.symm.trans hu)
  obtain ⟨o,h1,h2,h3⟩ := order_complete s t u hst hsu htu
  have e1 : real x y z (f₁ c o) = b.val := by
    funext i
    by_cases hi : i ∈ (cut c).val
    · have hi' := (cut_side c i).mp hi
      simp [real,f₁,hi',h2,ht,v₂,mix,hi]
    · have hi' : left c i = false := by
        cases h : left c i with
        | false => rfl
        | true => exact (hi ((cut_side c i).mpr h)).elim
      simp [real,f₁,hi',h1,hs,v₁,mix,hi]
  have e2 : real x y z (f₂ c o) = p.val := by
    funext i
    by_cases hi : i ∈ (cut c).val
    · have hi' := (cut_side c i).mp hi
      simp [real,f₂,hi',h3,hu,v₃,mix,hi]
    · have hi' : left c i = false := by
        cases h : left c i with
        | false => rfl
        | true => exact (hi ((cut_side c i).mpr h)).elim
      simp [real,f₂,hi',h2,ht,v₂,mix,hi]
  exact ⟨o,e1.symm ▸ b.property,e2.symm ▸ p.property,
    fun e => hbp' (Subtype.ext (e1.symm.trans (e.trans e2)))⟩

end OAK2Transfer
#print axioms OAK2Transfer.no_three_orders
#print axioms OAK2Transfer.exists_good_cut_two

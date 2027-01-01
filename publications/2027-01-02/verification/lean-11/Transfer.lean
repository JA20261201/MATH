import Std

namespace GateCover

def bit (x : Bool) : Nat := if x then 1 else 0
def total {I : Type} (xs : List I) (f : I → Nat) : Nat := (xs.map f).sum

private theorem total_add {I : Type} (xs : List I) (f g : I → Nat) :
    total xs (fun i=>f i+g i)=total xs f+total xs g := by
  induction xs with
  | nil => rfl
  | cons i is ih =>
    change f i+g i+total is (fun j=>f j+g j)=f i+total is f+(g i+total is g)
    rw [ih]
    omega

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

private theorem total_ge {I : Type} (xs : List I) (f : I → Nat)
    (h : ∀ i∈xs, 1≤f i) : xs.length≤total xs f := by
  induction xs with
  | nil => exact Nat.le_refl 0
  | cons i is ih =>
    change is.length+1≤f i+total is f
    have H := h i (by simp)
    have HH := ih (fun j hj=>h j (by simp [hj]))
    omega

theorem total_saturates {I : Type} (xs : List I) (f : I → Nat)
    (h : ∀ i∈xs, 1≤f i) (he : total xs f=xs.length) :
    ∀ i∈xs, f i=1 := by
  induction xs with
  | nil => simp
  | cons i is ih =>
    have htail : ∀ j∈is, 1≤f j := fun j hj=>h j (by simp [hj])
    have HG := total_ge is f htail
    have Hi := h i (by simp)
    change f i+total is f=is.length+1 at he
    intro j hj
    rcases List.mem_cons.mp hj with hji | ht
    · subst j
      omega
    · exact ih htail (by omega) j ht

/-- Count hits in a slot by actual Boolean flags across all labels. -/
def hits {q k : Nat} (flag : Fin q → Fin k → Bool) (j : Fin k) : Nat :=
  total (List.finRange q) (fun h=>bit (flag h j))

/-- Double count the actual incidence flags. -/
theorem hit_total {q k : Nat} (flag : Fin q → Fin k → Bool) (a : Nat)
    (ha : ∀ h, total (List.finRange k) (fun j=>bit (flag h j))=a) :
    total (List.finRange k) (hits flag)=q*a := by
  unfold hits
  rw [total_swap]
  have he : (fun h => total (List.finRange k) (fun j=>bit (flag h j))) =
      (fun _ : Fin q=>a) := funext ha
  rw [he,total_const,List.length_finRange]

/-- If every low-incidence slot requires rank at least q minus its
incidence count, and the available rank is at most b=q-1, each slot
has at least one hit. The exact total incidence budget then forces
one hit and exactly rank b at every slot. -/
theorem cover_saturation (a b : Nat)
    (flag : Fin (b+1) → Fin ((b+1)*a) → Bool)
    (R : Fin ((b+1)*a) → Nat)
    (ha : ∀ h, total (List.finRange ((b+1)*a)) (fun j=>bit (flag h j))=a)
    (hr : ∀ j, R j≤b)
    (hlow : ∀ j, hits flag j≤1 → b+1-hits flag j≤R j) :
    ∀ j, hits flag j=1 ∧ R j=b := by
  have hpos : ∀ j, 1≤hits flag j := by
    intro j
    by_cases hz : hits flag j=0
    · have H := hlow j (by omega)
      have HH := hr j
      omega
    · omega
  have he := hit_total flag a ha
  have he' : total (List.finRange ((b+1)*a)) (hits flag)=
      (List.finRange ((b+1)*a)).length := by
    simpa using he
  have hsat := total_saturates (List.finRange ((b+1)*a)) (hits flag)
    (fun j _=>hpos j) he'
  intro j
  have H := hsat j (List.mem_finRange j)
  have HH := hlow j (by omega)
  have HR := hr j
  exact ⟨H,by omega⟩

#print axioms GateCover.total_swap
#print axioms GateCover.total_saturates
#print axioms GateCover.hit_total
#print axioms GateCover.cover_saturation
end GateCover

namespace RadicalLists
open GateCover

def miss {q k : Nat} (flag : Fin q → Fin k → Bool) (h : Fin q) : List (Fin k) :=
  (List.finRange k).filter (fun j=> !(flag h j))

theorem miss_mem {q k : Nat} (flag : Fin q → Fin k → Bool) (h : Fin q) (j : Fin k) :
    j∈miss flag h ↔ flag h j=false := by
  simp [miss]

theorem complement_count {I : Type} (xs : List I) (f : I → Bool) :
    (xs.filter (fun i=> !(f i))).length+total xs (fun i=>bit (f i))=xs.length := by
  induction xs with
  | nil => rfl
  | cons i is ih =>
    cases h : f i <;> simp [h,total,bit] at ih ⊢ <;> omega

theorem miss_length {q k : Nat} (flag : Fin q → Fin k → Bool) (a : Nat)
    (ha : ∀ h, total (List.finRange k) (fun j=>bit (flag h j))=a) (h : Fin q) :
    (miss flag h).length+a=k := by
  have H := complement_count (List.finRange k) (flag h)
  simpa [miss,ha h] using H

theorem miss_equal {q k : Nat} (flag : Fin q → Fin k → Bool) (a : Nat)
    (ha : ∀ h, total (List.finRange k) (fun j=>bit (flag h j))=a) (h g : Fin q) :
    (miss flag h).length=(miss flag g).length := by
  have H := miss_length flag a ha h
  have HH := miss_length flag a ha g
  omega

private theorem bit_positive {I : Type} (xs : List I) (f : I → Bool)
    (h : 0<total xs (fun i=>bit (f i))) : ∃ i∈xs, f i=true := by
  induction xs with
  | nil => simp [total] at h
  | cons i is ih =>
    by_cases hi : f i=true
    · exact ⟨i,by simp,hi⟩
    · have hf := Bool.eq_false_of_ne_true hi
      have H : 0<total is (fun j=>bit (f j)) := by
        simpa [total,bit,hf] using h
      obtain ⟨j,hj,hf'⟩ := ih H
      exact ⟨j,by simp [hj],hf'⟩

private theorem bit_one_le {I : Type} (xs : List I) (f : I → Bool)
    (i : I) (hi : i∈xs) (hf : f i=true) : 1≤total xs (fun j=>bit (f j)) := by
  induction xs with
  | nil => simp at hi
  | cons j js ih =>
    change 1≤bit (f j)+total js (fun j=>bit (f j))
    rcases List.mem_cons.mp hi with he | ht
    · subst j
      simp [bit,hf]
    · have H := ih ht
      omega

private theorem bit_two_le {I : Type} (xs : List I) (f : I → Bool)
    (i j : I) (hi : i∈xs) (hj : j∈xs) (hne : i≠j)
    (hf : f i=true) (hg : f j=true) : 2≤total xs (fun t=>bit (f t)) := by
  induction xs with
  | nil => simp at hi
  | cons t ts ih =>
    change 2≤bit (f t)+total ts (fun t=>bit (f t))
    rcases List.mem_cons.mp hi with he | ht
    · subst t
      have H := bit_one_le ts f j ((List.mem_cons.mp hj).resolve_left (Ne.symm hne)) hg
      rw [show bit (f i)=1 by simp [bit,hf]]
      omega
    · rcases List.mem_cons.mp hj with he | hu
      · subst t
        have H := bit_one_le ts f i ht hf
        rw [show bit (f j)=1 by simp [bit,hg]]
        omega
      · have H := ih ht hu
        omega

theorem hit_in_miss {q k : Nat} (flag : Fin q → Fin k → Bool) (a : Nat)
    (ha : ∀ h, total (List.finRange k) (fun j=>bit (flag h j))=a) (h g : Fin q)
    (ha0 : 0<a) (hne : h≠g) (hs : ∀ j, hits flag j=1) :
    ∃ j, flag h j=true ∧ j∈miss flag g := by
  have H : 0<total (List.finRange k) (fun j=>bit (flag h j)) := by rw [ha h]; exact ha0
  obtain ⟨j,_,hj⟩ := bit_positive (List.finRange k) (flag h) H
  refine ⟨j,hj,(miss_mem flag g j).mpr ?_⟩
  by_cases he : flag g j=true
  · have HH := bit_two_le (List.finRange q) (fun t=>flag t j) h g
      (List.mem_finRange h) (List.mem_finRange g) hne hj he
    change 2≤hits flag j at HH
    have J := hs j
    omega
  · exact Bool.eq_false_of_ne_true he

theorem nonhit_labels_length {q k : Nat} (flag : Fin q → Fin k → Bool) (j : Fin k) :
    ((List.finRange q).filter (fun h=> !(flag h j))).length+hits flag j=q := by
  simpa [hits] using complement_count (List.finRange q) (fun h=>flag h j)

theorem lift_word {J X B : Type} [Nonempty X] (js : List J) (nd : js.Nodup)
    (w : List B) (hw : w.length=js.length)
    (R : J → X → B) (U : J → X → Prop)
    (surj : ∀ j∈js, ∀ z, ∃ x, U j x ∧ R j x=z) :
    ∃ x : J → X, (∀ j∈js, U j (x j)) ∧ js.map (fun j=>R j (x j))=w := by
  classical
  induction js generalizing w with
  | nil =>
    cases w with
    | nil => exact ⟨fun _=>Classical.choice (inferInstance : Nonempty X),by simp⟩
    | cons z zs => simp at hw
  | cons j js ih =>
    cases w with
    | nil => simp at hw
    | cons z zs =>
      have H := List.nodup_cons.mp nd
      obtain ⟨v,hv,hR⟩ := surj j (by simp) z
      obtain ⟨x,hx,hmap⟩ := ih H.2 zs (by simpa using hw)
        (fun i hi t=>surj i (by simp [hi]) t)
      let y := fun i=>if i=j then v else x i
      have hy : ∀ i∈js, y i=x i := by
        intro i hi
        have hn : i≠j := fun he=>H.1 (he ▸ hi)
        simp [y,hn]
      refine ⟨y,?_,?_⟩
      · intro i hi
        rcases List.mem_cons.mp hi with he | ht
        · subst i
          simpa [y] using hv
        · rw [hy i ht]
          exact hx i ht
      · simp only [List.map_cons]
        have hh : y j=v := by simp [y]
        rw [hh,hR]
        congr 1
        rw [← hmap]
        apply List.map_congr_left
        intro i hi
        rw [hy i hi]

#print axioms RadicalLists.miss_mem
#print axioms RadicalLists.complement_count
#print axioms RadicalLists.miss_length
#print axioms RadicalLists.miss_equal
#print axioms RadicalLists.hit_in_miss
#print axioms RadicalLists.nonhit_labels_length
#print axioms RadicalLists.lift_word
end RadicalLists



namespace Dual
open Lean.Grind

variable {F : Type} [Field F]

abbrev Vec (F : Type) (d : Nat) := Fin d → F

def add {d : Nat} (u v : Vec F d) : Vec F d := fun p => u p + v p

def scale {d : Nat} (a : F) (v : Vec F d) : Vec F d := fun p => a*v p

/-- Explicit additivity and homogeneity, without a rank assumption. -/
structure Linear {d : Nat} (ell : Vec F d → F) : Prop where
  add : ∀ u v, ell (Dual.add u v) = ell u + ell v
  scale : ∀ a v, ell (Dual.scale a v) = a*ell v

structure Subspace {d : Nat} (W : Vec F d → Prop) : Prop where
  zero : W (fun _ => 0)
  add : ∀ u v, W u → W v → W (Dual.add u v)
  scale : ∀ a v, W v → W (Dual.scale a v)

def Supported {d : Nat} (S : List (Fin d)) (v : Vec F d) : Prop :=
  ∀ p, p ∉ S → v p = 0

theorem linear_zero {d : Nat} (ell : Vec F d → F) (h : Linear ell) :
    ell (fun _ => 0) = 0 := by
  have he := h.scale (0:F) (fun _ => 0)
  have hz : scale (0:F) (fun _ : Fin d => 0) = fun _ => 0 := by
    funext p
    simp [scale,Semiring.zero_mul]
  rw [hz,Semiring.zero_mul] at he
  exact he

/-- Remove the chosen pivot coordinate using a multiple of one vector.
The other coordinates keep the same original index type. -/
def eliminate {d : Nat} (p : Fin d) (u z : Vec F d) : Vec F d :=
  add z (scale (-(z p*(u p)⁻¹)) u)

theorem eliminate_pivot {d : Nat} (p : Fin d) (u z : Vec F d)
    (hp : u p ≠ 0) : eliminate p u z p = 0 := by
  have hi := Field.inv_mul_cancel hp
  change z p + -(z p*(u p)⁻¹)*u p = 0
  grind

theorem eliminate_support {d : Nat} (S : List (Fin d)) (p : Fin d)
    (u z : Vec F d) (hp : u p ≠ 0)
    (hu : Supported S u) (hz : Supported S z) :
    Supported (S.erase p) (eliminate p u z) := by
  intro i hi
  by_cases he : i=p
  · subst i
    exact eliminate_pivot p u z hp
  · have hn : i ∉ S := fun hm => hi ((List.mem_erase_of_ne he).mpr hm)
    change z i + -(z p*(u p)⁻¹)*u i = 0
    rw [hz i hn,hu i hn,Semiring.mul_zero]
    grind

theorem eliminate_dual {d : Nat} (p : Fin d) (u z : Vec F d)
    (ell : Vec F d → F) (hlin : Linear ell) (hu : ell u = 0) :
    ell (eliminate p u z) = ell z := by
  unfold eliminate
  rw [hlin.add,hlin.scale,hu,Semiring.mul_zero]
  grind

theorem eliminate_closed {d : Nat} (W : Vec F d → Prop) (hW : Subspace W)
    (p : Fin d) (u z : Vec F d) (hu : W u) (hz : W z) :
    W (eliminate p u z) :=
  hW.add z _ hz (hW.scale _ u hu)

theorem eliminate_restore {d : Nat} (W : Vec F d → Prop) (hW : Subspace W)
    (p : Fin d) (u z : Vec F d) (hu : W u) (hz : W (eliminate p u z)) :
    W z := by
  have he : add (eliminate p u z) (scale (z p*(u p)⁻¹) u) = z := by
    funext i
    change z i + -(z p*(u p)⁻¹)*u i + (z p*(u p)⁻¹)*u i = z i
    grind
  rw [← he]
  exact hW.add _ _ hz (hW.scale _ u hu)

/-- Eliminate a pivot at each induction step. The list S of available
coordinates actually decreases in length by one. Equality gives
containment of every vector supported on S in the supplied subspace. -/
theorem supported_capacity_full {H : Type} [DecidableEq H] {d : Nat}
    (hs : List H) (hn : hs.Nodup)
    (S : List (Fin d)) (hS : S.Nodup)
    (v : H → Vec F d) (ell : H → Vec F d → F)
    (hlin : ∀ i ∈ hs, Linear (ell i))
    (hb : ∀ i ∈ hs, ∀ j ∈ hs, ell i (v j) = if i=j then 1 else 0)
    (hSupp : ∀ i ∈ hs, Supported S (v i))
    (W : Vec F d → Prop) (hW : Subspace W)
    (hmem : ∀ i ∈ hs, W (v i)) :
    hs.length ≤ S.length ∧
      (hs.length=S.length → ∀ z, Supported S z → W z) := by
  induction hs generalizing S v with
  | nil =>
    constructor
    · simp
    · intro he z hz
      have hnil : S=[] := List.length_eq_zero_iff.mp he.symm
      subst S
      have hz' : z = fun _ => 0 := by
        funext p
        exact hz p (by simp)
      rw [hz']
      exact hW.zero
  | cons i rest ih =>
    have hi : i ∈ i::rest := by simp
    have hn' := List.nodup_cons.mp hn
    have hlin_i := hlin i hi
    have hvi : ell i (v i)=1 := by simpa using hb i hi i hi
    have hp : ∃ p ∈ S, v i p ≠ 0 := by
      apply Classical.byContradiction
      intro h
      have hzero : v i = fun _ => 0 := by
        funext p
        by_cases hm : p ∈ S
        · apply Classical.byContradiction
          intro hne
          exact h ⟨p,hm,hne⟩
        · exact hSupp i hi p hm
      rw [hzero,linear_zero _ hlin_i] at hvi
      exact Field.zero_ne_one hvi
    obtain ⟨p,hpS,hpv⟩ := hp
    let w := fun j => eliminate p (v i) (v j)
    have hrest (j : H) (hj : j ∈ rest) : j ∈ i::rest := by simp [hj]
    have hlin' : ∀ j ∈ rest, Linear (ell j) := fun j hj => hlin j (hrest j hj)
    have hb' : ∀ j ∈ rest, ∀ k ∈ rest, ell j (w k) = if j=k then 1 else 0 := by
      intro j hj k hk
      have hji : j ≠ i := fun he => hn'.1 (he ▸ hj)
      have hz : ell j (v i)=0 := by simpa [hji] using hb j (hrest j hj) i hi
      exact (eliminate_dual p (v i) (v k) (ell j) (hlin' j hj) hz).trans
        (hb j (hrest j hj) k (hrest k hk))
    have hSupp' : ∀ j ∈ rest, Supported (S.erase p) (w j) := by
      intro j hj
      exact eliminate_support S p (v i) (v j) hpv (hSupp i hi) (hSupp j (hrest j hj))
    have hmem' : ∀ j ∈ rest, W (w j) := by
      intro j hj
      exact eliminate_closed W hW p (v i) (v j) (hmem i hi) (hmem j (hrest j hj))
    obtain ⟨hcap,hfull⟩ := ih hn'.2 (S.erase p) (hS.erase p) w hlin' hb' hSupp' hmem'
    have hlen := List.length_erase_of_mem hpS
    have hpos : 0 < S.length := List.length_pos_of_mem hpS
    constructor
    · simp only [List.length_cons]
      omega
    · intro he z hz
      have he' : rest.length = (S.erase p).length := by
        simp only [List.length_cons] at he
        omega
      have hzw := hfull he' (eliminate p (v i) z)
        (eliminate_support S p (v i) z hpv (hSupp i hi) hz)
      exact eliminate_restore W hW p (v i) z (hmem i hi) hzw

theorem biorthogonal_capacity {H : Type} [DecidableEq H] {d : Nat}
    (hs : List H) (hn : hs.Nodup)
    (v : H → Vec F d) (ell : H → Vec F d → F)
    (hlin : ∀ i ∈ hs, Linear (ell i))
    (hb : ∀ i ∈ hs, ∀ j ∈ hs, ell i (v j) = if i=j then 1 else 0) :
    hs.length ≤ d := by
  have hSupp : ∀ i ∈ hs, Supported (List.finRange d) (v i) := by
    intro i _ p hp
    exact False.elim (hp (List.mem_finRange p))
  have hW : Subspace (fun _ : Vec F d => True) :=
    ⟨True.intro,fun _ _ _ _ => True.intro,fun _ _ _ => True.intro⟩
  have hc := (supported_capacity_full hs hn (List.finRange d) (List.nodup_finRange d)
    v ell hlin hb hSupp _ hW (fun _ _ => True.intro)).1
  simpa using hc

theorem biorthogonal_full {H : Type} [DecidableEq H] {d : Nat}
    (hs : List H) (hn : hs.Nodup)
    (v : H → Vec F d) (ell : H → Vec F d → F)
    (hlin : ∀ i ∈ hs, Linear (ell i))
    (hb : ∀ i ∈ hs, ∀ j ∈ hs, ell i (v j) = if i=j then 1 else 0)
    (he : hs.length=d) (W : Vec F d → Prop) (hW : Subspace W)
    (hmem : ∀ i ∈ hs, W (v i)) : ∀ z, W z := by
  have hSupp (z : Vec F d) : Supported (List.finRange d) z := by
    intro p hp
    exact False.elim (hp (List.mem_finRange p))
  have H := supported_capacity_full hs hn (List.finRange d) (List.nodup_finRange d)
    v ell hlin hb (fun i _ => hSupp (v i)) W hW hmem
  exact fun z => H.2 (by simpa using he) z (hSupp z)

#print axioms Dual.linear_zero
#print axioms Dual.eliminate_pivot
#print axioms Dual.eliminate_support
#print axioms Dual.eliminate_dual
#print axioms Dual.eliminate_closed
#print axioms Dual.eliminate_restore
#print axioms Dual.supported_capacity_full
#print axioms Dual.biorthogonal_capacity
#print axioms Dual.biorthogonal_full

end Dual


namespace FixedCoefficient
open Lean.Grind
variable {C Y F : Type} [Field F]

/-- Actual finite row evaluation; lists may repeat components. -/
def sum (cs : List C) (s : C → Y → F) (v : C → F) (y : Y) : F :=
  (cs.map (fun c => s c y * v c)).sum

/-- No representation of the target row can omit the distinguished component. -/
def Essential (cs : List C) (s : C → Y → F) (c : C) (p : Y → F) : Prop :=
  ∀ v : C → F, v c = 0 → (∀ y, sum cs s v y = p y) → False

theorem sum_sub (cs : List C) (s : C → Y → F) (u v : C → F) (t : F) (y : Y) :
    sum cs s (fun c => u c - t * v c) y =
      sum cs s u y - t * sum cs s v y := by
  induction cs with
  | nil => simp [sum]; grind
  | cons c cs ih =>
    change s c y * (u c - t * v c) + sum cs s (fun c => u c - t * v c) y =
      (s c y * u c + sum cs s u y) - t * (s c y * v c + sum cs s v y)
    rw [ih]
    grind

/-- Essentiality forces the distinguished coefficient to be a
fixed multiple of the target scalar in every scaled representation. -/
theorem scale_at (cs : List C) (s : C → Y → F) (c : C) (p : Y → F)
    (u : C → F) (he : Essential cs s c p)
    (hu : ∀ y, sum cs s u y = p y) :
    u c ≠ 0 ∧ ∀ (v : C → F) (t : F),
      (∀ y, sum cs s v y = p y * t) → v c = u c * t := by
  refine ⟨fun h => he u h hu, ?_⟩
  intro v t hv
  let w : C → F := fun d => v d - t * u d
  have hw : ∀ y, sum cs s w y = 0 := by
    intro y
    change sum cs s (fun d => v d - t * u d) y = 0
    rw [sum_sub, hv y, hu y]
    grind
  apply Classical.byContradiction
  intro h
  have hne : w c ≠ 0 := by
    intro hz
    change v c - t * u c = 0 at hz
    apply h
    grind
  let z : C → F := fun d => u d - (u c / w c) * w d
  have hz : z c = 0 := by
    change u c - (u c / w c) * w c = 0
    grind
  have hzsum : ∀ y, sum cs s z y = p y := by
    intro y
    change sum cs s (fun d => u d - (u c / w c) * w d) y = p y
    rw [sum_sub, hu y, hw y]
    grind
  exact he z hz hzsum

#print axioms FixedCoefficient.sum_sub
#print axioms FixedCoefficient.scale_at
end FixedCoefficient


namespace Capacity
open Lean.Grind RadicalLists GateCover FixedCoefficient
variable {F : Type} [Field F] {q k n m : Nat}

abbrev X (F : Type) (n : Nat) := Fin n → F
abbrev Args (F : Type) (k n : Nat) := Fin k → X F n

/-- Scalar rows, first-order coordinate maps and top-degree readouts.
A readout accepts an ordered list, not an unordered set of factors. -/
structure Data (F : Type) (q k n m : Nat) where
  label : Fin q → Fin n
  flag : Fin q → Fin k → Bool
  dim : Fin m → Nat
  s : Fin k → Fin m → X F n → F
  R : (c : Fin m) → Fin k → X F n → Dual.Vec F (dim c)
  L : (c : Fin m) → Fin q → List (Dual.Vec F (dim c)) → F

namespace Data
variable (A : Data F q k n m)

def U (j : Fin k) (x : X F n) : Prop := ∀ c, A.s j c x = 0
def onSlots (h : Fin q) := (List.finRange k).filter (A.flag h)
def off (h : Fin q) := miss A.flag h
def rows (h : Fin q) (c : Fin m) (y : Args F k n) : F :=
  ((A.onSlots h).map (fun j => A.s j c (y j))).prod
def target (h i : Fin q) (y : Args F k n) : F :=
  ((A.onSlots h).map (fun j => y j (A.label i))).prod
def valid (h : Fin q) (x : Args F k n) : Prop := ∀ j∈A.off h, A.U j (x j)
def value (h i : Fin q) (x : Args F k n) : F :=
  ((A.off h).map (fun j => x j (A.label i))).prod
def word (h : Fin q) (x : Args F k n) (c : Fin m) :=
  (A.off h).map (fun j => A.R c j (x j))
def coef (h i : Fin q) (x : Args F k n) (c : Fin m) :=
  A.L c i (A.word h x c)
def indispensable (h : Fin q) (c : Fin m) :=
  Essential (List.finRange m) (A.rows h) c (A.target h h)

/-- Evaluation on all tests having joint radical inputs on the non-hits.
The left side is expanded in components and the right side is diagonal. -/
def Tests : Prop := ∀ h i x, A.valid h x → ∀ y,
    FixedCoefficient.sum (List.finRange m) (A.rows h) (A.coef h i x) y =
      A.target h i y * A.value h i x

/-- Coordinate version of the clean-intersection hypothesis.
Off-hit coordinates can be prescribed independently on the joint kernel. -/
def Clean : Prop := ∀ j h, A.flag h j=false → ∃ x, A.U j x ∧
  ∀ g, x (A.label g) = if g=h then 1 else 0

def HitsVanish : Prop := ∀ h j, A.flag h j=true → ∀ x, A.U j x → x (A.label h)=0

/-- The ordinary linearity hypotheses on the scalar and radical maps and
on each insertion into a top-degree readout, only at the length used. -/
structure Laws (c : Fin m) : Prop where
  scalar : ∀ j d, Dual.Linear (A.s j d)
  radical : ∀ j l, Dual.Linear (fun x => A.R c j x l)
  insertion : ∀ h (left right : List (Dual.Vec F (A.dim c))),
    left.length+1+right.length=(A.off h).length →
    Dual.Linear (fun z => A.L c h (left ++ z :: right))

theorem normal (clean : A.Clean) (h : Fin q) :
    ∃ x, A.valid h x ∧ ∀ j∈A.off h, x j (A.label h)=1 := by
  have hh : ∀ j, ∃ z : X F n, j∈A.off h → A.U j z ∧ z (A.label h)=1 := by
    intro j
    by_cases v : j∈A.off h
    · obtain ⟨z,hz,he⟩ := clean j h ((miss_mem A.flag h j).mp v)
      exact ⟨z,fun _ => ⟨hz,by simpa using he h⟩⟩
    · exact ⟨fun _ => 0,fun hv => False.elim (v hv)⟩
  exact ⟨fun j => Classical.choose (hh j),
    fun j hj => (Classical.choose_spec (hh j) hj).1,
    fun j hj => (Classical.choose_spec (hh j) hj).2⟩

private theorem ones {I : Type} (xs : List I) (f : I → F) (h : ∀ j ∈ xs, f j=1) :
    (xs.map f).prod=1 := by
  induction xs with
  | nil => rfl
  | cons j js ih =>
    rw [List.map_cons,List.prod_cons,h j (by simp),ih (fun i hi => h i (by simp [hi]))]
    grind

private theorem prod_split (xs ys : List F) : (xs ++ ys).prod = xs.prod * ys.prod := by
  induction xs with
  | nil => simp [Semiring.one_mul]
  | cons a l ih =>
    simp only [List.cons_append,List.prod_cons,ih,Semiring.mul_assoc]

theorem fixed_read (test : A.Tests) (clean : A.Clean)
    (h : Fin q) (c : Fin m) (ess : A.indispensable h c) :
    ∃ u : F, u≠0 ∧ ∀ x, A.valid h x → A.coef h h x c = u * A.value h h x := by
  obtain ⟨x,hx,x1⟩ := A.normal clean h
  have vx : A.value h h x = 1 := ones _ (fun j => x j (A.label h)) x1
  have eq : ∀ y, FixedCoefficient.sum (List.finRange m) (A.rows h) (A.coef h h x) y
      = A.target h h y := by
    intro y
    rw [test h h x hx y,vx,Semiring.mul_one]
  obtain ⟨nz,uni⟩ := scale_at _ _ _ _ _ ess eq
  exact ⟨_,nz,fun z hz => uni _ _ (test h h z hz)⟩

theorem image_space (c : Fin m) (linear : A.Laws c) (j : Fin k) :
    Dual.Subspace (fun z => ∃ x, A.U j x ∧ A.R c j x=z) := by
  constructor
  · refine ⟨fun _ => 0, fun i => Dual.linear_zero _ (linear.scalar j i),?_⟩
    funext l
    exact Dual.linear_zero _ (linear.radical j l)
  · rintro u v ⟨x,hx,rfl⟩ ⟨y,hy,rfl⟩
    refine ⟨Dual.add x y,?_,?_⟩
    · intro i
      rw [(linear.scalar j i).add,hx i,hy i]; grind
    · funext l
      exact (linear.radical j l).add x y
  · rintro a u ⟨x,hx,rfl⟩
    refine ⟨Dual.scale a x,?_,?_⟩
    · intro i
      rw [(linear.scalar j i).scale,hx i]; grind
    · funext l
      exact (linear.radical j l).scale a x

end Data
end Capacity


namespace Capacity.Data
open Lean.Grind RadicalLists GateCover FixedCoefficient
variable {F : Type} [Field F] {q k n m : Nat} (A : Data F q k n m)

omit [Field F] in
theorem off_nd (h : Fin q) : (A.off h).Nodup :=
  List.filter_sublist.nodup (List.nodup_finRange k)

private theorem one_change {I : Type} [DecidableEq I] (xs : List I) (i : I) (hi : i∉xs)
    {X' Y : Type} (R : I → X' → Y) (x : I → X') (u : X') :
    xs.map (fun j => R j (if j=i then u else x j)) = xs.map (fun j => R j (x j)) := by
  apply List.map_congr_left
  intro j hj
  have ne : j≠i := by intro e; exact hi (e ▸ hj)
  simp [ne]

/-- Free a single non-hit in an actual normalized word.
The resulting linear functional detects that label on the joint kernel. -/
theorem detector (test : A.Tests) (clean : A.Clean)
    (c : Fin m) (linear : A.Laws c)
    (h : Fin q) (ess : A.indispensable h c) (j : Fin k) (offj : A.flag h j=false) :
    ∃ l : Dual.Vec F (A.dim c) → F, Dual.Linear l ∧
      ∀ y, A.U j y → l (A.R c j y)=y (A.label h) := by
  obtain ⟨s,ns,eq⟩ := A.fixed_read test clean h c ess
  obtain ⟨x,hx,x1⟩ := A.normal clean h
  obtain ⟨us,vs,parts⟩ := List.append_of_mem ((miss_mem A.flag h j).mpr offj)
  change A.off h = us ++ j::vs at parts
  have nd := A.off_nd h
  rw [parts] at nd
  have N := List.nodup_append.mp nd
  have nu : j∉us := fun m => N.2.2 j m j (by simp) rfl
  have nv : j∉vs := (List.nodup_cons.mp N.2.1).1
  let left := us.map (fun i => A.R c i (x i))
  let right := vs.map (fun i => A.R c i (x i))
  let read := fun z => A.L c h (left ++ z::right)
  have lin : Dual.Linear read := by
    apply linear.insertion h left right
    simp only [left,right,List.length_map,parts,List.length_append,List.length_cons]
    omega
  refine ⟨fun z => s⁻¹ * read z,?_,?_⟩
  · constructor
    · intro u v
      rw [lin.add]; grind
    · intro a u
      rw [lin.scale]; grind
  intro y hy
  let z := fun i => if i=j then y else x i
  have hz : A.valid h z := by
    intro i hi
    by_cases e : i=j
    · subst i; simpa [z] using hy
    · simpa [z,e] using hx i hi
  have wordEq : A.coef h h z c = read (A.R c j y) := by
    unfold coef word
    rw [parts,List.map_append,List.map_cons]
    have changeU := one_change us j nu (A.R c) x y
    have changeV := one_change vs j nv (A.R c) x y
    unfold z
    rw [changeU,changeV,ite_eq_left (rfl : j=j)]
  have valEq : A.value h h z = y (A.label h) := by
    have hu : ∀ i ∈ us, z i (A.label h)=1 := by
      intro i hm
      have ne : i≠j := by intro e; exact nu (e ▸ hm)
      simpa [z,ne] using x1 i (by rw [parts]; simp [hm])
    have hv : ∀ i ∈ vs, z i (A.label h)=1 := by
      intro i hm
      have ne : i≠j := by intro e; exact nv (e ▸ hm)
      simpa [z,ne] using x1 i (by rw [parts]; simp [hm])
    unfold value
    rw [parts,List.map_append,List.map_cons,prod_split,List.prod_cons,
      ones us _ hu,ones vs _ hv,Semiring.one_mul,Semiring.mul_one]
    simp [z]
  have H := eq z hz
  rw [wordEq,valEq] at H
  change s⁻¹ * read (A.R c j y) = y (A.label h)
  rw [H]
  have inv := Field.mul_inv_cancel ns
  grind

def misses (j : Fin k) : List (Fin q) :=
  (List.finRange q).filter (fun h => !(A.flag h j))

theorem slot_duals (test : A.Tests) (clean : A.Clean)
    (c : Fin m) (linear : A.Laws c) (ess : ∀ h, A.indispensable h c) (j : Fin k) :
    (A.misses j).length ≤ A.dim c ∧
    ((A.misses j).length=A.dim c → ∀ w, ∃ y, A.U j y ∧ A.R c j y=w) := by
  classical
  have existsD : ∀ h, ∃ l : Dual.Vec F (A.dim c) → F,
      h∈A.misses j → Dual.Linear l ∧ ∀ y, A.U j y → l (A.R c j y)=y (A.label h) := by
    intro h
    by_cases hh : h∈A.misses j
    · obtain ⟨l,dl⟩ := A.detector test clean c linear h (ess h) j (by simpa [misses] using hh)
      exact ⟨l,fun _ => dl⟩
    · exact ⟨fun _ => 0,fun he => False.elim (hh he)⟩
  have existsV : ∀ h, ∃ y, h∈A.misses j → A.U j y ∧
      ∀ i, y (A.label i) = if i=h then (1:F) else 0 := by
    intro h
    by_cases hh : h∈A.misses j
    · obtain ⟨v,hv⟩ := clean j h (by simpa [misses] using hh)
      exact ⟨v,fun _ => hv⟩
    · exact ⟨fun _ => 0,fun he => False.elim (hh he)⟩
  let v := fun h => Classical.choose (existsV h)
  let z := fun h => A.R c j (v h)
  let l := fun h => Classical.choose (existsD h)
  have hv := fun h => Classical.choose_spec (existsV h)
  have hl := fun h => Classical.choose_spec (existsD h)
  have nd : (A.misses j).Nodup := List.filter_sublist.nodup (List.nodup_finRange q)
  have lin : ∀ h∈A.misses j, Dual.Linear (l h) := fun h hh => (hl h hh).1
  have dual : ∀ i∈A.misses j, ∀ h∈A.misses j, l i (z h)=if i=h then 1 else 0 := by
    intro i hi h hh
    exact ((hl i hi).2 (v h) (hv h hh).1).trans ((hv h hh).2 i)
  refine ⟨Dual.biorthogonal_capacity _ nd z l lin dual,?_⟩
  intro eq
  exact Dual.biorthogonal_full _ nd z l lin dual eq _ (A.image_space c linear j)
    (fun h hh => ⟨v h,(hv h hh).1,rfl⟩)

#print axioms Capacity.Data.normal
#print axioms Capacity.Data.fixed_read
#print axioms Capacity.Data.image_space
#print axioms Capacity.Data.detector
#print axioms Capacity.Data.slot_duals
end Capacity.Data


namespace Capacity.Data
open Lean.Grind RadicalLists GateCover FixedCoefficient
variable {F : Type} [Field F] {a b n m : Nat}
  (A : Data F (b+1) ((b+1)*a) n m)

def Tight : Prop :=
  ∀ h, total (List.finRange ((b+1)*a)) (fun j => bit (A.flag h j))=a

theorem saturation (test : A.Tests) (clean : A.Clean) (tight : A.Tight)
    (c : Fin m) (bound : A.dim c≤b) (linear : A.Laws c)
    (ess : ∀ h, A.indispensable h c) :
    ∀ j, hits A.flag j=1 ∧ ∀ w, ∃ y, A.U j y ∧ A.R c j y=w := by
  have count : ∀ j, (A.misses j).length + hits A.flag j = b+1 :=
    nonhit_labels_length A.flag
  have cov := cover_saturation a b A.flag (fun _ => A.dim c) tight (fun _ => bound) (by
    intro j _
    have hh := (A.slot_duals test clean c linear ess j).1
    have eq := count j
    omega)
  intro j
  obtain ⟨one,he⟩ := cov j
  have eq := count j
  exact ⟨one,(A.slot_duals test clean c linear ess j).2 (by omega)⟩

private theorem product_zero {I : Type} (xs : List I) (f : I → F)
    (i : I) (hi : i∈xs) (hz : f i=0) : (xs.map f).prod=0 := by
  obtain ⟨us,vs,e⟩ := List.append_of_mem hi
  rw [e,List.map_append,prod_split,List.map_cons,List.prod_cons,hz]
  grind

/-- No b+1 tight labels satisfying the coordinate condition can all
require one common component. No rank bound per slot or word-lifting
assumption is supplied, only the dimension bound on that component. -/
theorem capacity (ha : 0<a) (hb : 0<b)
    (test : A.Tests) (clean : A.Clean) (van : A.HitsVanish) (tight : A.Tight)
    (c : Fin m) (bound : A.dim c≤b) (linear : A.Laws c) :
    ¬ (∀ h, A.indispensable h c) := by
  intro ess
  have sat := A.saturation test clean tight c bound linear ess
  let h : Fin (b+1) := ⟨0,by omega⟩
  let g : Fin (b+1) := ⟨1,by omega⟩
  have ne : h≠g := by simp [h,g]
  obtain ⟨j,jh,jg⟩ := hit_in_miss A.flag a tight h g ha ne (fun j => (sat j).1)
  obtain ⟨x,hx,h1⟩ := A.normal clean h
  have vx : A.value h h x=1 := ones _ (fun i => x i (A.label h)) h1
  obtain ⟨s,ns,eq⟩ := A.fixed_read test clean h c (ess h)
  have old := eq x hx
  rw [vx,Semiring.mul_one] at old
  have len : (A.word h x c).length = (A.off g).length := by
    unfold word
    rw [List.length_map]
    exact miss_equal A.flag a tight h g
  letI : Nonempty (X F n) := ⟨fun _ => 0⟩
  obtain ⟨z,hz,wz⟩ := lift_word (A.off g) (A.off_nd g) (A.word h x c) len
    (A.R c) A.U (fun i _ => (sat i).2)
  have vg : A.value g h z=0 :=
    product_zero (A.off g) (fun i => z i (A.label h)) j jg (van h j jh _ (hz j jg))
  have new : A.coef g h z c=s := by
    unfold coef
    change A.L c h ((A.off g).map (fun i => A.R c i (z i))) = s
    rw [wz]
    exact old
  obtain ⟨t,ht,t1⟩ := A.normal clean g
  have vt : A.value g g t=1 := ones _ (fun i => t i (A.label g)) t1
  have rep : ∀ y, FixedCoefficient.sum (List.finRange m) (A.rows g) (A.coef g g t) y
      = A.target g g y := by
    intro y
    rw [test g g t ht y,vt,Semiring.mul_one]
  have vanish := (scale_at _ _ _ _ _ (ess g) rep).2 (A.coef g h z) 0 (by
    intro y
    rw [test g h z hz y,vg,Semiring.mul_zero,Semiring.mul_zero])
  rw [new,Semiring.mul_zero] at vanish
  exact ns vanish

#print axioms Capacity.Data.saturation
#print axioms Capacity.Data.capacity
end Capacity.Data


namespace Capacity
open Lean.Grind RadicalLists GateCover FixedCoefficient
variable {F : Type} [Field F] {q k n m : Nat}

/-- Expand each position into scalar times the unit plus a radical term.
The accumulator records the radical positions in their original order. -/
def expand {I : Type} (s : I → F) (read : List I → F) (pre : List I) :
    List I → F
  | [] => read pre
  | j::js => s j * expand s read pre js + expand s read (pre++[j]) js

theorem overflow {I : Type} (s : I → F) (read : List I → F) (r : Nat)
    (high : ∀ w : List I, r<w.length → read w=0) (f : I → Bool)
    (rad : ∀ j, f j=false → s j=0) (pre js : List I)
    (ex : r < pre.length + (js.filter (fun j => !(f j))).length) :
    expand s read pre js = 0 := by
  induction js generalizing pre with
  | nil =>
    simp only [List.filter_nil,List.length_nil,Nat.add_zero] at ex
    exact high _ ex
  | cons j js ih =>
    rw [expand]
    have ll : (pre++[j]).length=pre.length+1 := by simp
    cases hj : f j
    · simp [hj] at ex
      rw [rad j hj,Semiring.zero_mul,AddCommMonoid.zero_add]
      exact ih _ (by omega)
    · simp [hj] at ex
      rw [ih pre ex,ih (pre++[j]) (by omega),Semiring.mul_zero,AddCommMonoid.zero_add]

theorem at_top {I : Type} (s : I → F) (read : List I → F) (r : Nat)
    (high : ∀ w : List I, r<w.length → read w=0) (f : I → Bool)
    (rad : ∀ j, f j=false → s j=0) (pre js : List I)
    (ex : r = pre.length + (js.filter (fun j => !(f j))).length) :
    expand s read pre js =
      ((js.filter f).map s).prod * read (pre ++ js.filter (fun j => !(f j))) := by
  induction js generalizing pre with
  | nil => simp [expand,Semiring.one_mul]
  | cons j js ih =>
    rw [expand]
    have ll : (pre++[j]).length=pre.length+1 := by simp
    cases hj : f j
    · simp [hj] at ex
      rw [rad j hj,Semiring.zero_mul,AddCommMonoid.zero_add,ih (pre++[j]) (by omega)]
      simp [hj]
    · simp [hj] at ex
      rw [ih pre ex,overflow s read r high f rad (pre++[j]) js (by omega)]
      simp [hj,Semiring.add_zero,Semiring.mul_assoc]

private theorem splice {I X : Type} (js : List I) (f : I → Bool) (g : I → X → F)
    (x y : I → X) :
    (js.map (fun j => g j (if f j then y j else x j))).prod =
      ((js.filter f).map (fun j => g j (y j))).prod *
      ((js.filter (fun j => !(f j))).map (fun j => g j (x j))).prod := by
  induction js with
  | nil => simp [Semiring.one_mul]
  | cons j js ih =>
    rw [List.map_cons,List.prod_cons,ih]
    cases he : f j <;> simp [he] <;> grind

namespace Data
variable (A : Data F q k n m)

/-- Terms below top degree are unrestricted. At top degree the readout
is a function of the ordered first-order classes. Longer products vanish. -/
def pureTerm (r : Nat) (low : Fin m → Fin q → Args F k n → List (Fin k) → F)
    (c : Fin m) (i : Fin q) (z : Args F k n) (w : List (Fin k)) : F :=
  if w.length < r then low c i z w
  else if w.length=r then A.L c i (w.map (fun j => A.R c j (z j))) else 0

def Diagonal (r : Nat) (low : Fin m → Fin q → Args F k n → List (Fin k) → F) : Prop :=
  ∀ (i : Fin q) (z : Args F k n),
    ((List.finRange m).map (fun c =>
      expand (fun j => A.s j c (z j)) (A.pureTerm r low c i z) [] (List.finRange k))).sum =
    ((List.finRange k).map (fun j => z j (A.label i))).prod

theorem tested_of_diagonal (r : Nat)
    (low : Fin m → Fin q → Args F k n → List (Fin k) → F)
    (diag : A.Diagonal r low) (len : ∀ h, (A.off h).length=r) : A.Tests := by
  intro h i x valid y
  let z := fun j => if A.flag h j then y j else x j
  have offEq : ∀ j∈A.off h, z j=x j := by
    intro j hj
    simp [z,(miss_mem A.flag h j).mp hj]
  have part : ∀ c,
      expand (fun j => A.s j c (z j)) (A.pureTerm r low c i z) [] (List.finRange k) =
      A.rows h c y * A.coef h i x c := by
    intro c
    have rad : ∀ j, A.flag h j=false → A.s j c (z j)=0 := by
      intro j hj
      have hm := (miss_mem A.flag h j).mpr hj
      rw [offEq j hm]
      exact valid j hm c
    have high : ∀ w : List (Fin k), r<w.length → A.pureTerm r low c i z w=0 := by
      intro w hw
      simp [pureTerm,show ¬w.length<r by omega,show w.length≠r by omega]
    have eq := at_top (fun j => A.s j c (z j)) _ r high (A.flag h) rad [] (List.finRange k)
      (by rw [List.length_nil,Nat.zero_add];exact (len h).symm)
    rw [eq,List.nil_append]
    have hit : (A.onSlots h).map (fun j => A.s j c (z j)) =
        (A.onSlots h).map (fun j => A.s j c (y j)) := by
      apply List.map_congr_left
      intro j hj
      have hh := (List.mem_filter.mp hj).2
      simp [z,hh]
    have radEq : (A.off h).map (fun j => A.R c j (z j)) = A.word h x c := by
      apply List.map_congr_left
      intro j hj
      rw [offEq j hj]
    change ((A.onSlots h).map (fun j => A.s j c (z j))).prod *
      A.pureTerm r low c i z (A.off h) = _
    rw [hit]
    simp only [pureTerm,len h,Nat.lt_irrefl,ite_false,ite_true,radEq]
    rfl
  have e := diag i z
  simp only [part] at e
  exact e.trans (splice (List.finRange k) (A.flag h) (fun _ v => v (A.label i)) x y)

#print axioms Capacity.overflow
#print axioms Capacity.at_top
#print axioms Capacity.Data.tested_of_diagonal
end Data
end Capacity


namespace Coordinates
open Lean.Grind
variable {F : Type} [Field F] {n : Nat}

def unit (i : Fin n) : Dual.Vec F n := fun j=>if j=i then 1 else 0
def row (f : Dual.Vec F n → F) : Dual.Vec F n := fun i=>f (unit i)

def expansion (x : Dual.Vec F n) : List (Fin n) → Dual.Vec F n
  | [] => fun _=>0
  | i::is => Dual.add (Dual.scale (x i) (unit i)) (expansion x is)

theorem expansion_coordinate (x : Dual.Vec F n) (is : List (Fin n)) (nd : is.Nodup)
    (j : Fin n) : expansion x is j=if j∈is then x j else 0 := by
  induction is with
  | nil => simp [expansion]
  | cons i is ih =>
    have H := List.nodup_cons.mp nd
    rw [expansion]
    change x i*(if j=i then 1 else 0)+expansion x is j=_
    rw [ih H.2]
    by_cases he : j=i
    · subst j
      simp [H.1,Semiring.mul_one,Semiring.add_zero]
    · simp [he,Semiring.mul_zero]
      grind

theorem expansion_full (x : Dual.Vec F n) : expansion x (List.finRange n)=x := by
  funext j
  rw [expansion_coordinate x _ (List.nodup_finRange n) j]
  simp

theorem linear_expansion (f : Dual.Vec F n → F) (hf : Dual.Linear f)
    (x : Dual.Vec F n) (is : List (Fin n)) :
    f (expansion x is)=(is.map (fun i=>x i*f (unit i))).sum := by
  induction is with
  | nil => exact Dual.linear_zero f hf
  | cons i is ih =>
    rw [expansion,hf.add,hf.scale,ih,List.map_cons,List.sum_cons]

theorem coordinate_formula (f : Dual.Vec F n → F) (hf : Dual.Linear f)
    (x : Dual.Vec F n) :
    f x=((List.finRange n).map (fun i=>x i*row f i)).sum := by
  have H := linear_expansion f hf x (List.finRange n)
  rw [expansion_full] at H
  exact H

theorem pair (f g : Dual.Vec F n → F) (hf : Dual.Linear f) (hg : Dual.Linear g) :
    f (row g)=g (row f) := by
  rw [coordinate_formula f hf,coordinate_formula g hg]
  congr 1
  apply List.map_congr_left
  intro i _
  grind

theorem row_eval (i : Fin n) :
    row (fun y : Dual.Vec F n=>y i)=(unit i : Dual.Vec F n) := by
  funext j
  simp [row,unit,eq_comm]

#print axioms Coordinates.expansion_coordinate
#print axioms Coordinates.expansion_full
#print axioms Coordinates.linear_expansion
#print axioms Coordinates.coordinate_formula
#print axioms Coordinates.pair
#print axioms Coordinates.row_eval
end Coordinates


namespace Separation
open Lean.Grind

variable {F : Type} [Field F]

/-- The least subspace containing the actual given list of vectors,
defined as their intersection of containing subspaces. -/
def Span {n : Nat} (us : List (Dual.Vec F n)) (v : Dual.Vec F n) : Prop :=
  ∀ W : Dual.Vec F n → Prop, Dual.Subspace W → (∀ u ∈ us, W u) → W v

theorem span_subspace {n : Nat} (us : List (Dual.Vec F n)) :
    Dual.Subspace (Span us) := by
  constructor
  · intro W hW _
    exact hW.zero
  · intro u v hu hv W hW hm
    exact hW.add u v (hu W hW hm) (hv W hW hm)
  · intro a u hu W hW hm
    exact hW.scale a u (hu W hW hm)

theorem mem_span {n : Nat} (us : List (Dual.Vec F n)) (u : Dual.Vec F n)
    (hu : u ∈ us) : Span us u :=
  fun _ _ hm => hm u hu

theorem eliminate_add {n : Nat} (p : Fin n) (u v w : Dual.Vec F n) :
    Dual.eliminate p u (Dual.add v w) =
      Dual.add (Dual.eliminate p u v) (Dual.eliminate p u w) := by
  funext i
  change v i+w i + -((v p+w p)*(u p)⁻¹)*u i =
      (v i+ -(v p*(u p)⁻¹)*u i)+(w i+ -(w p*(u p)⁻¹)*u i)
  grind

theorem eliminate_scale {n : Nat} (p : Fin n) (u v : Dual.Vec F n) (a : F) :
    Dual.eliminate p u (Dual.scale a v) = Dual.scale a (Dual.eliminate p u v) := by
  funext i
  change a*v i + -((a*v p)*(u p)⁻¹)*u i =
    a*(v i+ -(v p*(u p)⁻¹)*u i)
  grind

theorem eliminate_self {n : Nat} (p : Fin n) (u : Dual.Vec F n) (hp : u p ≠ 0) :
    Dual.eliminate p u u = fun _ => 0 := by
  funext i
  have hi := Field.mul_inv_cancel hp
  change u i + -(u p*(u p)⁻¹)*u i = 0
  grind

/-- If eliminating the head vector sends the target into the span of
the eliminated tail, restoration puts the original target in the
original span. This is ordinary subspace membership, not a rank axiom. -/
theorem restore_span {n : Nat} (us : List (Dual.Vec F n))
    (u v : Dual.Vec F n) (p : Fin n)
    (h : Span (us.map (Dual.eliminate p u)) (Dual.eliminate p u v)) :
    Span (u::us) v := by
  intro W hW hm
  have hu := hm u (by simp)
  have htail : ∀ w ∈ us.map (Dual.eliminate p u), W w := by
    intro w hw
    obtain ⟨z,hz,rfl⟩ := List.mem_map.mp hw
    exact Dual.eliminate_closed W hW p u z hu (hm z (by simp [hz]))
  exact Dual.eliminate_restore W hW p u v hu (h W hW htail)

/-- Separate a vector outside the span of a finite family over any
field. Induction on the actual list removes a head generator and,
when nonzero, eliminates one of its nonzero pivot coordinates.
Composition with the explicit elimination operator preserves linearity. -/
theorem separate {n : Nat} (us : List (Dual.Vec F n))
    (v : Dual.Vec F n) (h : ¬ Span us v) :
    ∃ l : Dual.Vec F n → F, Dual.Linear l ∧ l v = 1 ∧ ∀ u ∈ us, l u=0 := by
  cases us with
  | nil =>
    have hv : ∃ p : Fin n, v p ≠ 0 := by
      apply Classical.byContradiction
      intro hp
      apply h
      intro W hW _
      have he : v = fun _ => 0 := by
        funext p
        apply Classical.byContradiction
        intro hvp
        exact hp ⟨p,hvp⟩
      rw [he]
      exact hW.zero
    obtain ⟨p,hp⟩ := hv
    let l : Dual.Vec F n → F := fun z => (v p)⁻¹*z p
    refine ⟨l,?_,?_,?_⟩
    · constructor
      · intro x y
        change (v p)⁻¹*(x p+y p) = (v p)⁻¹*x p+(v p)⁻¹*y p
        grind
      · intro a x
        change (v p)⁻¹*(a*x p) = a*((v p)⁻¹*x p)
        grind
    · exact Field.inv_mul_cancel hp
    · simp
  | cons u us =>
    by_cases hu : u = fun _ => 0
    · have ht : ¬ Span us v := by
        intro hs
        apply h
        intro W hW hm
        exact hs W hW (fun z hz => hm z (by simp [hz]))
      obtain ⟨l,hl,hv,htail⟩ := separate us v ht
      refine ⟨l,hl,hv,?_⟩
      intro z hz
      rcases List.mem_cons.mp hz with rfl | hz
      · rw [hu]
        exact Dual.linear_zero l hl
      · exact htail z hz
    · have hp : ∃ p : Fin n, u p ≠ 0 := by
        apply Classical.byContradiction
        intro hp
        apply hu
        funext p
        apply Classical.byContradiction
        intro hn
        exact hp ⟨p,hn⟩
      obtain ⟨p,hp⟩ := hp
      let T := Dual.eliminate p u
      have hn : ¬ Span (us.map T) (T v) := by
        intro hs
        exact h (restore_span us u v p hs)
      obtain ⟨l,hl,hv,htail⟩ := separate (us.map T) (T v) hn
      refine ⟨fun z => l (T z),?_,hv,?_⟩
      · constructor
        · intro x y
          change l (Dual.eliminate p u (Dual.add x y)) =
            l (T x)+l (T y)
          rw [eliminate_add,hl.add]
        · intro a x
          change l (Dual.eliminate p u (Dual.scale a x))=a*l (T x)
          rw [eliminate_scale,hl.scale]
      · intro z hz
        rcases List.mem_cons.mp hz with he | hz
        · subst z
          change l (Dual.eliminate p u u)=0
          rw [eliminate_self p u hp]
          exact Dual.linear_zero l hl
        · exact htail (T z) (List.mem_map.mpr ⟨z,hz,rfl⟩)

termination_by us.length
decreasing_by
  all_goals simp_wf
  all_goals subst_vars
  all_goals simp

#print axioms Separation.span_subspace
#print axioms Separation.mem_span
#print axioms Separation.eliminate_add
#print axioms Separation.eliminate_scale
#print axioms Separation.eliminate_self
#print axioms Separation.restore_span
#print axioms Separation.separate

end Separation


namespace Capacity.Data
open Lean.Grind RadicalLists GateCover FixedCoefficient Coordinates Separation
variable {F : Type} [Field F] {q k n m : Nat}
  (A : Data F q k n m)

def scalarRows (j : Fin k) :=
  (List.finRange m).map (fun c => row (A.s j c))

def Axes : Prop := ∀ h j, A.flag h j=true ↔ Span (A.scalarRows j) (unit (A.label h))

/-- The part of the scalar span supported on the selected labels
has no coordinates at non-hit labels. -/
def Intersection : Prop := ∀ j v, Span (A.scalarRows j) v →
    (∀ p, (∀ i, A.label i ≠ p) → v p=0) →
    ∀ h, A.flag h j=false → v (A.label h)=0

def Distinct : Prop := ∀ i h, A.label i=A.label h → i=h

theorem vanish_of_axes (axes : A.Axes) (lin : ∀ j c, Dual.Linear (A.s j c)) :
    A.HitsVanish := by
  intro h j hit x ux
  let f := fun v : X F n => ((List.finRange n).map (fun p => x p * v p)).sum
  have L : Dual.Linear f := by
    have hl (xs : List (Fin n)) : Dual.Linear (fun v : X F n => (xs.map (fun p => x p * v p)).sum) := by
      induction xs with
      | nil =>
        constructor <;> intros <;> simp [Semiring.mul_zero,Semiring.add_zero]
      | cons i xs ih =>
        constructor
        · intro u v
          have e := ih.add u v
          simp only [List.map_cons,List.sum_cons,Dual.add] at *
          grind
        · intro a u
          have e := ih.scale a u
          simp only [List.map_cons,List.sum_cons,Dual.scale] at *
          grind
    exact hl _
  have W : Dual.Subspace (fun v => f v=0) := by
    constructor
    · exact Dual.linear_zero f L
    · intro u v hu hv
      rw [L.add,hu,hv,Semiring.add_zero]
    · intro a v hv
      rw [L.scale,hv,Semiring.mul_zero]
  have z : f (unit (A.label h)) = 0 := by
    apply (axes h j).mp hit _ W
    intro v hv
    obtain ⟨c,_,rfl⟩ := List.mem_map.mp hv
    exact (coordinate_formula _ (lin j c) x).symm.trans (ux c)
  let ev := fun v : X F n => v (A.label h)
  have elev : Dual.Linear ev := ⟨fun _ _ => rfl,fun _ _ => rfl⟩
  have e : x (A.label h)=f (row ev) := coordinate_formula ev elev x
  unfold ev at e
  rw [row_eval] at e
  exact e.trans z

def otherRows (h : Fin q) :=
  ((List.finRange q).filter (fun i => decide (i≠h))).map
    (fun i => (unit (A.label i) : X F n))

theorem outside_others (clean : A.Intersection) (nd : A.Distinct)
    (h : Fin q) (j : Fin k) (offj : A.flag h j=false) :
    ¬ Span (A.scalarRows j ++ A.otherRows h) (unit (A.label h)) := by
  let W := fun v : X F n => ∃ u, Span (A.scalarRows j) u ∧
    u (A.label h)=v (A.label h) ∧ (∀ p, (∀ i, A.label i≠p) → u p=v p)
  have sub := span_subspace (A.scalarRows j)
  have sw : Dual.Subspace W := by
    constructor
    · exact ⟨_,sub.zero,rfl,fun _ _ => rfl⟩
    · rintro x y ⟨u,hu,eu,su⟩ ⟨v,hv,ev,sv⟩
      refine ⟨_,sub.add u v hu hv,?_,?_⟩
      · simp [Dual.add,eu,ev]
      · intro p hp
        simp [Dual.add,su p hp,sv p hp]
    · rintro a x ⟨u,hu,eu,su⟩
      refine ⟨_,sub.scale a u hu,?_,?_⟩
      · simp [Dual.scale,eu]
      · intro p hp; simp [Dual.scale,su p hp]
  have contains : ∀ v∈A.scalarRows j ++ A.otherRows h, W v := by
    intro v hv
    rcases List.mem_append.mp hv with hv|hv
    · exact ⟨v,mem_span _ _ hv,rfl,fun _ _ => rfl⟩
    obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hv
    have ne : i≠h := by simpa using (List.mem_filter.mp hi).2
    have hne : A.label h≠A.label i := fun e => ne (nd i h e.symm)
    refine ⟨_,sub.zero,?_,?_⟩
    · simp [unit,hne]
    · intro p hp; simp [unit,Ne.symm (hp i)]
  intro hs
  obtain ⟨u,hu,eu,supp⟩ := hs W sw contains
  have z := clean j u hu (by
    intro p hp
    rw [supp p hp]
    simp [unit,Ne.symm (hp h)]) h offj
  have o : u (A.label h)=1 := by simpa [unit] using eu
  exact Field.zero_ne_one (z.symm.trans o)

theorem clean_of_intersection (clean : A.Intersection) (nd : A.Distinct)
    (lin : ∀ j c, Dual.Linear (A.s j c)) : A.Clean := by
  intro j h offj
  obtain ⟨f,hf,one,zero⟩ := separate _ _ (A.outside_others clean nd h j offj)
  refine ⟨row f,?_,?_⟩
  · intro c
    rw [pair _ _ (lin j c) hf]
    exact zero _ (List.mem_append.mpr (.inl (List.mem_map.mpr ⟨c,List.mem_finRange c,rfl⟩)))
  · intro g
    by_cases eq : g=h
    · subst g
      simpa [row] using one
    · rw [ite_eq_right eq]
      exact zero _ (List.mem_append.mpr (.inr (List.mem_map.mpr ⟨g,by simp [eq],rfl⟩)))

/-- Coordinate form of the indispensable-component capacity bound:
under the listed scalar span and graded multiplication hypotheses, some
one of the b+1 targets has a representation omitting the fixed component. -/
theorem indispensable_capacity {a b : Nat} (M : Data F (b+1) ((b+1)*a) n m)
    (ha : 0<a) (hb : 0<b) (nd : M.Distinct)
    (axes : M.Axes) (clean : M.Intersection) (tight : M.Tight)
    (c : Fin m) (bound : M.dim c≤b) (linear : M.Laws c)
    (low : Fin m → Fin (b+1) → Args F ((b+1)*a) n → List (Fin ((b+1)*a)) → F)
    (diag : M.Diagonal (a*b) low) :
    ∃ h, ∃ v : Fin m → F, v c=0 ∧ ∀ y,
      FixedCoefficient.sum (List.finRange m) (M.rows h) v y = M.target h h y := by
  have len : ∀ h, (M.off h).length=a*b := by
    intro h
    have hl := miss_length M.flag a tight h
    have arith : (b+1)*a=a*b+a := by rw [Nat.add_mul,Nat.one_mul,Nat.mul_comm b a]
    unfold off
    omega
  have test := M.tested_of_diagonal _ low diag len
  have hcap := M.capacity ha hb test (M.clean_of_intersection clean nd linear.scalar)
    (M.vanish_of_axes axes linear.scalar) tight c bound linear
  apply Classical.byContradiction
  intro no
  exact hcap (fun h v z e => no ⟨h,v,z,e⟩)

#print axioms Capacity.Data.vanish_of_axes
#print axioms Capacity.Data.outside_others
#print axioms Capacity.Data.clean_of_intersection
#print axioms Capacity.Data.indispensable_capacity
end Capacity.Data

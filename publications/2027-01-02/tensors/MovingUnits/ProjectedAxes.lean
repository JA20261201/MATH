import Std

/-! Coordinate-axis count, using the previously checked elimination argument. -/
namespace ProjectedAxisLinear
open Lean.Grind
variable {F : Type} [Field F]

abbrev Vec (F : Type) (n : Nat) := Fin n → F

/-- Integer indices address the coefficients of a finite list of
generators. Only coefficients within the list are used. -/
def combine {n : Nat} : List (Vec F n) → (Nat → F) → Fin n → F
  | [],_,_ => 0
  | u::us,a,c => a 0 * u c + combine us (fun i => a (i+1)) c

def axis {n : Nat} (h c : Fin n) : F := if c=h then 1 else 0

/-- An expansion need only match the axis on the selected coordinates.
This weakening allows unused coordinates to be discarded during elimination. -/
def SpansOn {n : Nat} (us : List (Vec F n)) (S : List (Fin n)) : Prop :=
  ∀ h∈S, ∃ a : Nat → F, ∀ c∈S, combine us a c=axis h c

def eliminate {n : Nat} (u : Vec F n) (p : Fin n) (v : Vec F n) : Vec F n :=
  fun c => v c-(v p/u p)*u c

/-- The explicit row operation adjusts a combination by the same
multiple of u. This is proved for arbitrary lists and coefficients. -/
theorem combine_eliminate {n : Nat} (u : Vec F n) (p c : Fin n)
    (us : List (Vec F n)) (a : Nat → F) :
    combine (us.map (eliminate u p)) a c =
      combine us a c - (combine us a p/u p)*u c := by
  induction us generalizing a with
  | nil => simp only [List.map_nil,combine,Field.div_eq_mul_inv]; grind
  | cons v vs ih =>
    simp only [List.map_cons,combine,eliminate,ih,Field.div_eq_mul_inv]
    grind

/-- When a vector has zero pivot coordinate, its old expansion equals
an expansion using only the remaining, modified generators. -/
theorem eliminate_head {n : Nat} (u : Vec F n) (p c : Fin n)
    (us : List (Vec F n)) (a : Nat → F)
    (hp : u p≠0) (hz : combine (u::us) a p=0) :
    combine (us.map (eliminate u p)) (fun i => a (i+1)) c =
      combine (u::us) a c := by
  rw [combine_eliminate]
  change a 0*u p + combine us (fun i => a (i+1)) p=0 at hz
  have ht : combine us (fun i => a (i+1)) p= -(a 0*u p) := by grind
  rw [ht]
  have hd : (-(a 0*u p))/u p = -(a 0) := by
    have hinv := Field.mul_inv_cancel hp
    rw [Field.div_eq_mul_inv]
    grind
  rw [hd]
  change combine us (fun i => a (i+1)) c - (-(a 0))*u c =
    a 0*u c + combine us (fun i => a (i+1)) c
  grind

/-- Main span lemma, without any external dimension assumption.
If a list of distinct coordinate axes admits expansions on its own
coordinates using m generator vectors, the list has length at most m.
At every induction step either the head generator vanishes on all
selected coordinates, or a pivot coordinate and that generator are
removed together. -/
theorem spansOn_length {n : Nat} (us : List (Vec F n)) (S : List (Fin n))
    (hnd : S.Nodup) (hs : SpansOn us S) : S.length≤us.length := by
  classical
  induction len : us.length using Nat.strongRecOn generalizing us S with
  | ind m ih =>
    cases us with
    | nil =>
      cases S with
      | nil => exact Nat.zero_le _
      | cons h S =>
        obtain ⟨a,ha⟩ := hs h (by simp)
        have he := ha h (by simp)
        simp only [combine,axis,ite_true] at he
        exact False.elim (Field.zero_ne_one he)
    | cons u us =>
      simp only [List.length_cons] at len
      have hsmall : us.length<m := by omega
      by_cases hzero : ∀ c∈S, u c=0
      · have hspan : SpansOn us S := by
          intro h hh
          obtain ⟨a,ha⟩ := hs h hh
          refine ⟨fun i => a (i+1),?_⟩
          intro c hc
          have he := ha c hc
          change a 0*u c + combine us (fun i => a (i+1)) c = axis h c at he
          rw [hzero c hc] at he
          grind
        have hb := ih us.length hsmall us S hnd hspan rfl
        omega
      · have hhit : ∃ p∈S, u p≠0 := by
          apply Classical.byContradiction
          intro hn
          apply hzero
          intro c hc
          apply Classical.byContradiction
          intro hh
          exact hn ⟨c,hc,hh⟩
        obtain ⟨p,hp,hval⟩ := hhit
        let S' := S.erase p
        have hnd' : S'.Nodup := hnd.erase p
        have hspan' : SpansOn (us.map (eliminate u p)) S' := by
          intro h hh
          have hhS : h∈S := List.mem_of_mem_erase hh
          have hne : h≠p := by
            intro he
            subst h
            exact hnd.not_mem_erase hh
          obtain ⟨a,ha⟩ := hs h hhS
          refine ⟨fun i => a (i+1),?_⟩
          intro c hc
          have he := ha p hp
          rw [axis,ite_eq_right (Ne.symm hne)] at he
          rw [eliminate_head u p c us a hval he]
          exact ha c (List.mem_of_mem_erase hc)
        have hb := ih (us.map (eliminate u p)).length (by simpa using hsmall) (us.map (eliminate u p)) S' hnd' hspan' rfl
        have hlen : S'.length=S.length-1 := List.length_erase_of_mem hp
        have hpos : 0<S.length := by cases S <;> simp at hp ⊢
        simp only [List.length_map] at hb
        omega

end ProjectedAxisLinear

namespace ProjectedAxes
open Lean.Grind ProjectedAxisLinear
variable {F : Type} [Field F]

def project {m : Nat} (C : List (Fin m)) (z : Vec F m) : Vec F m :=
  fun i => if i∈C then z i else 0

noncomputable def axisList {m : Nat} (C : List (Fin m)) (K : Vec F m → Prop) :
    List (Fin m) := by
  classical
  exact C.filter (fun c => decide (∃ z, K z ∧ project C z = axis c))

theorem mem_axisList {m : Nat} (C : List (Fin m)) (K : Vec F m → Prop) (c : Fin m) :
    c∈axisList C K ↔ c∈C ∧ ∃ z, K z ∧ project C z=axis c := by
  classical
  simp [axisList]

theorem project_scale {m : Nat} (C : List (Fin m)) (a : F) (z : Vec F m) :
    project C (fun i => a*z i) = fun i => a*project C z i := by
  funext i
  unfold project
  split <;> simp [Semiring.mul_zero]

/-- A nonzero isolated retained coefficient can be divided out to give a
retained axis in the image of the chosen slot subspace. -/
theorem projected_axis {m : Nat} (C : List (Fin m)) (K : Vec F m → Prop)
    (closedScale : ∀ a z, K z → K (fun i=>a*z i))
    (c : Fin m) (hc : c∈C) (b : F) (hb : b≠0)
    (y : Vec F m) (hy : K y)
    (hi : project C y=fun i=>b*axis c i) : c∈axisList C K := by
  apply (mem_axisList C K c).2
  refine ⟨hc, (fun i=>b⁻¹*y i), closedScale _ _ hy, ?_⟩
  rw [project_scale,hi]
  funext i
  rw [← Semiring.mul_assoc,Field.inv_mul_cancel hb,Semiring.one_mul]

/-- A readout whose projected coordinates can realize every retained axis
gives the isolation premise for a coordinatewise weighted output. -/
theorem isolation_from_readout {m : Nat} {Z : Type}
    (C : List (Fin m)) (β : Vec F m) (readout gamma : Z → Vec F m)
    (diag : ∀ z i, i∈C → gamma z i=β i*readout z i)
    (surjectiveAxes : ∀ c∈C, ∃ z, ∀ i∈C, readout z i=axis c i) :
    ∀ c∈C, ∃ z, project C (gamma z)=fun i=>β c*axis c i := by
  intro c hc
  obtain ⟨z,hz⟩ := surjectiveAxes c hc
  refine ⟨z,?_⟩
  funext i
  by_cases hi : i∈C
  · simp only [project,hi,ite_true,diag z i hi,hz i hi]
    by_cases he : i=c
    · subst i
      rfl
    · simp [axis,he,Semiring.mul_zero]
  · have he : i≠c := by intro h; subst i; exact hi hc
    simp [project,hi,axis,he,Semiring.mul_zero]

/-- Supports of all tight labels are contained in the deleted-coordinate
list or the union of projected slot axes. The isolation premise states the
actual conclusion of the preceding empty-slot moving argument. -/
theorem projected_support {m n : Nat} {I : Type}
    (C D : List (Fin m)) (L : List (Fin n)) (T : List I)
    (K : I → Vec F m → Prop) (t : Fin n → I)
    (β : Fin n → Vec F m) (gamma : Fin n → Vec F m → Vec F m)
    (complement : ∀ c, c∉C → c∈D)
    (slot : ∀ h∈L, t h∈T)
    (closedScale : ∀ t a z, K t z → K t (fun i=>a*z i))
    (rangeK : ∀ h∈L, ∀ z, K (t h) (gamma h z))
    (isolate : ∀ h∈L, ∀ c∈C, ∃ z,
      project C (gamma h z) = fun i=>β h c*axis c i) :
    ∀ h∈L, ∀ c, β h c≠0 →
      c∈D ∨ ∃ u∈T, c∈axisList C (K u) := by
  intro h hh c hc
  by_cases hC : c∈C
  · right
    obtain ⟨z,hz⟩ := isolate h hh c hC
    exact ⟨t h,slot h hh,projected_axis C (K (t h))
      (closedScale (t h)) c hC (β h c) hc (gamma h z) (rangeK h hh z) hz⟩
  · exact Or.inl (complement c hC)

def coordCoeff {m : Nat} (P : List (Fin m)) (v : Vec F m) (i : Nat) : F :=
  match P[i]? with
  | none => 0
  | some c => v c

theorem coordinate_sum {m : Nat} (P : List (Fin m)) (nd : P.Nodup)
    (v : Vec F m) (c : Fin m) :
    combine (P.map axis) (coordCoeff P v) c = if c∈P then v c else 0 := by
  induction P with
  | nil => simp [combine]
  | cons x P ih =>
    obtain ⟨hn,ht⟩ := List.nodup_cons.mp nd
    have h0 : coordCoeff (x::P) v 0 = v x := rfl
    have htail : (fun i => coordCoeff (x::P) v (i+1)) = coordCoeff P v := by
      funext i
      rfl
    simp only [List.map_cons,combine,h0,htail,ih ht]
    by_cases he : c=x
    · subst c
      simp [axis,hn,Semiring.mul_one,Semiring.add_zero]
    · simp [axis,he,Semiring.mul_zero,List.mem_cons]
      grind

theorem coordinate_expansion {m : Nat} (P : List (Fin m)) (nd : P.Nodup)
    (v : Vec F m) (hs : ∀ c, v c≠0 → c∈P) :
    (fun c => combine (P.map axis) (coordCoeff P v) c) = v := by
  funext c
  rw [coordinate_sum P nd v c]
  by_cases hc : c∈P
  · simp [hc]
  · have he : v c=0 := by
      by_cases h : v c=0
      · exact h
      · exact False.elim (hc (hs c h))
    simp [hc,he]

theorem map_combine {m n : Nat} (S : Vec F m → Vec F n)
    (mapZero : S (fun _ => 0) = fun _=>0)
    (mapAdd : ∀ x y, S (fun i=>x i+y i) = fun i=>S x i+S y i)
    (mapScale : ∀ a x, S (fun i=>a*x i) = fun i=>a*S x i)
    (xs : List (Vec F m)) (a : Nat → F) :
    S (fun c=>combine xs a c) = fun c=>combine (xs.map S) a c := by
  induction xs generalizing a with
  | nil => exact mapZero
  | cons x xs ih =>
    change S (fun c=>a 0*x c+combine xs (fun i=>a (i+1)) c) =
      fun c=>a 0*S x c+combine (xs.map S) (fun i=>a (i+1)) c
    rw [mapAdd,mapScale,ih]

/-- If normalized coefficients representing separate target axes are
supported on a common list of coordinates, that list has at least as many
entries as the distinct target axes. Duplicates in the cover are harmless. -/
theorem supported_axis_count {m n : Nat}
    (L : List (Fin n)) (hnd : L.Nodup) (P : List (Fin m))
    (β : Fin n → Vec F m) (S : Vec F m → Vec F n)
    (mapZero : S (fun _ => 0) = fun _=>0)
    (mapAdd : ∀ x y, S (fun i=>x i+y i) = fun i=>S x i+S y i)
    (mapScale : ∀ a x, S (fun i=>a*x i) = fun i=>a*S x i)
    (normalized : ∀ h∈L, S (β h)=axis h)
    (support : ∀ h∈L, ∀ c, β h c≠0 → c∈P) :
    L.length ≤ P.length := by
  let Q := (List.finRange m).filter (fun i => decide (i∈P))
  have ndQ : Q.Nodup := (List.nodup_finRange m).filter _
  have subQ : Q⊆P := by
    intro c hc
    exact of_decide_eq_true (List.mem_filter.mp hc).2
  have qmem : ∀ c∈P, c∈Q := by
    intro c hc
    exact List.mem_filter.mpr ⟨List.mem_finRange c,by simp [hc]⟩
  have hs : SpansOn ((Q.map axis).map S) L := by
    intro h hh
    refine ⟨coordCoeff Q (β h),?_⟩
    intro c _
    have he := coordinate_expansion Q ndQ (β h) (fun j hj => qmem j (support h hh j hj))
    have hm := map_combine S mapZero mapAdd mapScale (Q.map axis) (coordCoeff Q (β h))
    rw [he,normalized h hh] at hm
    exact (congrFun hm c).symm
  have hlen := spansOn_length _ L hnd hs
  simp only [List.length_map] at hlen
  exact Nat.le_trans hlen (ndQ.length_le_of_subset subQ)

theorem projected_axis_count {m n : Nat} {I : Type}
    (C D : List (Fin m)) (L : List (Fin n)) (hnd : L.Nodup) (T : List I)
    (K : I → Vec F m → Prop) (t : Fin n → I)
    (β : Fin n → Vec F m) (gamma : Fin n → Vec F m → Vec F m)
    (complement : ∀ c, c∉C → c∈D)
    (slot : ∀ h∈L, t h∈T)
    (closedScale : ∀ t a z, K t z → K t (fun i=>a*z i))
    (rangeK : ∀ h∈L, ∀ z, K (t h) (gamma h z))
    (isolate : ∀ h∈L, ∀ c∈C, ∃ z,
      project C (gamma h z) = fun i=>β h c*axis c i)
    (S : Vec F m → Vec F n)
    (mapZero : S (fun _ => 0) = fun _=>0)
    (mapAdd : ∀ x y, S (fun i=>x i+y i) = fun i=>S x i+S y i)
    (mapScale : ∀ a x, S (fun i=>a*x i) = fun i=>a*S x i)
    (normalized : ∀ h∈L, S (β h)=axis h) :
    L.length ≤ D.length+(T.map (fun t=>(axisList C (K t)).length)).sum := by
  let P := D ++ T.flatMap (fun t => axisList C (K t))
  have hs := projected_support C D L T K t β gamma complement slot closedScale rangeK isolate
  have hP : ∀ h∈L, ∀ c, β h c≠0 → c∈P := by
    intro h hh c hc
    rcases hs h hh c hc with hd | ⟨u,hu,ha⟩
    · exact List.mem_append_left _ hd
    · exact List.mem_append_right _ (List.mem_flatMap.mpr ⟨u,hu,ha⟩)
  have hcount := supported_axis_count L hnd P β S mapZero mapAdd mapScale normalized hP
  simpa only [P,List.length_append,List.length_flatMap] using hcount

/-- The terminal deficit arithmetic, in additive form before subtracting
any budget. All variables are natural numbers. -/
theorem gap_arithmetic (m a d uj dj ein eout e E ell D A B V : Nat)
    (he : ein+eout=e) (heE : e≤E)
    (hm : m=uj+ein+ell) (hD : D+dj≤d+eout)
    (hL : ell≤D+A) (hA : A≤B) (hbudget : B+V+uj+E=a*d) :
    m+(E-e)+dj+V≤(a+1)*d := by
  rw [Nat.add_mul,Nat.one_mul]
  omega

end ProjectedAxes

#print axioms ProjectedAxisLinear.spansOn_length
#print axioms ProjectedAxes.projected_axis
#print axioms ProjectedAxes.isolation_from_readout
#print axioms ProjectedAxes.projected_support
#print axioms ProjectedAxes.coordinate_expansion
#print axioms ProjectedAxes.map_combine
#print axioms ProjectedAxes.supported_axis_count
#print axioms ProjectedAxes.projected_axis_count
#print axioms ProjectedAxes.gap_arithmetic

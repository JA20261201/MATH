import Std
namespace Transversal

structure Rank (V : Type) where
  rk : (V → Prop) → Nat
  zero : rk (fun _ => False) = 0
  mono : ∀ {A B : V → Prop}, (∀ v, A v → B v) → rk A ≤ rk B
  sub : ∀ A B : V → Prop, rk (fun v => A v ∨ B v) + rk (fun v => A v ∧ B v) ≤ rk A + rk B
  step : ∀ (A : V → Prop) (v : V), rk (fun w => A w ∨ w = v) ≤ rk A + 1
  grow : ∀ A B : V → Prop, rk A < rk (fun v => A v ∨ B v) →
    ∃ v, B v ∧ rk A < rk (fun w => A w ∨ w = v)

def cover {I V : Type} (f : I → V → Prop) (s : List I) : V → Prop :=
  fun v => ∃ i, i ∈ s ∧ f i v

def Hall {I V : Type} (r : Rank V) (f : I → V → Prop) (l : List I) : Prop :=
  ∀ s : List I, s.Nodup → (∀ i, i ∈ s → i ∈ l) → s.length ≤ r.rk (cover f s)

end Transversal


namespace Transversal
variable {I V : Type}

def joined (A : V → Prop) (f : I → V → Prop) (s : List I) : V → Prop :=
  fun v => A v ∨ cover f s v

def relative (r : Rank V) (A : V → Prop) (f : I → V → Prop) (l : List I) : Prop :=
  ∀ s : List I, s.Nodup → s ⊆ l → r.rk A + s.length ≤ r.rk (joined A f s)

private theorem filt_count (t : List I) (p : I → Bool) :
    (t.filter p).length + (t.filter fun i => !(p i)).length = t.length := by
  induction t with
  | nil => rfl
  | cons i t ih =>
    cases h : p i <;> simp [h] <;> omega

private theorem bounded_max {P : Nat → Prop} (h0 : P 0) (n : Nat) :
    ∃ x, P x ∧ ∀ y, P y → y ≤ n → y ≤ x := by
  induction n with
  | zero => exact ⟨0,h0,fun _ _ h => h⟩
  | succ n ih =>
    by_cases h : P (n+1)
    · exact ⟨n+1,h,fun _ _ e => e⟩
    · obtain ⟨x,hx,H⟩ := ih
      refine ⟨x,hx,?_⟩
      intro y hy hle
      have hn : y ≠ n+1 := fun he => h (he ▸ hy)
      exact H y hy (by omega)

/-- A maximum tight subfamily contains every tight subfamily. -/
theorem top_tight (r : Rank V) (A : V → Prop) (f : I → V → Prop) (l : List I)
    (H : relative r A f l) :
    ∃ s : List I, s.Nodup ∧ s ⊆ l ∧ r.rk (joined A f s) = r.rk A + s.length ∧
      ∀ t : List I, t.Nodup → t ⊆ l → r.rk (joined A f t) = r.rk A + t.length → t ⊆ s := by
  classical
  let P := fun n => ∃ s : List I, s.Nodup ∧ s ⊆ l ∧
      r.rk (joined A f s) = r.rk A + s.length ∧ s.length = n
  have h0 : P 0 := by
    have e : joined A f [] = A := by funext v; simp [joined,cover]
    exact ⟨[],by simp,by simp,by simp [e],rfl⟩
  obtain ⟨_,⟨s,hs,sl,eqs,rfl⟩,Hmax⟩ := bounded_max h0 l.length
  refine ⟨s,hs,sl,eqs,?_⟩
  intro t ht tl eqt
  let p := fun i => decide (i ∈ s)
  let both := t.filter p
  let rest := t.filter fun i => !(p i)
  have bb : ∀ i, i ∈ both ↔ i ∈ t ∧ i ∈ s := by simp [both,p]
  have rr : ∀ i, i ∈ rest ↔ i ∈ t ∧ i ∉ s := by simp [rest,p]
  have hu : (s ++ rest).Nodup := by
    apply List.nodup_append.mpr
    refine ⟨hs,List.filter_sublist.nodup ht,?_⟩
    intro a ha b hb he
    exact ((rr b).mp hb).2 (he ▸ ha)
  have ul : s ++ rest ⊆ l := by
    intro i hi
    rcases List.mem_append.mp hi with x|x
    · exact sl x
    · exact tl ((rr i).mp x).1
  have bl : both ⊆ l := by
    intro i hi
    exact tl ((bb i).mp hi).1
  have hu1 := H _ hu ul
  have hb1 := H both (List.filter_sublist.nodup ht) bl
  have U : r.rk (joined A f (s ++ rest)) ≤
      r.rk (fun v => joined A f s v ∨ joined A f t v) := by
    apply r.mono
    intro v hv
    rcases hv with hv|⟨i,hi,hv⟩
    · exact .inl (.inl hv)
    rcases List.mem_append.mp hi with x|x
    · exact .inl (.inr ⟨i,x,hv⟩)
    · exact .inr (.inr ⟨i,((rr i).mp x).1,hv⟩)
  have B : r.rk (joined A f both) ≤
      r.rk (fun v => joined A f s v ∧ joined A f t v) := by
    apply r.mono
    intro v hv
    rcases hv with hv|⟨i,hi,hv⟩
    · exact ⟨.inl hv,.inl hv⟩
    obtain ⟨x,y⟩ := (bb i).mp hi
    exact ⟨.inr ⟨i,y,hv⟩,.inr ⟨i,x,hv⟩⟩
  have count : both.length + rest.length = t.length := filt_count t p
  have lens := List.length_append (as := s) (bs := rest)
  have sub := r.sub (joined A f s) (joined A f t)
  have tight : r.rk (joined A f (s ++ rest)) = r.rk A + (s ++ rest).length := by omega
  have m := Hmax _ ⟨_,hu,ul,tight,rfl⟩ (hu.length_le_of_subset ul)
  intro i hi
  apply Classical.byContradiction
  intro h
  have pos : 0 < rest.length := List.length_pos_of_mem ((rr i).mpr ⟨hi,h⟩)
  omega
end Transversal


namespace Transversal
variable {I V : Type}

theorem lift_point (r : Rank V) {A B : V → Prop} (incl : ∀ v, A v → B v)
    (x : V) (inc : r.rk B < r.rk (fun v => B v ∨ v = x)) :
    r.rk A < r.rk (fun v => A v ∨ v = x) := by
  let C := fun v => A v ∨ v = x
  have h := r.sub B C
  have hu : r.rk (fun v => B v ∨ v = x) ≤ r.rk (fun v => B v ∨ C v) := by
    apply r.mono
    intro v hv
    exact Or.imp_right (fun hv => Or.inr hv) hv
  have hi : r.rk A ≤ r.rk (fun v => B v ∧ C v) :=
    r.mono fun v hv => ⟨incl v hv,.inl hv⟩
  change r.rk A < r.rk C
  omega

/-- Choose a representative outside the closure of the largest
tight tail. Contracting this point preserves every tail inequality. -/
theorem pick (r : Rank V) (f : I → V → Prop) (i : I) (l : List I)
    (h : i ∉ l) (A : V → Prop) (H : relative r A f (i::l)) :
    ∃ x, f i x ∧ r.rk (fun v => A v ∨ v = x) = r.rk A + 1 ∧
      relative r (fun v => A v ∨ v = x) f l := by
  have T : relative r A f l := fun s nd sub =>
    H s nd (fun _ hm => List.mem_cons_of_mem i (sub hm))
  obtain ⟨s,ns,sl,eqs,largest⟩ := top_tight r A f l T
  have ns' : (i::s).Nodup := List.nodup_cons.mpr ⟨fun z => h (sl z),ns⟩
  have bigger := H (i::s) ns' (by
    intro v hv
    rcases List.mem_cons.mp hv with hv|hv
    · exact List.mem_cons.mpr (.inl hv)
    · exact List.mem_cons_of_mem _ (sl hv))
  have he : r.rk (joined A f (i::s)) ≤ r.rk (fun v => joined A f s v ∨ f i v) := by
    apply r.mono
    intro v hv
    rcases hv with hv|⟨a,ha,hv⟩
    · exact .inl (.inl hv)
    rcases List.mem_cons.mp ha with ha|ha
    · exact .inr (ha ▸ hv)
    · exact .inl (.inr ⟨a,ha,hv⟩)
  rw [List.length_cons] at bigger
  obtain ⟨x,hx,g⟩ := r.grow (joined A f s) (f i) (by omega)
  have inc := lift_point r (A:=A) (B:=joined A f s) (fun _ z => .inl z) x g
  have step := r.step A x
  have eqx : r.rk (fun v => A v ∨ v = x) = r.rk A + 1 := by omega
  refine ⟨x,hx,eqx,?_⟩
  intro t nt tl
  have ge := T t nt tl
  have up : r.rk (fun v => joined A f t v ∨ v=x) ≤
      r.rk (joined (fun v => A v ∨ v=x) f t) := by
    apply r.mono
    intro v hv
    rcases hv with (z|z)|z
    · exact .inl (.inl z)
    · exact .inr z
    · exact .inl (.inr z)
  by_cases tight : r.rk (joined A f t) = r.rk A + t.length
  · have ts := largest t nt tl tight
    have sub : ∀ v, joined A f t v → joined A f s v := by
      intro v hv
      rcases hv with z|⟨a,ha,hv⟩
      · exact .inl z
      · exact .inr ⟨a,ts ha,hv⟩
    have gain := lift_point r sub x g
    omega
  · have ge' : r.rk (joined A f t) ≤ r.rk (fun v => joined A f t v ∨ v=x) :=
      r.mono (fun _ z => .inl z)
    omega

theorem relative_selection [Nonempty V] (r : Rank V) (f : I → V → Prop)
    (l : List I) (nd : l.Nodup) (A : V → Prop) (H : relative r A f l) :
    ∃ g : I → V, (∀ i, i ∈ l → f i (g i)) ∧
      r.rk A + l.length ≤ r.rk (fun v => A v ∨ v ∈ l.map g) := by
  classical
  induction l generalizing A with
  | nil =>
    refine ⟨fun _ => Classical.choice (inferInstance : Nonempty V),by simp,?_⟩
    simp
  | cons i l ih =>
    obtain ⟨ni,nl⟩ := List.nodup_cons.mp nd
    obtain ⟨x,hx,eqx,T⟩ := pick r f i l ni A H
    obtain ⟨g,hg,rg⟩ := ih nl _ T
    let g' := fun a => if a=i then x else g a
    have gi : g' i = x := by simp [g']
    have gl : ∀ a, a ∈ l → g' a = g a := by
      intro a ha
      have ne : a ≠ i := by intro e; exact ni (e ▸ ha)
      simp [g',ne]
    refine ⟨g',?_,?_⟩
    · intro a ha
      rcases List.mem_cons.mp ha with e|mem
      · subst a; rwa [gi]
      · rw [gl a mem]; exact hg a mem
    · have hle : r.rk (fun v => (A v ∨ v=x) ∨ v ∈ l.map g) ≤
          r.rk (fun v => A v ∨ v ∈ (i::l).map g') := by
        apply r.mono
        intro v hv
        rcases hv with (hv|hv)|hv
        · exact .inl hv
        · exact .inr (List.mem_map.mpr ⟨i,by simp,gi.trans hv.symm⟩)
        obtain ⟨a,ha,e⟩ := List.mem_map.mp hv
        exact .inr (List.mem_map.mpr ⟨a,List.mem_cons_of_mem i ha,(gl a ha).trans e⟩)
      rw [List.length_cons]
      omega

/-- Independent representatives, for arbitrary finite families in a rank structure. -/
theorem rado [Nonempty V] (r : Rank V) (f : I → V → Prop) (l : List I)
    (nd : l.Nodup) (H : Hall r f l) :
    ∃ g : I → V, (∀ i, i ∈ l → f i (g i)) ∧ l.length ≤ r.rk (fun v => v ∈ l.map g) := by
  have rel : relative r (fun _ => False) f l := by
    intro s ns sl
    have e : joined (fun _ => False) f s = cover f s := by funext v; simp [joined]
    simpa [r.zero,e] using H s ns (fun _ hi => sl hi)
  obtain ⟨g,hg,rg⟩ := relative_selection r f l nd _ rel
  exact ⟨g,hg,by simpa [r.zero] using rg⟩

#print axioms Transversal.top_tight
#print axioms Transversal.lift_point
#print axioms Transversal.pick
#print axioms Transversal.relative_selection
#print axioms Transversal.rado
end Transversal


namespace Transversal

/-- The rank increment axiom bounds the rank of an explicitly listed set. -/
theorem rank_cons_le {V : Type} (R : Rank V) (x : V) (xs : List V) :
    R.rk (fun v => v∈x::xs) ≤ R.rk (fun v=>v∈xs)+1 := by
  have he : (fun v => v∈x::xs) = (fun v => v∈xs ∨ v=x) := by
    funext v
    apply propext
    simp [List.mem_cons,or_comm]
  rw [he]
  exact R.step (fun v=>v∈xs) x

theorem rank_list_le {V : Type} (R : Rank V) (xs : List V) :
    R.rk (fun v=>v∈xs) ≤ xs.length := by
  induction xs with
  | nil =>
    have he : (fun v : V => v∈([] : List V))=(fun _=>False) := by
      funext v
      simp
    rw [he,R.zero]
    exact Nat.le_refl 0
  | cons x xs ih =>
    have h := rank_cons_le R x xs
    simp only [List.length_cons]
    omega

theorem independent_tail {V : Type} (R : Rank V) (x : V) (xs : List V)
    (h : (x::xs).length≤R.rk (fun v=>v∈x::xs)) :
    xs.length≤R.rk (fun v=>v∈xs) := by
  have hh := rank_cons_le R x xs
  simp only [List.length_cons] at h
  omega

theorem independent_head_not_mem {V : Type} (R : Rank V) (x : V) (xs : List V)
    (h : (x::xs).length≤R.rk (fun v=>v∈x::xs)) : x∉xs := by
  intro hx
  have he : (fun v => v∈x::xs)=(fun v=>v∈xs) := by
    funext v
    apply propext
    constructor
    · intro hv
      rcases List.mem_cons.mp hv with hv | hv
      · simpa [hv] using hx
      · exact hv
    · exact List.mem_cons_of_mem x
  have hh := rank_list_le R xs
  rw [he] at h
  simp only [List.length_cons] at h
  omega

/-- Rank independence forces genuinely distinct list entries. -/
theorem independent_nodup {V : Type} (R : Rank V) (xs : List V)
    (h : xs.length≤R.rk (fun v=>v∈xs)) : xs.Nodup := by
  induction xs with
  | nil => exact List.nodup_nil
  | cons x xs ih =>
    exact List.nodup_cons.mpr ⟨independent_head_not_mem R x xs h,
      ih (independent_tail R x xs h)⟩

/-- Every distinct sublist in the set-theoretic sense inherits rank
independence. This uses the rank submodular axiom, not a hidden basis
or matroid-independence hypothesis. -/
theorem independent_subset {V : Type} (R : Rank V) (xs : List V)
    (h : xs.length≤R.rk (fun v=>v∈xs)) :
    ∀ ys : List V, ys.Nodup → (∀ v, v∈ys → v∈xs) →
      ys.length≤R.rk (fun v=>v∈ys) := by
  classical
  induction xs with
  | nil =>
    intro ys hnd hsub
    cases ys with
    | nil => exact Nat.zero_le _
    | cons y ys => exact False.elim (by simpa using hsub y (by simp))
  | cons x xs ih =>
    intro ys hnd hsub
    have htail := independent_tail R x xs h
    have hhead := independent_head_not_mem R x xs h
    by_cases hx : x∈ys
    · let zs := ys.erase x
      have hznd : zs.Nodup := hnd.erase x
      have hzsub : ∀ v, v∈zs → v∈xs := by
        intro v hv
        have hvys : v∈ys := List.mem_of_mem_erase hv
        rcases List.mem_cons.mp (hsub v hvys) with hvx | hvt
        · subst v
          exact False.elim (hnd.not_mem_erase hv)
        · exact hvt
      have hzrank := ih htail zs hznd hzsub
      have hU : (fun v => v∈ys ∨ v∈xs)=(fun v=>v∈x::xs) := by
        funext v
        apply propext
        constructor
        · rintro (hv|hv)
          · exact hsub v hv
          · exact List.mem_cons_of_mem x hv
        · intro hv
          rcases List.mem_cons.mp hv with hv | hv
          · exact Or.inl (by simpa [hv] using hx)
          · exact Or.inr hv
      have hI : (fun v => v∈ys ∧ v∈xs)=(fun v=>v∈zs) := by
        funext v
        apply propext
        constructor
        · rintro ⟨hvys,hvxs⟩
          have hne : v≠x := by intro he; subst v; exact hhead hvxs
          exact (List.mem_erase_of_ne hne).2 hvys
        · intro hv
          exact ⟨List.mem_of_mem_erase hv,hzsub v hv⟩
      have hh := R.sub (fun v => v∈ys) (fun v => v∈xs)
      rw [hU,hI] at hh
      have hupper := rank_list_le R xs
      have hlen : zs.length=ys.length-1 := List.length_erase_of_mem hx
      have hpos : 0<ys.length := List.length_pos_iff.mpr (List.ne_nil_of_mem hx)
      simp only [List.length_cons] at h
      omega
    · apply ih htail ys hnd
      intro v hv
      rcases List.mem_cons.mp (hsub v hv) with hvx | hvt
      · subst v
        exact False.elim (hx hv)
      · exact hvt

/-- If the selected images are pairwise distinct, the selecting map is
injective on the labels actually used. -/
theorem map_nodup_injective {I V : Type} (L : List I) (g : I→V)
    (hnd : (L.map g).Nodup) (u v : I) (hu : u∈L) (hv : v∈L)
    (he : g u=g v) : u=v := by
  induction L with
  | nil => simp at hu
  | cons i L ih =>
    obtain ⟨hn,ht⟩ := List.nodup_cons.mp (show (g i :: L.map g).Nodup from hnd)
    rcases List.mem_cons.mp hu with hu | hu
    · subst u
      rcases List.mem_cons.mp hv with hv | hv
      · exact hv.symm
      · exact False.elim (hn (List.mem_map.mpr ⟨v,hv,he.symm⟩))
    · rcases List.mem_cons.mp hv with hv | hv
      · subst v
        exact False.elim (hn (List.mem_map.mpr ⟨u,hu,he⟩))
      · exact ih ht hu hv

end Transversal

#print axioms Transversal.rank_cons_le
#print axioms Transversal.rank_list_le
#print axioms Transversal.independent_tail
#print axioms Transversal.independent_head_not_mem
#print axioms Transversal.independent_nodup
#print axioms Transversal.independent_subset
#print axioms Transversal.map_nodup_injective


namespace Transversal

def directSum {J : Type} (slots : List J) (f : J → Nat) : Nat :=
  (slots.map f).sum

private theorem ds_add {J : Type} (slots : List J) (f g : J → Nat) :
    directSum slots (fun j => f j+g j)=directSum slots f+directSum slots g := by
  induction slots with
  | nil => rfl
  | cons j js ih =>
    change f j+g j+directSum js (fun j=>f j+g j) =
      f j+directSum js f+(g j+directSum js g)
    rw [ih]
    omega

private theorem ds_mono {J : Type} (slots : List J) (f g : J → Nat)
    (h : ∀ j∈slots, f j≤g j) : directSum slots f≤directSum slots g := by
  induction slots with
  | nil => exact Nat.le_refl 0
  | cons j js ih =>
    change f j+directSum js f≤g j+directSum js g
    exact Nat.add_le_add (h j (by simp)) (ih (fun i hi=>h i (by simp [hi])))

private theorem ds_zero {J : Type} (slots : List J) (f : J → Nat)
    (h : ∀ j∈slots, f j=0) : directSum slots f=0 := by
  induction slots with
  | nil => rfl
  | cons j js ih =>
    change f j+directSum js f=0
    rw [h j (by simp),ih (fun i hi=>h i (by simp [hi]))]

private theorem ds_congr {J : Type} (slots : List J) (f g : J → Nat)
    (h : ∀ j∈slots, f j=g j) : directSum slots f=directSum slots g := by
  exact Nat.le_antisymm (ds_mono slots f g (fun j hj=>Nat.le_of_eq (h j hj)))
    (ds_mono slots g f (fun j hj=>Nat.le_of_eq (h j hj).symm))

private theorem ds_step {J : Type} (slots : List J) (nd : slots.Nodup)
    (f g : J → Nat) (t : J) (h : f t≤g t+1)
    (he : ∀ j, j≠t → f j=g j) :
    directSum slots f≤directSum slots g+1 := by
  induction slots with
  | nil => simp [directSum]
  | cons j js ih =>
    change f j+directSum js f≤g j+directSum js g+1
    have H := List.nodup_cons.mp nd
    by_cases hj : j=t
    · subst j
      have E := ds_congr js f g (fun i hi=>he i (fun e=>H.1 (e ▸ hi)))
      omega
    · have E := he j hj
      have F := ih H.2
      omega

private theorem ds_grow {J : Type} (slots : List J) (f g : J → Nat)
    (h : directSum slots f < directSum slots g) :
    ∃ j∈slots, f j<g j := by
  apply Classical.byContradiction
  intro hn
  have H := ds_mono slots g f (by
    intro j hj
    apply Nat.le_of_not_gt
    intro he
    exact hn ⟨j,hj,he⟩)
  omega

private theorem ds_strict {J : Type} (slots : List J) (f g : J → Nat)
    (j : J) (hj : j∈slots) (hm : ∀ i, f i≤g i) (hs : f j<g j) :
    directSum slots f<directSum slots g := by
  induction slots with
  | nil => simp at hj
  | cons i is ih =>
    change f i+directSum is f<g i+directSum is g
    rcases List.mem_cons.mp hj with he | ht
    · subst i
      have H := ds_mono is f g (fun i _=>hm i)
      omega
    · have H := ih ht
      have H' := hm i
      omega

/-- Rank of a disjoint union of the slot rank structures. -/
def direct {C J : Type} (slots : List J) (nd : slots.Nodup) (r : J → Rank C) :
    Rank (C × J) where
  rk A := directSum slots (fun j => (r j).rk (fun c => A (c,j)))
  zero := by
    apply ds_zero
    intro j _
    exact (r j).zero
  mono := by
    intro A B he
    apply ds_mono
    intro j _
    apply (r j).mono
    intro c hc
    exact he (c,j) hc
  sub := by
    intro A B
    rw [← ds_add,← ds_add]
    apply ds_mono
    intro j _
    exact (r j).sub (fun c=>A (c,j)) (fun c=>B (c,j))
  step := by
    intro A v
    apply ds_step slots nd _ _ v.2
    · have he : (fun c => A (c,v.2) ∨ (c,v.2)=v) =
          (fun c => A (c,v.2) ∨ c=v.1) := by
        funext c
        apply propext
        constructor
        · intro H
          exact H.imp_right (congrArg Prod.fst)
        · intro H
          exact H.imp_right (fun h => Prod.ext h rfl)
      rw [he]
      exact (r v.2).step (fun c=>A (c,v.2)) v.1
    · intro j hj
      have he : (fun c => A (c,j) ∨ (c,j)=v) = (fun c=>A (c,j)) := by
        funext c
        apply propext
        simp [Prod.ext_iff,hj]
      rw [he]
  grow := by
    intro A B h
    obtain ⟨j,hj,H⟩ := ds_grow slots _ _ h
    obtain ⟨c,hc,HG⟩ := (r j).grow (fun c=>A (c,j)) (fun c=>B (c,j)) H
    refine ⟨(c,j),hc,?_⟩
    apply Nat.lt_of_not_ge
    intro hbad
    let f := fun i => (r i).rk (fun x=>A (x,i))
    let g := fun i => (r i).rk (fun x=>A (x,i) ∨ (x,i)=(c,j))
    have hgg : f j<g j := by
      simpa [f,g] using HG
    have hm : ∀ i, f i≤g i := fun i => (r i).mono (fun _ hx=>Or.inl hx)
    have hsum : directSum slots f < directSum slots g := ds_strict slots f g j hj hm hgg
    change directSum slots g ≤ directSum slots f at hbad
    omega

theorem direct_box {C J : Type} (slots : List J) (nd : slots.Nodup) (r : J → Rank C)
    (S : C → Prop) :
    (direct slots nd r).rk (fun p=>S p.1 ∧ p.2∈slots) =
      directSum slots (fun j=>(r j).rk S) := by
  change directSum slots (fun j=>(r j).rk (fun c=>S c ∧ j∈slots)) = _
  apply ds_congr
  intro j hj
  have he : (fun c=>S c ∧ j∈slots)=S := by
    funext c
    apply propext
    simp [hj]
  rw [he]

#print axioms Transversal.direct
#print axioms Transversal.direct_box
end Transversal


namespace Transversal

/-- One demand copy per component and per index in Fin l. -/
def quotaCopies {C : Type} (comps : List C) (l : Nat) : List (C × Fin l) :=
  comps.flatMap (fun c => (List.finRange l).map (fun i => (c,i)))

/-- All copies of a component have the same admissible slot set. -/
def quotaFamily {C J : Type} (slots : List J) {l : Nat}
    (u : C × Fin l) (p : C × J) : Prop :=
  p.1 = u.1 ∧ p.2 ∈ slots

theorem quotaCopies_mem {C : Type} (comps : List C) (l : Nat) (u : C × Fin l) :
    u ∈ quotaCopies comps l ↔ u.1 ∈ comps := by
  rcases u with ⟨c,i⟩
  simp [quotaCopies]

theorem quotaCopies_length {C : Type} (comps : List C) (l : Nat) :
    (quotaCopies comps l).length = comps.length*l := by
  induction comps with
  | nil => simp [quotaCopies]
  | cons c cs ih =>
    change (((List.finRange l).map (fun i => (c,i))) ++ quotaCopies cs l).length = (cs.length+1)*l
    rw [List.length_append, List.length_map, List.length_finRange, ih, Nat.add_mul, Nat.one_mul]
    omega

theorem quotaCopies_nodup {C : Type} (comps : List C) (l : Nat) (hn : comps.Nodup) :
    (quotaCopies comps l).Nodup := by
  induction comps with
  | nil => simp [quotaCopies]
  | cons c cs ih =>
    have hc := (List.nodup_cons.mp hn).1
    have hcs := (List.nodup_cons.mp hn).2
    have hblock : ((List.finRange l).map (fun i => (c,i))).Nodup := by
      have aux (is : List (Fin l)) (hi : is.Nodup) :
          (is.map (fun i => (c,i))).Nodup := by
        induction is with
        | nil => simp
        | cons i rest ih =>
          simp only [List.map_cons, List.nodup_cons] at *
          refine ⟨?_, ih hi.2⟩
          intro hm
          obtain ⟨j,hj,he⟩ := List.mem_map.mp hm
          have heq : j=i := congrArg Prod.snd he
          exact hi.1 (heq ▸ hj)
      exact aux _ (List.nodup_finRange l)
    have htail := ih hcs
    change (((List.finRange l).map (fun i => (c,i))) ++ quotaCopies cs l).Nodup
    rw [List.nodup_append]
    refine ⟨hblock, htail, ?_⟩
    intro u hu v hv heq
    subst v
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp hu
    exact hc ((quotaCopies_mem cs l (c,i)).mp hv)

/-- The assumed quota bound for every subset of components implies
the Hall condition for every subset of demand copies, including those
which select fewer than l copies of a component. -/
theorem quotaHall {C J : Type} (slots : List J) (comps : List C)
    (l : Nat) (R : Rank (C × J)) (hn : comps.Nodup)
    (hquota : ∀ s : List C, s.Nodup → (∀ c, c ∈ s → c ∈ comps) →
      s.length*l ≤ R.rk (fun p => p.1 ∈ s ∧ p.2 ∈ slots)) :
    Hall R (quotaFamily slots) (quotaCopies comps l) := by
  classical
  intro s hs hsub
  let chosen := comps.filter (fun c => decide (∃ i : Fin l, (c,i) ∈ s))
  have chmem (c : C) : c ∈ chosen ↔ c ∈ comps ∧ ∃ i : Fin l, (c,i) ∈ s := by
    simp [chosen]
  have chnd : chosen.Nodup := hn.filter _
  have chsub : ∀ c, c ∈ chosen → c ∈ comps := fun c hc => ((chmem c).mp hc).1
  have hss : s ⊆ quotaCopies chosen l := by
    intro u hu
    apply (quotaCopies_mem chosen l u).mpr
    apply (chmem u.1).mpr
    exact ⟨(quotaCopies_mem comps l u).mp (hsub u hu), ⟨u.2,hu⟩⟩
  have hlen := hs.length_le_of_subset hss
  rw [quotaCopies_length] at hlen
  apply Nat.le_trans hlen
  apply Nat.le_trans (hquota chosen chnd chsub)
  apply R.mono
  intro p hp
  obtain ⟨_,i,hi⟩ := (chmem p.1).mp hp.1
  exact ⟨(p.1,i),hi,rfl,hp.2⟩

#print axioms Transversal.quotaCopies_mem
#print axioms Transversal.quotaCopies_length
#print axioms Transversal.quotaCopies_nodup
#print axioms Transversal.quotaHall

end Transversal


namespace Transversal
variable {C J : Type}

private theorem single_bound (slots : List J) (nd : slots.Nodup)
    (f : J → Nat) (j : J) (z : ∀ k, k≠j → f k=0) :
    directSum slots f ≤ f j := by
  induction slots with
  | nil => exact Nat.zero_le _
  | cons x xs ih =>
    obtain ⟨h,hn⟩ := List.nodup_cons.mp nd
    change f x + directSum xs f ≤ _
    by_cases hx : x=j
    · subst x
      have e := ds_zero xs f (fun k hk => z k (by intro e; exact h (e ▸ hk)))
      omega
    · have ee := z x hx
      have hh := ih hn
      omega

theorem slot_bound (slots : List J) (nd : slots.Nodup) (r : J → Rank C)
    (j : J) (s : List C) :
    (direct slots nd r).rk (fun p => p ∈ s.map fun c => (c,j)) ≤
      (r j).rk (fun c => c ∈ s) := by
  let f := fun k => (r k).rk (fun c => (c,k) ∈ s.map fun a => (a,j))
  have z : ∀ k, k≠j → f k=0 := by
    intro k hk
    have e : (fun c => (c,k) ∈ s.map fun a => (a,j)) = (fun _ => False) := by
      funext c
      simp [Ne.symm hk]
    unfold f
    rw [e,(r k).zero]
  have b := single_bound slots nd f j z
  refine Nat.le_trans b ?_
  apply (r j).mono
  intro c hc
  obtain ⟨x,hx,e⟩ := List.mem_map.mp hc
  have eq : x=c := congrArg Prod.fst e
  exact eq ▸ hx

private theorem pair_nd (j : J) (s : List C) (nd : s.Nodup) :
    (s.map (fun c => (c,j))).Nodup := by
  induction s with
  | nil => simp
  | cons c s ih =>
    obtain ⟨h1,h2⟩ := List.nodup_cons.mp nd
    simp [h1,ih h2]

def Schedule (slots : List J) (comps : List C) (l : Nat) (r : J → Rank C)
    (g : C → Fin l → J) : Prop :=
  (∀ c, c∈comps → ∀ i, g c i∈slots) ∧
  (∀ c, c∈comps → ∀ i i', g c i=g c i' → i=i') ∧
  (∀ j, j∈slots → ∀ s : List C, s.Nodup →
    (∀ c, c∈s → c∈comps ∧ ∃ i, g c i=j) → s.length ≤ (r j).rk (fun c => c∈s))

def Quota (slots : List J) (comps : List C) (l : Nat) (r : J → Rank C) : Prop :=
  ∀ s : List C, s.Nodup → (∀ c, c∈s → c∈comps) →
    s.length*l ≤ directSum slots (fun j => (r j).rk (fun c => c∈s))

/-- Each component receives l distinct slots, with an independent set in every slot. -/
theorem schedule_exists [Nonempty C] [Nonempty J] (slots : List J) (comps : List C)
    (l : Nat) (r : J → Rank C) (nd : slots.Nodup) (nc : comps.Nodup)
    (hq : Quota slots comps l r) :
    ∃ g, Schedule slots comps l r g := by
  let R := direct slots nd r
  let L := quotaCopies comps l
  have hall : Hall R (quotaFamily slots) L := by
    apply quotaHall slots comps l R nc
    intro s ns sub
    unfold R
    rw [direct_box slots nd r (fun c => c∈s)]
    exact hq s ns sub
  obtain ⟨g,hg,rg⟩ := rado R (quotaFamily slots) L (quotaCopies_nodup comps l nc) hall
  have rk : (L.map g).length ≤ R.rk (fun x => x∈L.map g) := by
    rw [List.length_map]; exact rg
  have mem : ∀ c, c∈comps → ∀ i : Fin l, (c,i)∈L :=
    fun c hc i => (quotaCopies_mem comps l (c,i)).mpr hc
  refine ⟨fun c i => (g (c,i)).2,?_,?_,?_⟩
  · intro c hc i
    exact (hg (c,i) (mem c hc i)).2
  · intro c hc i k he
    have a : (g (c,i)).1 = c := (hg _ (mem c hc i)).1
    have b : (g (c,k)).1 = c := (hg _ (mem c hc k)).1
    have eq := map_nodup_injective L g (independent_nodup R (L.map g) rk)
      (c,i) (c,k) (mem c hc i) (mem c hc k) (Prod.ext (a.trans b.symm) he)
    exact congrArg Prod.snd eq
  · intro j _ s ns sub
    have incl : ∀ v, v∈s.map (fun c => (c,j)) → v∈L.map g := by
      intro v hv
      obtain ⟨c,hc,rfl⟩ := List.mem_map.mp hv
      obtain ⟨hcc,i,e⟩ := sub c hc
      have hi := mem c hcc i
      exact List.mem_map.mpr ⟨(c,i),hi,Prod.ext (hg _ hi).1 e⟩
    have le := independent_subset R (L.map g) rk _ (pair_nd j s ns) incl
    rw [List.length_map] at le
    exact Nat.le_trans le (slot_bound slots nd r j s)

/-- A local realization rule for each independent set now gives simultaneous inputs. -/
theorem simultaneous [Nonempty C] [Nonempty J] {X : Type} [Nonempty X]
    (slots : List J) (comps : List C) (l : Nat) (r : J → Rank C)
    (nd : slots.Nodup) (nc : comps.Nodup) (hq : Quota slots comps l r)
    (valid : J → X → Prop) (kill : J → X → C → Prop)
    (localRule : ∀ j, j∈slots → ∀ s : List C, s.Nodup → s ⊆ comps →
      s.length ≤ (r j).rk (fun c => c∈s) →
      ∃ x, valid j x ∧ ∀ c, c∈s → kill j x c) :
    ∃ (g : C → Fin l → J) (x : J → X), Schedule slots comps l r g ∧
      (∀ j, j∈slots → valid j (x j)) ∧
      (∀ c, c∈comps → ∀ i, kill (g c i) (x (g c i)) c) := by
  classical
  obtain ⟨g,hs⟩ := schedule_exists slots comps l r nd nc hq
  have avail : ∀ j, ∃ x, j∈slots → valid j x ∧
      ∀ c, c∈comps → (∃ i, g c i=j) → kill j x c := by
    intro j
    by_cases hj : j∈slots
    · let s := comps.filter (fun c => decide (∃ i, g c i=j))
      have mem (c : C) : c∈s ↔ c∈comps ∧ ∃ i, g c i=j := by simp [s]
      have sn : s.Nodup := List.filter_sublist.nodup nc
      have ri := hs.2.2 j hj s sn (fun c => (mem c).mp)
      obtain ⟨x,hx,hh⟩ := localRule j hj s sn (fun {c} hc => ((mem c).mp hc).1) ri
      exact ⟨x,fun _ => ⟨hx, fun c hc he => hh c ((mem c).mpr ⟨hc,he⟩)⟩⟩
    · exact ⟨Classical.choice (inferInstance : Nonempty X),fun h => False.elim (hj h)⟩
  let x := fun j => Classical.choose (avail j)
  have hx := fun j => Classical.choose_spec (avail j)
  exact ⟨g,x,hs,fun j hj => (hx j hj).1,
    fun c hc i => (hx (g c i) (hs.1 c hc i)).2 c hc ⟨i,rfl⟩⟩

#print axioms Transversal.slot_bound
#print axioms Transversal.schedule_exists
#print axioms Transversal.simultaneous
end Transversal



namespace Quotas

/-- A residual component set of size t has rank at least r.
At most one rank is lost in imposing an additional affine constraint,
and the discarded c-t components count freely. If c≥2, the resulting
available rank is at least half of c (rounded upward). -/
theorem half_rank (c t r rp : Nat)
    (hc : 2 ≤ c) (ht : t ≤ c)
    (hr : t = 0 ∨ 2*t < 3*r) (hp : r ≤ rp+1) :
    c ≤ 2*(rp+(c-t)) := by
  rcases hr with hz | hr
  · omega
  · omega

/-- Add the slot capacities over the actual list of remaining slots.
No assumption of equal ranks is needed. -/
theorem double_sum {I : Type} (slots : List I) (rank : I → Nat)
    (c : Nat) (h : ∀ j ∈ slots, c ≤ 2*rank j) :
    slots.length*c ≤ 2*(slots.map rank).sum := by
  induction slots with
  | nil => simp
  | cons j rest ih =>
    have hj := h j (by simp)
    have hr := ih (fun i hi => h i (List.mem_cons_of_mem j hi))
    simp only [List.length_cons, List.map_cons, List.sum_cons, Nat.succ_mul]
    omega

/-- Two remaining slots per unit of common demand suffice if each
slot has doubled capacity at least the size c of the component set. -/
theorem quota_transfer {I : Type} (slots : List I) (rank : I → Nat)
    (c l : Nat) (hlen : 2*l ≤ slots.length)
    (h : ∀ j ∈ slots, c ≤ 2*rank j) :
    c*l ≤ (slots.map rank).sum := by
  have hsum := double_sum slots rank c h
  have hm := Nat.mul_le_mul_right c hlen
  rw [Nat.mul_assoc, Nat.mul_comm l c] at hm
  omega

/-- Specialization of quota_transfer to the projected ranks and
free components of each slot. -/
theorem residual_quota {I : Type} (slots : List I)
    (c l : Nat) (t r rp : I → Nat)
    (hc : 2 ≤ c) (hlen : 2*l ≤ slots.length)
    (ht : ∀ j ∈ slots, t j ≤ c)
    (hr : ∀ j ∈ slots, t j = 0 ∨ 2*t j < 3*r j)
    (hp : ∀ j ∈ slots, r j ≤ rp j+1) :
    c*l ≤ (slots.map (fun j => rp j+(c-t j))).sum := by
  apply quota_transfer slots _ c l hlen
  intro j hj
  exact half_rank c (t j) (r j) (rp j) hc (ht j hj) (hr j hj) (hp j hj)

/-- For a singleton, count the actual slots of zero rank. Every
nonzero slot contributes at least one unit. -/
theorem length_le_sum_add_zero {I : Type} (slots : List I) (rank : I → Nat) :
    slots.length ≤ (slots.map rank).sum +
      (slots.filter (fun j => rank j == 0)).length := by
  induction slots with
  | nil => simp
  | cons j rest ih =>
    by_cases h : rank j = 0
    · simp [h] at *
      omega
    · have hp : 0 < rank j := Nat.pos_of_ne_zero h
      simp [h] at *
      omega

/-- If rank vanishes on at most s slots, the singleton demand is
covered with two slots per unit of demand and l≥s. -/
theorem singleton_quota {I : Type} (slots : List I) (rank : I → Nat)
    (s l : Nat) (hlen : 2*l ≤ slots.length) (hs : s ≤ l)
    (hz : (slots.filter (fun j => rank j == 0)).length ≤ s) :
    l ≤ (slots.map rank).sum := by
  have hsum := length_le_sum_add_zero slots rank
  omega

/-- Clean-slot budget after reserving s+1 slots. -/
theorem gate_reserve_next (a p s : Nat)
    (h : p+2*(s+2) ≤ a) :
    2*(s+1) ≤ a+s-p-(s+1) := by omega

/-- Clean-slot budget after reserving s slots. -/
theorem gate_reserve_current (a p s : Nat)
    (h : p+2*(s+2) ≤ a) :
    2*(s+2) ≤ a+s-p-s := by omega

#print axioms Quotas.half_rank
#print axioms Quotas.double_sum
#print axioms Quotas.quota_transfer
#print axioms Quotas.residual_quota
#print axioms Quotas.length_le_sum_add_zero
#print axioms Quotas.singleton_quota
#print axioms Quotas.gate_reserve_next
#print axioms Quotas.gate_reserve_current

end Quotas


namespace Transversal
variable {C J X : Type}

def single (r : J → Rank C) (c : C) (j : J) : Nat :=
  (r j).rk (fun a => a = c)

def Half (slots : List J) (comps : List C) (r : J → Rank C) : Prop :=
  ∀ j, j∈slots → ∀ s : List C, s.Nodup → s ⊆ comps → 2 ≤ s.length →
    s.length ≤ 2 * (r j).rk (fun c => c∈s)

def Realizes (slots : List J) (comps : List C) (r : J → Rank C)
    (valid : J → X → Prop) (kill : J → X → C → Prop) : Prop :=
  ∀ j, j∈slots → ∀ s : List C, s.Nodup → s ⊆ comps →
    s.length ≤ (r j).rk (fun c => c∈s) →
    ∃ x, valid j x ∧ ∀ c, c∈s → kill j x c

def Solved (slots : List J) (comps : List C) (l : Nat) (r : J → Rank C)
    (valid : J → X → Prop) (kill : J → X → C → Prop) : Prop :=
  ∃ (g : C → Fin l → J) (x : J → X), Schedule slots comps l r g ∧
    (∀ j, j∈slots → valid j (x j)) ∧
    (∀ c, c∈comps → ∀ i, kill (g c i) (x (g c i)) c)

theorem singleton_tests (slots : List J) (comps : List C) (l : Nat)
    (r : J → Rank C) (hlen : 2*l ≤ slots.length) (half : Half slots comps r)
    (hs : ∀ c, c∈comps → l ≤ directSum slots (single r c)) :
    Quota slots comps l r := by
  intro s nd sub
  have sub' : s ⊆ comps := fun {_} => sub _
  by_cases h : 2 ≤ s.length
  · apply Quotas.quota_transfer slots _ s.length l hlen
    exact fun j hj => half j hj s nd sub' h
  cases s with
  | nil => simp
  | cons c rest =>
    have er : rest = [] := List.length_eq_zero_iff.mp (by rw [List.length_cons] at h; omega)
    subst rest
    have e : (fun a => a∈[c]) = (fun a => a=c) := by funext a; simp
    rw [e,List.length_singleton,Nat.one_mul]
    exact hs c (sub c (by simp))

theorem pair_supply (slots : List J) (comps : List C) (r : J → Rank C)
    (half : Half slots comps r) (c d : C) (hc : c∈comps) (hd : d∈comps) (ne : c≠d) :
    slots.length ≤ directSum slots (single r c) + directSum slots (single r d) := by
  rw [← ds_add]
  have h : ∀ j∈slots, 1 ≤ single r c j + single r d j := by
    intro j hj
    have incl : [c,d] ⊆ comps := by
      intro a ha
      simp at ha
      rcases ha with h|h
      · exact h ▸ hc
      · exact h ▸ hd
    have pair := half j hj [c,d] (by simp [ne]) incl (by simp)
    have e : (fun a => a ∈ [c,d]) = (fun a => a=c ∨ a=d) := by funext a; simp
    rw [e] at pair
    have le := (r j).sub (fun a => a=c) (fun a => a=d)
    change 2 ≤ _ at pair
    unfold single
    omega
  have base : directSum slots (fun _ => 1) = slots.length := by
    clear h half
    induction slots with
    | nil => rfl
    | cons a s ih =>
      change 1 + directSum s (fun _ => 1) = s.length+1
      omega
  rw [← base]
  exact ds_mono slots _ _ h

private theorem sub_sum {ys xs : List J} (h : ys.Sublist xs) (f : J → Nat) :
    directSum ys f ≤ directSum xs f := by
  induction h with
  | slnil => exact Nat.le_refl _
  | @cons s t a _ ih =>
    change directSum s f ≤ f a + directSum t f
    omega
  | @cons_cons s t a _ ih =>
    exact Nat.add_le_add_left ih (f a)

/-- Either the full quota is attained, or a single short component is
identified. After deleting it, every sufficiently long retained slot
sublist admits simultaneous inputs even for a larger common quota. -/
theorem robust_alternative [Nonempty C] [Nonempty J] [Nonempty X]
    (slots : List J) (comps : List C) (l : Nat) (r : J → Rank C)
    (valid : J → X → Prop) (kill : J → X → C → Prop)
    (nd : slots.Nodup) (nc : comps.Nodup) (hlen : 2*l ≤ slots.length)
    (half : Half slots comps r) (realize : Realizes slots comps r valid kill) :
    Solved slots comps l r valid kill ∨
    ∃ c, c∈comps ∧ directSum slots (single r c) < l ∧
      ∀ (keep : List J) (others : List C) (demand : Nat),
        keep.Sublist slots → others.Nodup → others ⊆ comps → c∉others →
        l ≤ demand → 2*demand ≤ keep.length →
        Solved keep others demand r valid kill := by
  by_cases bad : ∃ c, c∈comps ∧ directSum slots (single r c) < l
  · obtain ⟨c,hc,short⟩ := bad
    refine .inr ⟨c,hc,short,?_⟩
    intro keep others demand ks no os co ld lk
    have hk : Half keep others r := by
      intro j hj s ns so len
      exact half j (ks.subset hj) s ns (fun {_} h => os (so h)) len
    have rr : Realizes keep others r valid kill := by
      intro j hj s ns so len
      exact realize j (ks.subset hj) s ns (fun {_} h => os (so h)) len
    have hq : Quota keep others demand r := by
      apply singleton_tests keep others demand r lk hk
      intro d hd
      have neq : c≠d := by intro e; exact co (e ▸ hd)
      have hk' : Half keep comps r := fun j hj => half j (ks.subset hj)
      have sup := pair_supply keep comps r hk' c d hc (os hd) neq
      have le := sub_sum ks (single r c)
      omega
    exact simultaneous keep others demand r (ks.nodup nd) no hq valid kill rr
  · have hq : Quota slots comps l r := by
      apply singleton_tests slots comps l r hlen half
      intro c hc
      exact Nat.le_of_not_gt (fun h => bad ⟨c,hc,h⟩)
    exact .inl (simultaneous slots comps l r nd nc hq valid kill realize)

#print axioms Transversal.singleton_tests
#print axioms Transversal.pair_supply
#print axioms Transversal.robust_alternative
end Transversal


namespace Transversal

noncomputable def remaining {J : Type} (xs ys : List J) : List J := by
  classical
  exact xs.filter (fun j => decide (j∉ys))

theorem remaining_sublist {J : Type} (xs ys : List J) :
    (remaining xs ys).Sublist xs := by
  classical
  exact List.filter_sublist

theorem remaining_mem {J : Type} (xs ys : List J) (j : J) :
    j ∈ remaining xs ys ↔ j∈xs ∧ j∉ys := by
  classical
  simp [remaining]

theorem remaining_nodup {J : Type} (xs ys : List J) (hx : xs.Nodup) :
    (remaining xs ys).Nodup := (remaining_sublist xs ys).nodup hx

private theorem split_length {J : Type} (xs ys : List J) :
    xs.length = (remaining xs ys).length +
      (by classical exact xs.filter (fun j => decide (j∈ys)) : List J).length := by
  classical
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    by_cases h : x∈ys
    · simp [remaining,h] at ih ⊢
      omega
    · simp [remaining,h] at ih ⊢
      omega

theorem remaining_length {J : Type} (xs ys : List J) (hx : xs.Nodup) :
    xs.length ≤ (remaining xs ys).length + ys.length := by
  classical
  have H := split_length xs ys
  have HS : (xs.filter (fun j => decide (j∈ys))).length≤ys.length :=
    List.Nodup.length_le_of_subset (hx.filter _) (fun j hj => by
      simpa using (List.mem_filter.mp hj).2)
  omega

theorem remaining_single_sublist {J : Type} (xs : List J) (c : J) :
    (remaining xs [c]).Sublist xs := remaining_sublist xs [c]

theorem remaining_single_mem {J : Type} (xs : List J) (c j : J) :
    j∈remaining xs [c] ↔ j∈xs ∧ j≠c := by
  rw [remaining_mem]
  simp

theorem remaining_single_length {J : Type} (xs : List J) (c : J) (hx : xs.Nodup) :
    xs.length≤(remaining xs [c]).length+1 := by
  simpa using remaining_length xs [c] hx

#print axioms Transversal.remaining_sublist
#print axioms Transversal.remaining_mem
#print axioms Transversal.remaining_nodup
#print axioms Transversal.remaining_length
#print axioms Transversal.remaining_single_sublist
#print axioms Transversal.remaining_single_mem
#print axioms Transversal.remaining_single_length
end Transversal



namespace Transversal

/-- Extract k distinct eligible slots from the actual filtered list,
or recover its length bound from any injection of k eligible slots. -/
theorem count_iff_injection {J : Type} (xs : List J) (hn : xs.Nodup)
    (P : J → Prop) [DecidablePred P] (k : Nat) :
    k ≤ (xs.filter (fun j => decide (P j))).length ↔
      ∃ g : Fin k → J, (∀ i, g i ∈ xs) ∧
        (∀ i i', g i = g i' → i = i') ∧ (∀ i, P (g i)) := by
  let ys := xs.filter (fun j => decide (P j))
  constructor
  · intro hk
    let g : Fin k → J := fun i => ys[i.val]'(Nat.lt_of_lt_of_le i.isLt hk)
    have hy : ys.Nodup := hn.filter _
    have hm (i : Fin k) : g i ∈ ys := List.getElem_mem _
    refine ⟨g, ?_, ?_, ?_⟩
    · intro i
      exact (List.mem_filter.mp (hm i)).1
    · intro i i' he
      apply Fin.ext
      exact (List.Nodup.getElem_inj hy).mp he
    · intro i
      exact of_decide_eq_true (List.mem_filter.mp (hm i)).2
  · rintro ⟨g, hmem, hinj, hpred⟩
    have aux (is : List (Fin k)) (hi : is.Nodup) : (is.map g).Nodup := by
      induction is with
      | nil => simp
      | cons i rest ih =>
        simp only [List.map_cons, List.nodup_cons] at *
        refine ⟨?_, ih hi.2⟩
        intro hm
        obtain ⟨j,hj,he⟩ := List.mem_map.mp hm
        exact hi.1 ((hinj j i he) ▸ hj)
    have hnd := aux _ (List.nodup_finRange k)
    have hsub : (List.finRange k).map g ⊆ ys := by
      intro j hj
      obtain ⟨i,_,rfl⟩ := List.mem_map.mp hj
      exact List.mem_filter.mpr ⟨hmem i, decide_eq_true (hpred i)⟩
    have hlen := hnd.length_le_of_subset hsub
    simpa using hlen

/-- The positive and negative filtered counts partition the input list
with multiplicity, even without its being duplicate-free. -/
theorem count_partition {J : Type} (xs : List J) (P : J → Prop) [DecidablePred P] :
    (xs.filter (fun j => decide (P j))).length +
      (xs.filter (fun j => decide (¬ P j))).length = xs.length := by
  induction xs with
  | nil => simp
  | cons j rest ih =>
    by_cases h : P j
    · simp [h] at *
      omega
    · simp [h] at *
      omega

#print axioms Transversal.count_iff_injection
#print axioms Transversal.count_partition

end Transversal


namespace Transversal
variable {C J X : Type}

noncomputable def sites (hits : List J) (P : J → Prop) : List J := by
  classical
  exact hits.filter (fun j => decide (P j))

theorem sites_mem (hits : List J) (P : J → Prop) (j : J) :
    j ∈ sites hits P ↔ j∈hits ∧ P j := by
  classical
  simp [sites]

theorem sites_split (hits : List J) (P : J → Prop) :
    (sites hits P).length + (sites hits (fun j => ¬ P j)).length = hits.length := by
  classical
  have e : (sites hits (fun j => ¬ P j)) =
      hits.filter (fun j => !decide (P j)) := by
    unfold sites
    apply congrArg (fun f => hits.filter f)
    funext j
    by_cases h : P j <;> simp [h]
  rw [e]
  exact filt_count hits (fun j => decide (P j))

def Zeros (hits : List J) (kill : J → X → C → Prop) (x : J → X) (c : C) (l : Nat) : Prop :=
  l ≤ (sites hits (fun j => kill j (x j) c)).length

def Possible (valid : J → X → Prop) (kill : J → X → C → Prop) (c : C) (j : J) : Prop :=
  ∃ y, valid j y ∧ kill j y c

/-- Paste simultaneous inputs on retained slots, using individual
choices on reserved slots and defaults elsewhere. -/
theorem paste [Nonempty X] (hits keep reserve : List J) (others : List C)
    (l : Nat) (r : J → Rank C) (valid : J → X → Prop) (kill : J → X → C → Prop)
    (nd : hits.Nodup) (c : C) (defaultOk : ∀ j, j∈hits → ∃ y, valid j y)
    (nr : reserve.Nodup) (hr : ∀ j, j∈reserve → j∈hits ∧ Possible valid kill c j)
    (hk : ∀ j, j∈keep → j∈hits ∧ j∉reserve)
    (sol : Solved keep others l r valid kill) :
    ∃ x, (∀ j, j∈hits → valid j (x j)) ∧ Zeros hits kill x c reserve.length ∧
      ∀ d, d∈others → Zeros hits kill x d l := by
  classical
  obtain ⟨g,y,hg,hy,hkill⟩ := sol
  have point : ∀ j, ∃ z, (j∈hits → valid j z) ∧ (j∈reserve → kill j z c) ∧
      (j∈keep → z=y j) := by
    intro j
    by_cases inKeep : j∈keep
    · exact ⟨y j,fun _ => hy j inKeep,fun e => False.elim ((hk j inKeep).2 e),fun _ => rfl⟩
    by_cases inRes : j∈reserve
    · obtain ⟨z,v,k⟩ := (hr j inRes).2
      exact ⟨z,fun _ => v,fun _ => k,fun e => False.elim (inKeep e)⟩
    by_cases inHits : j∈hits
    · obtain ⟨z,v⟩ := defaultOk j inHits
      exact ⟨z,fun _ => v,fun e => False.elim (inRes e),fun e => False.elim (inKeep e)⟩
    exact ⟨Classical.choice (inferInstance : Nonempty X),fun e => False.elim (inHits e),
      fun e => False.elim (inRes e),fun e => False.elim (inKeep e)⟩
  let x := fun j => Classical.choose (point j)
  have hx := fun j => Classical.choose_spec (point j)
  refine ⟨x,fun j => (hx j).1,?_,?_⟩
  · apply nr.length_le_of_subset
    intro j hj
    exact (sites_mem hits _ j).mpr ⟨(hr j hj).1,(hx j).2.1 hj⟩
  · intro d hd
    apply (count_iff_injection hits nd (fun j => kill j (x j) d) l).mpr
    refine ⟨g d,fun i => (hk _ (hg.1 d hd i)).1,hg.2.1 d hd,?_⟩
    intro i
    have e : x (g d i) = y (g d i) := (hx _).2.2 (hg.1 d hd i)
    rw [e]
    exact hkill d hd i

/-- The combinatorial owner proposition. Pressure expresses the
impossibility of cancelling every component s+1 times among hits. -/
theorem compulsory_owner [Nonempty C] [Nonempty J] [Nonempty X]
    (hits usable : List J) (comps : List C) (a s : Nat) (r : J → Rank C)
    (valid : J → X → Prop) (kill : J → X → C → Prop)
    (nd : hits.Nodup) (nu : usable.Nodup) (nc : comps.Nodup) (uh : usable ⊆ hits)
    (len : hits.length = a+s) (good : 2*(s+2)+s ≤ usable.length)
    (defaultOk : ∀ j, j∈hits → ∃ y, valid j y)
    (half : Half usable comps r) (realize : Realizes usable comps r valid kill)
    (pressure : ∀ x, (∀ j, j∈hits → valid j (x j)) →
      (∀ c, c∈comps → Zeros hits kill x c (s+1)) → False) :
    ∃ c, c∈comps ∧
      a ≤ (sites hits (fun j => ¬ Possible valid kill c j)).length ∧
      ((sites hits (fun j => ¬ Possible valid kill c j)).length = a →
       ∃ x, (∀ j, j∈hits → valid j (x j)) ∧ Zeros hits kill x c s ∧
         ∀ d, d∈comps → d≠c → Zeros hits kill x d (s+2)) := by
  classical
  rcases robust_alternative usable comps (s+1) r valid kill nu nc (by omega)
    half realize with success|⟨c,hc,_,rest⟩
  · obtain ⟨g,y,hg,hy,hkill⟩ := success
    have ok : ∀ j, ∃ z, (j∈hits → valid j z) ∧ (j∈usable → z=y j) := by
      intro j
      by_cases h : j∈usable
      · exact ⟨y j,fun _ => hy j h,fun _ => rfl⟩
      by_cases hh : j∈hits
      · obtain ⟨z,hz⟩ := defaultOk j hh
        exact ⟨z,fun _ => hz,fun e => False.elim (h e)⟩
      exact ⟨Classical.choice (inferInstance : Nonempty X),
        fun e => False.elim (hh e),fun e => False.elim (h e)⟩
    let x := fun j => Classical.choose (ok j)
    have hx := fun j => Classical.choose_spec (ok j)
    apply False.elim
    apply pressure x (fun j => (hx j).1)
    intro d hd
    apply (count_iff_injection hits nd (fun j => kill j (x j) d) (s+1)).mpr
    refine ⟨g d,fun i => uh (hg.1 d hd i),hg.2.1 d hd,?_⟩
    intro i
    have e : x (g d i) = y (g d i) := (hx _).2 (hg.1 d hd i)
    rw [e]
    exact hkill d hd i
  · let others := remaining comps [c]
    have ho : ∀ d, d∈others ↔ d∈comps ∧ d≠c := by
      intro d
      simp [others, remaining_mem]
    let free := sites hits (Possible valid kill c)
    have nf : free.Nodup := List.filter_sublist.nodup nd
    have run : ∀ b l : Nat, b≤free.length → s+1≤l → 2*l+b≤usable.length →
        ∃ x, (∀ j, j∈hits → valid j (x j)) ∧ Zeros hits kill x c b ∧
          ∀ d, d∈comps → d≠c → Zeros hits kill x d l := by
      intro b l bf sl gl
      let reserve := free.take b
      let keep := remaining usable reserve
      have br : reserve.length=b := by simp [reserve,Nat.min_eq_left bf]
      have kr : usable.length ≤ keep.length + reserve.length :=
        remaining_length usable reserve nu
      have ns : others.Nodup := (remaining_sublist comps [c]).nodup nc
      have no : c ∉ others := fun e => ((ho c).mp e).2 rfl
      have sol := rest keep others l (remaining_sublist usable reserve) ns
        (fun {d} h => ((ho d).mp h).1) no sl (by omega)
      have nr : reserve.Nodup := (List.take_sublist b free).nodup nf
      have hr : ∀ j, j∈reserve → j∈hits ∧ Possible valid kill c j :=
        fun j hj => (sites_mem hits _ j).mp (List.mem_of_mem_take hj)
      have hk : ∀ j, j∈keep → j∈hits ∧ j∉reserve := by
        intro j hj
        obtain ⟨u,v⟩ := (remaining_mem usable reserve j).mp hj
        exact ⟨uh u,v⟩
      obtain ⟨x,hx,hz,hd⟩ := paste hits keep reserve others l r valid kill nd c defaultOk nr hr hk sol
      rw [br] at hz
      exact ⟨x,hx,hz,fun d dm ne => hd d ((ho d).mpr ⟨dm,ne⟩)⟩
    have fl : free.length ≤ s := by
      apply Nat.le_of_not_gt
      intro ge
      obtain ⟨x,hx,hz,hd⟩ := run (s+1) (s+1) ge (by omega) (by omega)
      apply pressure x hx
      intro d dm
      by_cases he : d=c
      · subst d; exact hz
      · exact hd d dm he
    have sum : free.length + (sites hits (fun j => ¬ Possible valid kill c j)).length =
        hits.length := sites_split hits (Possible valid kill c)
    refine ⟨c,hc,by omega,?_⟩
    intro eq
    exact run s (s+2) (by omega) (by omega) (by omega)

#print axioms Transversal.sites_mem
#print axioms Transversal.sites_split
#print axioms Transversal.paste
#print axioms Transversal.compulsory_owner
end Transversal

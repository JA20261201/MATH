import Std

/-! Actual ordered-word alphabet enlargement, Hexagon 2612.13386v1 §4.2.
Slots and labels 0,...,q-1; 0 denotes the unit letter and q the fresh
radical letter in the enlarged alphabet. Every cost is computed by inverting
the row's letter assignment and summing that row's actual label weight. -/
namespace WordEnlarge

def schedule (W : List Nat) (s j : Nat) : Nat :=
  if j=s then 0 else W.getD (if j<s then j else j-1) 0

def sumRange (q : Nat) (f : Nat → Int) : Int := ((List.range q).map f).sum

theorem sumRange_succ (q : Nat) (f : Nat → Int) :
    sumRange (q+1) f = sumRange q f + f q := by
  simp [sumRange, List.range_succ]

theorem sumRange_congr (q : Nat) (f g : Nat → Int)
    (h : ∀ j < q, f j = g j) : sumRange q f = sumRange q g := by
  unfold sumRange
  congr 1
  apply List.map_congr_left
  intro j hj
  exact h j (List.mem_range.mp hj)

theorem sumRange_double (q : Nat) (f : Nat → Int) :
    sumRange q (fun j => 2*f j) = 2*sumRange q f := by
  induction q with
  | zero => simp [sumRange]
  | succ q ih => rw [sumRange_succ, sumRange_succ, ih]; omega

theorem sumRange_neg (q : Nat) (f : Nat → Int) :
    sumRange q (fun j => -f j) = -sumRange q f := by
  induction q with
  | zero => simp [sumRange]
  | succ q ih => rw [sumRange_succ, sumRange_succ, ih]; omega

theorem sumRange_replace (q s : Nat) (f : Nat → Int) (v : Int) (hs : s<q) :
    sumRange q (fun j => if j=s then v else f j) = sumRange q f - f s + v := by
  induction q with
  | zero => omega
  | succ q ih =>
    rw [sumRange_succ,sumRange_succ]
    by_cases he : q=s
    · subst s
      have h := sumRange_congr q (fun j => if j=q then v else f j) f
        (fun j hj => by simp [show j≠q by omega])
      rw [h]
      simp
    · have hs' : s<q := by omega
      rw [ih hs']
      simp [he]
      omega

theorem getD_append_left (W : List Nat) (a i : Nat) (hi : i<W.length) :
    (W++[a]).getD i 0 = W.getD i 0 := by
  simp only [List.getD_eq_getElem?_getD, List.getElem?_append_left hi]

theorem getD_append_last (W : List Nat) (a : Nat) :
    (W++[a]).getD W.length 0 = a := by
  simp [List.getD_eq_getElem?_getD]

theorem getD_replicate' (q a i : Nat) (hi : i<q) :
    (List.replicate q a).getD i 0 = a := by
  simp [List.getD_eq_getElem?_getD,List.getElem?_replicate_of_lt hi]

/-- Reading a list in its natural index order. -/
theorem range_read (W : List Nat) :
    (List.range W.length).map (fun j => W.getD j 0)=W := by
  induction W with
  | nil => rfl
  | cons a W ih =>
    simp only [List.length_cons,List.range_succ_eq_map,List.map_cons,List.map_map,Function.comp_def]
    simp only [List.getD_cons_zero,List.getD_cons_succ,ih]

/-- The pointwise schedule is literally insertion of one unit into the
ordered word, not merely a formal cost list. -/
theorem schedule_list (W : List Nat) (s : Nat) (hs : s≤W.length) :
    (List.range (W.length+1)).map (schedule W s) = W.take s++[0]++W.drop s := by
  induction W generalizing s with
  | nil =>
    have he : s=0 := by simpa using hs
    subst s
    rfl
  | cons a W ih =>
    cases s with
    | zero =>
      rw [List.range_succ_eq_map,List.map_cons,List.map_map]
      have htail : ∀ j, schedule (a::W) 0 (j+1)=(a::W).getD j 0 := by
        intro j
        simp [schedule]
      have hmap : (List.range (a::W).length).map (schedule (a::W) 0 ∘ Nat.succ) =
          (List.range (a::W).length).map (fun j => (a::W).getD j 0) :=
        List.map_congr_left (fun j _ => htail j)
      rw [hmap,range_read]
      simp [schedule]
    | succ s =>
      simp only [List.length_cons, Nat.succ_le_succ_iff] at hs
      have htail : ∀ j, schedule (a::W) (s+1) (j+1)=schedule W s j := by
        intro j
        by_cases he : j=s
        · subst j; simp [schedule]
        · by_cases ht : j<s
          · simp [schedule,he,show j+1<s+1 by omega,ht]
          · have hj : 0<j := by omega
            simp only [schedule,ite_eq_right (show j+1≠s+1 by omega),ite_eq_right he,
              ite_eq_right (show ¬ j+1<s+1 by omega),ite_eq_right ht,Nat.add_sub_cancel]
            have he' : j=(j-1)+1 := by omega
            conv => lhs; arg 2; rw [he']
            rw [List.getD_cons_succ]
      rw [show (a::W).length+1=(W.length+1)+1 by simp,List.range_succ_eq_map,List.map_cons,List.map_map]
      have hmap : (List.range (W.length+1)).map (schedule (a::W) (s+1) ∘ Nat.succ) =
          (List.range (W.length+1)).map (schedule W s) := List.map_congr_left (fun j _ => htail j)
      rw [hmap,ih s hs]
      simp [schedule,List.take_succ_cons,List.drop_succ_cons]

/-- Zipping a row list against a function of that same list. -/
theorem zip_map_self {A B C : Type} (xs : List A) (f : A → B) (g : A → B → C) :
    List.zipWith g xs (xs.map f)=xs.map (fun x => g x (f x)) := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp [ih]

structure Table where
  q : Nat
  qlarge : 2 ≤ q
  letter : Nat → Nat → Nat
  inv : Nat → Nat → Nat
  weight : Nat → Nat → Int
  word : Nat → List Nat
  wordlen : ∀ h<q, (word h).length = q-1
  radical : ∀ h<q, ∀ a ∈ word h, 0<a ∧ a<q
  letterRange : ∀ j<q, ∀ h<q, letter j h<q
  invRange : ∀ j<q, ∀ a<q, inv j a<q
  letterInv : ∀ j<q, ∀ a<q, letter j (inv j a)=a
  invLetter : ∀ j<q, ∀ h<q, inv j (letter j h)=h
  unit : ∀ j<q, ∀ h<q, letter j h=0 ↔ j=h
  diagonal : ∀ h<q, ∀ j<q, letter j h=schedule (word h) h j
  distinct : ∀ h<q, ∀ k<q, word h=word k → h=k

namespace Table
variable (T : Table)

def oldCost (h s : Nat) : Int :=
  sumRange T.q (fun j => T.weight j (T.inv j (schedule (T.word h) s j)))

def Strict : Prop := ∀ h<T.q, ∀ s<T.q, s≠h → T.oldCost h h<T.oldCost h s

def last : Nat := T.q-1

def g (h : Nat) : Nat := if h=0 then T.q else T.letter 0 h

def enlargedWord (h : Nat) : List Nat :=
  if h<T.q then T.word h++[T.g h] else List.replicate T.q T.q

def enlargedLetter (j h : Nat) : Nat :=
  if j=T.q then (if h=T.q then 0 else T.g h)
  else if h=T.q then T.q else T.letter j h

def enlargedInv (j a : Nat) : Nat :=
  if j=T.q then (if a=0 then T.q else if a=T.q then 0 else T.inv 0 a)
  else if a=T.q then T.q else T.inv j a

def prefixCost (h : Nat) : Int :=
  sumRange T.q (fun j => T.weight j (T.inv j ((T.word h++[T.g h]).getD j 0)))

def D : Int := 2*T.weight T.last T.last-1

def V (h : Nat) : Int :=
  if h=0 then -T.D else 2*T.prefixCost h-2*T.oldCost h h-1

def L (j : Nat) : Int :=
  if j=T.last then 0 else max 0 (T.D-2*T.weight j j+1)

def enlargedWeight (j h : Nat) : Int :=
  if j=T.q then (if h=T.q then 0 else T.V h)
  else if h=T.q then -T.L j else 2*T.weight j h

def newCost (h s : Nat) : Int :=
  sumRange (T.q+1) (fun j => T.enlargedWeight j
    (T.enlargedInv j (schedule (T.enlargedWord h) s j)))

theorem qpos : 0<T.q := by have h:=T.qlarge; omega
theorem last_lt : T.last<T.q := by unfold last; have h:=T.qlarge; omega
theorem last_ne_zero : T.last≠0 := by unfold last; have h:=T.qlarge; omega
theorem last_succ : T.last+1=T.q := by unfold last; have h:=T.qlarge; omega

theorem unit_inv (j : Nat) (hj : j<T.q) : T.inv j 0=j := by
  have he := (T.unit j hj j hj).mpr rfl
  rw [← he,T.invLetter j hj j hj]

theorem word_value_radical (h i : Nat) (hh : h<T.q) (hi : i<(T.word h).length) :
    0<(T.word h).getD i 0 ∧ (T.word h).getD i 0<T.q := by
  rw [← List.getElem_eq_getD (h:=hi)]
  exact T.radical h hh _ (List.getElem_mem hi)

theorem schedule_range (h s j : Nat) (hh : h<T.q) (hs : s<T.q) (hj : j<T.q) :
    schedule (T.word h) s j<T.q := by
  unfold schedule
  split
  · exact T.qpos
  · rename_i ne
    have hl := T.wordlen h hh
    split
    · exact (T.word_value_radical h j hh (by omega)).2
    · exact (T.word_value_radical h (j-1) hh (by omega)).2

/-- The concrete selected input labels of a specified word and unit slot. -/
def scheduledLabels (h s : Nat) : List Nat :=
  (List.range T.q).map (fun j => T.inv j (schedule (T.word h) s j))

def produced (xs : List Nat) : List Nat := List.zipWith T.letter (List.range T.q) xs

def actualCost (xs : List Nat) : Int := (List.zipWith T.weight (List.range T.q) xs).sum

theorem scheduled_actual_cost (h s : Nat) : T.actualCost (T.scheduledLabels h s)=T.oldCost h s := by
  simp [actualCost,scheduledLabels,oldCost,sumRange,zip_map_self]

theorem scheduled_produces (h s : Nat) (hh : h<T.q) (hs : s<T.q) :
    T.produced (T.scheduledLabels h s) = (T.word h).take s++[0]++(T.word h).drop s := by
  simp only [produced,scheduledLabels,zip_map_self]
  have he : (List.range T.q).map (fun j => T.letter j (T.inv j (schedule (T.word h) s j))) =
      (List.range T.q).map (schedule (T.word h) s) := by
    apply List.map_congr_left
    intro j hj
    have hj' := List.mem_range.mp hj
    exact T.letterInv j hj' _ (T.schedule_range h s j hh hs hj')
  rw [he]
  have hl := T.wordlen h hh
  have hq : T.q=(T.word h).length+1 := by omega
  rw [hq,schedule_list _ _ (by omega)]

theorem scheduled_word (h s : Nat) (hh : h<T.q) (hs : s<T.q) :
    (T.produced (T.scheduledLabels h s)).filter (fun a => a != 0)=T.word h := by
  rw [T.scheduled_produces h s hh hs]
  have htake : ((T.word h).take s).filter (fun a => a != 0)=(T.word h).take s := by
    apply List.filter_eq_self.mpr
    intro a ha
    have hr := (T.radical h hh a (List.mem_of_mem_take ha)).1
    simp [show a≠0 by omega]
  have hdrop : ((T.word h).drop s).filter (fun a => a != 0)=(T.word h).drop s := by
    apply List.filter_eq_self.mpr
    intro a ha
    have hr := (T.radical h hh a (List.mem_of_mem_drop ha)).1
    simp [show a≠0 by omega]
  simp [List.filter_append,htake,hdrop]

theorem old_slot_schedule (h s j : Nat) (hh : h<T.q) (hs : s<T.q) (hj : j<T.q) :
    schedule (T.enlargedWord h) s j = schedule (T.word h) s j := by
  simp only [enlargedWord, ite_eq_left hh, schedule]
  by_cases he : j=s
  · simp [he]
  · simp only [ite_eq_right he]
    have hl := T.wordlen h hh
    split
    · exact getD_append_left _ _ _ (by omega)
    · exact getD_append_left _ _ _ (by omega)

theorem g_range (h : Nat) (hh : h<T.q) : 0<T.g h ∧ T.g h≤T.q := by
  by_cases he : h=0
  · simp [g,he,T.qpos]
  · have hr := T.letterRange 0 T.qpos h hh
    have hn : T.letter 0 h≠0 := fun hz => he ((T.unit 0 T.qpos h hh).mp hz).symm
    simp [g,he]
    omega

theorem inv_g (h : Nat) (hh : h<T.q) : T.enlargedInv T.q (T.g h)=h := by
  by_cases he : h=0
  · subst h
    simp [g,enlargedInv,show T.q≠0 by have hh:=T.qlarge; omega]
  · have hr := T.letterRange 0 T.qpos h hh
    have hn : T.letter 0 h≠0 := fun hz => he ((T.unit 0 T.qpos h hh).mp hz).symm
    simp [g,he,enlargedInv,hn,show T.letter 0 h≠T.q by omega,T.invLetter 0 T.qpos h hh]

theorem old_slot_cost (h s j : Nat) (hh : h<T.q) (hs : s<T.q) (hj : j<T.q) :
    T.enlargedWeight j (T.enlargedInv j (schedule (T.enlargedWord h) s j)) =
      2*T.weight j (T.inv j (schedule (T.word h) s j)) := by
  rw [T.old_slot_schedule h s j hh hs hj]
  have hr := T.schedule_range h s j hh hs hj
  have hi := T.invRange j hj _ hr
  simp [enlargedInv,enlargedWeight,show j≠T.q by omega,
    show schedule (T.word h) s j≠T.q by omega,show T.inv j (schedule (T.word h) s j)≠T.q by omega]

/-- §4.2 first case: both output word and unit slot old. -/
theorem old_old (h s : Nat) (hh : h<T.q) (hs : s<T.q) :
    T.newCost h s = 2*T.oldCost h s+T.V h := by
  unfold newCost
  rw [sumRange_succ]
  have hsum := sumRange_congr T.q _ _ (T.old_slot_cost h s · hh hs ·)
  rw [hsum,sumRange_double]
  have hlen := T.wordlen h hh
  have hsch : schedule (T.enlargedWord h) s T.q=T.g h := by
    simp only [enlargedWord,ite_eq_left hh,schedule,ite_eq_right (show T.q≠s by omega),
      ite_eq_right (show ¬T.q<s by omega)]
    rw [← hlen,getD_append_last]
  rw [hsch,T.inv_g h hh]
  simp [enlargedWeight,show h≠T.q by omega,oldCost]

/-- §4.2 second case: old non-special word, fresh unit slot. -/
theorem old_new_regular (h : Nat) (hh : h<T.q) (hne : h≠0) :
    T.newCost h T.q=2*T.prefixCost h := by
  unfold newCost
  rw [sumRange_succ]
  have hg := T.letterRange 0 T.qpos h hh
  have hw := T.wordlen h hh
  have hsum : ∀ j<T.q,
    T.enlargedWeight j (T.enlargedInv j (schedule (T.enlargedWord h) T.q j)) =
    2*T.weight j (T.inv j ((T.word h++[T.g h]).getD j 0)) := by
    intro j hj
    have ha : ((T.word h++[T.g h]).getD j 0)<T.q := by
      by_cases hjl : j<(T.word h).length
      · rw [getD_append_left _ _ _ hjl]
        exact (T.word_value_radical h j hh hjl).2
      · have he : j=(T.word h).length := by omega
        rw [he,getD_append_last]
        simpa [g,hne] using hg
    have hi := T.invRange j hj _ ha
    simp only [schedule,enlargedWord,ite_eq_left hh,ite_eq_right (show j≠T.q by omega),ite_eq_left hj]
    simp only [enlargedInv,ite_eq_right (show j≠T.q by omega),
      ite_eq_right (show (T.word h++[T.g h]).getD j 0≠T.q by omega),
      enlargedWeight,ite_eq_right (show T.inv j ((T.word h++[T.g h]).getD j 0)≠T.q by omega)]
  rw [sumRange_congr _ _ _ hsum,sumRange_double]
  simp [schedule,enlargedInv,enlargedWeight,prefixCost]

/-- §4.2 special old word with fresh unit slot: only old last slot changes
from its unit to the newly introduced radical letter. -/
theorem old_new_special : T.newCost 0 T.q =
    2*T.oldCost 0 T.last-2*T.weight T.last T.last-T.L T.last := by
  have hh := T.qpos
  have hl := T.wordlen 0 hh
  have hlast := T.last_lt
  unfold newCost oldCost
  rw [sumRange_succ]
  have hq := T.last_succ
  have hsplit (f : Nat → Int) : sumRange T.q f = sumRange T.last f + f T.last := by
    calc sumRange T.q f = sumRange (T.last+1) f := congrArg (fun q => sumRange q f) hq.symm
         _ = _ := sumRange_succ _ _
  rw [hsplit,hsplit]
  have hc : ∀ j<T.last,
      T.enlargedWeight j (T.enlargedInv j (schedule (T.enlargedWord 0) T.q j)) =
      2*T.weight j (T.inv j (schedule (T.word 0) T.last j)) := by
    intro j hj
    have hjq : j<T.q := by omega
    have hjw : j<(T.word 0).length := by unfold last at hj; omega
    have hr := (T.word_value_radical 0 j hh hjw).2
    have hi := T.invRange j hjq _ hr
    simp only [schedule,enlargedWord,ite_eq_left hh,ite_eq_right (show j≠T.q by omega),ite_eq_left hjq,
      ite_eq_right (show j≠T.last by omega),ite_eq_left hj,getD_append_left _ _ _ hjw]
    simp only [enlargedInv,ite_eq_right (show j≠T.q by omega),
      ite_eq_right (show (T.word 0).getD j 0≠T.q by omega),enlargedWeight,
      ite_eq_right (show T.inv j ((T.word 0).getD j 0)≠T.q by omega)]
  rw [sumRange_congr _ _ _ hc,sumRange_double]
  have hs : schedule (T.enlargedWord 0) T.q T.last=T.q := by
    simp only [schedule,enlargedWord,ite_eq_left hh,ite_eq_right (show T.last≠T.q by omega),ite_eq_left hlast]
    have he : T.last=(T.word 0).length := hl.symm
    rw [he,getD_append_last]
    simp [g]
  rw [hs]
  simp [schedule,enlargedInv,enlargedWeight,show T.last≠T.q by omega,T.unit_inv T.last hlast]
  omega

/-- §4.2 new word, old unit slot. The old rows use the new radical except
for the replaced row, where the actual old unit weight is charged. -/
theorem new_old (s : Nat) (hs : s<T.q) :
    T.newCost T.q s = -sumRange T.q T.L + T.L s + 2*T.weight s s + T.V 0 := by
  unfold newCost
  rw [sumRange_succ]
  have hsum : ∀ j<T.q,
    T.enlargedWeight j (T.enlargedInv j (schedule (T.enlargedWord T.q) s j)) =
    if j=s then 2*T.weight s s else -T.L j := by
    intro j hj
    by_cases he : j=s
    · subst j
      simp [schedule,enlargedInv,enlargedWeight,show s≠T.q by omega,show 0≠T.q by omega,T.unit_inv s hs]
    · have hidx : (if j<s then j else j-1)<T.q := by split <;> omega
      simp only [schedule,ite_eq_right he,enlargedWord,ite_eq_right (show ¬T.q<T.q by omega),getD_replicate' _ _ _ hidx]
      simp [enlargedInv,enlargedWeight,show j≠T.q by omega]
  rw [sumRange_congr _ _ _ hsum,sumRange_replace T.q s _ _ hs,sumRange_neg]
  have hidx : T.q-1<T.q := by have h:=T.qlarge; omega
  simp only [schedule,enlargedWord,ite_eq_right (show ¬T.q<T.q by omega),ite_eq_right (show T.q≠s by omega),
    ite_eq_right (show ¬T.q<s by omega),getD_replicate' _ _ _ hidx]
  simp [enlargedInv,enlargedWeight,show T.q≠0 by omega]
  omega

/-- §4.2 new word, own unit slot. -/
theorem new_new : T.newCost T.q T.q = -sumRange T.q T.L := by
  unfold newCost
  rw [sumRange_succ]
  have hsum : ∀ j<T.q,
      T.enlargedWeight j (T.enlargedInv j (schedule (T.enlargedWord T.q) T.q j)) = -T.L j := by
    intro j hj
    simp only [schedule,enlargedWord,ite_eq_right (show ¬T.q<T.q by omega),ite_eq_right (show j≠T.q by omega),ite_eq_left hj,getD_replicate' _ _ _ hj]
    simp [enlargedInv,enlargedWeight,show j≠T.q by omega]
  rw [sumRange_congr _ _ _ hsum,sumRange_neg]
  simp [schedule,enlargedInv,enlargedWeight]

/-- Real cost strictness follows from the old strict margins, not from
assumed recurrences for the new words. -/
theorem enlarged_strict (hold : T.Strict) :
    ∀ h<T.q+1, ∀ s<T.q+1, s≠h → T.newCost h h<T.newCost h s := by
  intro h hh s hs hne
  by_cases ho : h<T.q
  · rw [T.old_old h h ho ho]
    by_cases so : s<T.q
    · rw [T.old_old h s ho so]
      have he := hold h ho s so hne
      omega
    · have he : s=T.q := by omega
      subst s
      by_cases hz : h=0
      · subst h
        rw [T.old_new_special]
        have hm := hold 0 T.qpos T.last T.last_lt T.last_ne_zero
        simp [L,V,D]
        omega
      · rw [T.old_new_regular h ho hz]
        simp [V,hz]
        omega
  · have he : h=T.q := by omega
    subst h
    have so : s<T.q := by omega
    rw [T.new_new,T.new_old s so]
    simp [V,D,L]
    split
    · rename_i he
      subst s
      omega
    · simp only [Int.max_def]
      split <;> omega

/-! The new rows really are permutations of the enlarged low alphabet,
with the old and new diagonal words obtained from the actual assignments. -/

theorem g_ne_zero (h : Nat) (hh : h<T.q) : T.g h≠0 := by
  have hg := (T.g_range h hh).1
  omega

theorem inv_old_radical (a : Nat) (ha : 0<a) (haq : a<T.q) : T.inv 0 a≠0 := by
  intro he
  have hh := T.letterInv 0 T.qpos a haq
  rw [he,(T.unit 0 T.qpos 0 T.qpos).mpr rfl] at hh
  omega

theorem enlarged_letter_range (j : Nat) (hj : j<T.q+1) (h : Nat) (hh : h<T.q+1) :
    T.enlargedLetter j h<T.q+1 := by
  unfold enlargedLetter
  by_cases he : j=T.q
  · simp only [ite_eq_left he]
    by_cases hz : h=T.q
    · simp [hz]
    · have hl : h<T.q := by omega
      have hg := (T.g_range h hl).2
      simp [hz]
      omega
  · simp only [ite_eq_right he]
    by_cases hz : h=T.q
    · simp [hz]
    · have hr := T.letterRange j (by omega) h (by omega)
      simp [hz]
      omega

theorem enlarged_inv_range (j : Nat) (hj : j<T.q+1) (a : Nat) (ha : a<T.q+1) :
    T.enlargedInv j a<T.q+1 := by
  unfold enlargedInv
  by_cases he : j=T.q
  · simp only [ite_eq_left he]
    by_cases ha0 : a=0
    · simp [ha0]
    · simp only [ite_eq_right ha0]
      by_cases haq : a=T.q
      · simp [haq]
      · have hi := T.invRange 0 T.qpos a (by omega)
        simp [haq]
        omega
  · simp only [ite_eq_right he]
    by_cases haq : a=T.q
    · simp [haq]
    · have hi := T.invRange j (by omega) a (by omega)
      simp [haq]
      omega

theorem enlarged_letter_inv (j : Nat) (hj : j<T.q+1) (a : Nat) (ha : a<T.q+1) :
    T.enlargedLetter j (T.enlargedInv j a)=a := by
  by_cases he : j=T.q
  · subst j
    by_cases ha0 : a=0
    · subst a
      simp [enlargedInv,enlargedLetter]
    · by_cases haq : a=T.q
      · subst a
        simp [enlargedInv,enlargedLetter,g,show T.q≠0 by omega,show 0≠T.q by omega]
      · have hl : a<T.q := by omega
        have hp : 0<a := by omega
        have hir := T.invRange 0 T.qpos a hl
        have hi0 := T.inv_old_radical a hp hl
        simp [enlargedInv,enlargedLetter,ha0,haq,show T.inv 0 a≠T.q by omega,g,hi0,T.letterInv 0 T.qpos a hl]
  · have hjl : j<T.q := by omega
    by_cases haq : a=T.q
    · subst a
      simp [enlargedInv,enlargedLetter,he]
    · have hl : a<T.q := by omega
      have hir := T.invRange j hjl a hl
      simp [enlargedInv,enlargedLetter,he,haq,show T.inv j a≠T.q by omega,T.letterInv j hjl a hl]

theorem enlarged_inv_letter (j : Nat) (hj : j<T.q+1) (h : Nat) (hh : h<T.q+1) :
    T.enlargedInv j (T.enlargedLetter j h)=h := by
  by_cases he : j=T.q
  · subst j
    by_cases hq : h=T.q
    · subst h
      simp [enlargedInv,enlargedLetter]
    · have hl : h<T.q := by omega
      simpa [enlargedLetter,hq] using T.inv_g h hl
  · have hjl : j<T.q := by omega
    by_cases hq : h=T.q
    · subst h
      simp [enlargedInv,enlargedLetter,he]
    · have hl : h<T.q := by omega
      have hr := T.letterRange j hjl h hl
      simp [enlargedInv,enlargedLetter,he,hq,show T.letter j h≠T.q by omega,T.invLetter j hjl h hl]

theorem enlarged_unit (j : Nat) (hj : j<T.q+1) (h : Nat) (hh : h<T.q+1) :
    T.enlargedLetter j h=0 ↔ j=h := by
  by_cases he : j=T.q
  · subst j
    by_cases hq : h=T.q
    · simp [enlargedLetter,hq]
    · have hl : h<T.q := by omega
      simp [enlargedLetter,hq,T.g_ne_zero h hl,Ne.symm hq]
  · have hjl : j<T.q := by omega
    by_cases hq : h=T.q
    · subst h
      simp [enlargedLetter,he,show T.q≠0 by omega]
    · have hl : h<T.q := by omega
      simpa [enlargedLetter,he,hq] using T.unit j hjl h hl

theorem enlarged_wordlen (h : Nat) (_hh : h<T.q+1) :
    (T.enlargedWord h).length=T.q := by
  by_cases hl : h<T.q
  · simp [enlargedWord,hl,T.wordlen h hl]
    have hp := T.qpos
    omega
  · simp [enlargedWord,hl]

theorem enlarged_radical (h : Nat) (hh : h<T.q+1) (a : Nat) (ha : a∈T.enlargedWord h) :
    0<a ∧ a<T.q+1 := by
  by_cases hl : h<T.q
  · have hm : a∈T.word h ∨ a=T.g h := by simpa [enlargedWord,hl] using ha
    rcases hm with hm|hm
    · obtain ⟨hp,hr⟩ := T.radical h hl a hm
      omega
    · subst a
      obtain ⟨hp,hr⟩ := T.g_range h hl
      omega
  · have he : a=T.q := by
      simp [enlargedWord,hl] at ha
      exact ha.2
    subst a
    have hp := T.qpos
    omega

theorem enlarged_diagonal (h : Nat) (hh : h<T.q+1) (j : Nat) (hj : j<T.q+1) :
    T.enlargedLetter j h=schedule (T.enlargedWord h) h j := by
  by_cases hl : h<T.q
  · by_cases jl : j<T.q
    · rw [T.old_slot_schedule h h j hl hl jl,← T.diagonal h hl j jl]
      simp [enlargedLetter,show h≠T.q by omega,show j≠T.q by omega]
    · have he : j=T.q := by omega
      subst j
      have hlen := T.wordlen h hl
      simp only [enlargedLetter,ite_true,ite_eq_right (show h≠T.q by omega),
        schedule,ite_eq_right (show T.q≠h by omega),ite_eq_right (show ¬T.q<h by omega),
        enlargedWord,ite_eq_left hl]
      rw [← hlen,getD_append_last]
  · have he : h=T.q := by omega
    subst h
    by_cases jl : j<T.q
    · simp only [enlargedLetter,ite_true,
        schedule,ite_eq_right (show j≠T.q by omega),ite_eq_left jl,enlargedWord,
        ite_eq_right (show ¬T.q<T.q by omega),getD_replicate' _ _ _ jl]
    · have he : j=T.q := by omega
      subst j
      simp [enlargedLetter,schedule]

theorem enlarged_distinct (h : Nat) (hh : h<T.q+1) (k : Nat) (hk : k<T.q+1)
    (he : T.enlargedWord h=T.enlargedWord k) : h=k := by
  by_cases hl : h<T.q
  · by_cases kl : k<T.q
    · simp only [enlargedWord,ite_eq_left hl,ite_eq_left kl] at he
      have ht := congrArg (fun w : List Nat => w.take (T.q-1)) he
      rw [← T.wordlen h hl,List.take_append_length] at ht
      have hlen : (T.word h).length=(T.word k).length := by rw [T.wordlen h hl,T.wordlen k kl]
      rw [hlen,List.take_append_length] at ht
      exact T.distinct h hl k kl ht
    · have hq : k=T.q := by omega
      subst k
      have hw := T.wordlen h hl
      have hp : 0<(T.word h).length := by have h:=T.qlarge; omega
      have hr := (T.word_value_radical h 0 hl hp).2
      have hc := congrArg (fun w : List Nat => w.getD 0 0) he
      simp only [enlargedWord,ite_eq_left hl,ite_eq_right (show ¬T.q<T.q by omega),
        getD_append_left _ _ _ hp,getD_replicate' _ _ _ T.qpos] at hc
      omega
  · by_cases kl : k<T.q
    · have hq : h=T.q := by omega
      subst h
      have hw := T.wordlen k kl
      have hp : 0<(T.word k).length := by have h:=T.qlarge; omega
      have hr := (T.word_value_radical k 0 kl hp).2
      have hc := congrArg (fun w : List Nat => w.getD 0 0) he
      simp only [enlargedWord,ite_eq_left kl,ite_eq_right (show ¬T.q<T.q by omega),
        getD_append_left _ _ _ hp,getD_replicate' _ _ _ T.qpos] at hc
      omega
    · omega

/-- The enlargement is an actual valid alphabet table, not just a table
of asserted numerical costs. -/
def enlarge : Table where
  q := T.q+1
  qlarge := by have h:=T.qlarge; omega
  letter := T.enlargedLetter
  inv := T.enlargedInv
  weight := T.enlargedWeight
  word := T.enlargedWord
  wordlen := by intro h hh; simpa using T.enlarged_wordlen h hh
  radical := T.enlarged_radical
  letterRange := T.enlarged_letter_range
  invRange := T.enlarged_inv_range
  letterInv := T.enlarged_letter_inv
  invLetter := T.enlarged_inv_letter
  unit := T.enlarged_unit
  diagonal := T.enlarged_diagonal
  distinct := T.enlarged_distinct

theorem enlarge_strict (hold : T.Strict) : T.enlarge.Strict :=
  T.enlarged_strict hold

/-- Any strict actual starting table can be enlarged arbitrarily many times. -/
def iterate : Nat → Table
  | 0 => T
  | n+1 => (iterate n).enlarge

theorem iterate_strict (hold : T.Strict) (n : Nat) : (T.iterate n).Strict := by
  induction n with
  | zero => exact hold
  | succ n ih => exact (T.iterate n).enlarge_strict ih

theorem iterate_size (n : Nat) : (T.iterate n).q=T.q+n := by
  induction n with
  | zero => rfl
  | succ n ih => change (T.iterate n).q+1=T.q+(n+1); omega

end Table

/-- The explicit published seed, with inverse rows derived by inspection
and verified below using both inverse identities. -/
def seedLetter (j h : Nat) : Nat :=
  (([[0,1,2,3],[2,0,1,3],[2,3,0,1],[1,2,3,0]] : List (List Nat)).getD j []).getD h 0

def seedInverse (j a : Nat) : Nat :=
  (([[0,1,2,3],[1,2,0,3],[2,3,0,1],[3,0,1,2]] : List (List Nat)).getD j []).getD a 0

def seedWeight (j h : Nat) : Int :=
  (([[-2,-7,0,-2],[1,0,-4,0],[0,0,1,-1],[0,-1,-2,0]] : List (List Int)).getD j []).getD h 0

def seedWord (h : Nat) : List Nat := ([[2,2,1],[1,3,2],[2,1,3],[3,3,1]] : List (List Nat)).getD h []

theorem allFour {P : Nat → Prop} (h0 : P 0) (h1 : P 1) (h2 : P 2) (h3 : P 3) :
    ∀ i<4, P i := by
  intro i hi
  have he : i=0 ∨ i=1 ∨ i=2 ∨ i=3 := by omega
  rcases he with h|h|h|h <;> subst i <;> assumption

/-- This is the actual seed rather than the printed cost matrix. -/
def seed : Table where
  q := 4
  qlarge := by decide
  letter := seedLetter
  inv := seedInverse
  weight := seedWeight
  word := seedWord
  wordlen := by apply allFour <;> decide
  radical := by
    apply allFour <;> simp [seedWord] <;> omega
  letterRange := by apply allFour <;> apply allFour <;> decide
  invRange := by apply allFour <;> apply allFour <;> decide
  letterInv := by apply allFour <;> apply allFour <;> decide
  invLetter := by apply allFour <;> apply allFour <;> decide
  unit := by apply allFour <;> apply allFour <;> decide
  diagonal := by apply allFour <;> apply allFour <;> decide
  distinct := by apply allFour <;> apply allFour <;> decide

theorem seed_strict : seed.Strict := by
  change ∀ h<4, ∀ s<4, s≠h → seed.oldCost h h<seed.oldCost h s
  apply allFour <;> apply allFour <;> decide

/-- Actual ordered tables of every size q=4+n with strict margins. -/
theorem all_sizes (n : Nat) :
    ∃ T : Table, T.q=4+n ∧ T.Strict :=
  ⟨seed.iterate n,seed.iterate_size n,seed.iterate_strict seed_strict n⟩

#print axioms WordEnlarge.seed_strict
#print axioms WordEnlarge.all_sizes
#print axioms WordEnlarge.schedule_list
#print axioms WordEnlarge.Table.scheduled_produces
#print axioms WordEnlarge.Table.scheduled_actual_cost
#print axioms WordEnlarge.Table.scheduled_word
#print axioms WordEnlarge.Table.old_old
#print axioms WordEnlarge.Table.old_new_regular
#print axioms WordEnlarge.Table.old_new_special
#print axioms WordEnlarge.Table.new_old
#print axioms WordEnlarge.Table.new_new
#print axioms WordEnlarge.Table.enlarged_strict
#print axioms WordEnlarge.Table.enlarged_letter_inv
#print axioms WordEnlarge.Table.enlarged_inv_letter
#print axioms WordEnlarge.Table.enlarged_diagonal
#print axioms WordEnlarge.Table.enlarged_distinct
#print axioms WordEnlarge.Table.enlarge
#print axioms WordEnlarge.Table.iterate_strict
#print axioms WordEnlarge.Table.iterate_size
end WordEnlarge


/-!
Suffix for WordEnlarge.lean: exhaustive classification of every actual
input list that produces a specified old ordered word. No cost hypothesis
is used until after the unique-zero insertion and inverse-label recovery.
-/
namespace WordEnlarge.Table

/-- Filtering removes nothing if it does not change the list length. -/
theorem nonzero_filter_eq_self_of_length (ys : List Nat)
    (hlen : (ys.filter (fun a => a != 0)).length = ys.length) :
    ys.filter (fun a => a != 0) = ys := by
  induction ys with
  | nil => rfl
  | cons a ys ih =>
    by_cases ha : a = 0
    · subst a
      have hle := List.length_filter_le (fun a : Nat => a != 0) ys
      simp at hlen
      omega
    · have ht : (ys.filter (fun a => a != 0)).length = ys.length := by
        simpa [ha] using hlen
      simp [ha, ih ht]

/-- If removing zero letters reduces the length by exactly one, the
original list is obtained by inserting a single zero at an actual slot.
This is an ordered-list statement, not just a count of zeros. -/
theorem nonzero_filter_one_insertion (ys : List Nat)
    (hlen : ys.length = (ys.filter (fun a => a != 0)).length + 1) :
    ∃ s < ys.length,
      ys = (ys.filter (fun a => a != 0)).take s ++ [0] ++
        (ys.filter (fun a => a != 0)).drop s := by
  induction ys with
  | nil => simp at hlen
  | cons a ys ih =>
    by_cases ha : a = 0
    · subst a
      have ht : (ys.filter (fun a => a != 0)).length = ys.length := by
        simp at hlen
        omega
      have he := nonzero_filter_eq_self_of_length ys ht
      refine ⟨0, by simp, ?_⟩
      simp [he]
    · have ht : ys.length = (ys.filter (fun a => a != 0)).length + 1 := by
        simp [ha] at hlen
        omega
      obtain ⟨s, hs, he⟩ := ih ht
      refine ⟨s+1, by simp only [List.length_cons]; omega, ?_⟩
      simp only [List.filter_cons, bne_iff_ne, ite_eq_left ha,
        List.take_succ_cons, List.drop_succ_cons, List.cons_append]
      exact congrArg (fun ws => a :: ws) he

variable (T : Table)

theorem produced_length_full (xs : List Nat) (hlen : xs.length = T.q) :
    (T.produced xs).length = T.q := by
  simp [produced, List.length_zipWith, hlen]

/-- The actual produced list is the index-ordered row-wise letter map. -/
theorem produced_map_read (xs : List Nat) (hlen : xs.length = T.q) :
    T.produced xs =
      (List.range T.q).map (fun j => T.letter j (xs.getD j 0)) := by
  have hread : (List.range T.q).map (fun j => xs.getD j 0) = xs := by
    rw [← hlen, range_read]
  unfold produced
  calc
    List.zipWith T.letter (List.range T.q) xs =
        List.zipWith T.letter (List.range T.q) ((List.range T.q).map (fun j => xs.getD j 0)) :=
      congrArg (List.zipWith T.letter (List.range T.q)) hread.symm
    _ = _ := zip_map_self (List.range T.q) (fun j => xs.getD j 0) T.letter

/-- If an actual input produces a specified word after deleting unit
letters, it equals one scheduled input, without any cost assumption. -/
theorem actual_word_exhaustive (h : Nat) (hh : h < T.q) (xs : List Nat)
    (hlen : xs.length = T.q) (hlabels : ∀ a ∈ xs, a < T.q)
    (hword : (T.produced xs).filter (fun a => a != 0) = T.word h) :
    ∃ s < T.q, xs = T.scheduledLabels h s := by
  have hplen := T.produced_length_full xs hlen
  have hwlen := T.wordlen h hh
  have hone : (T.produced xs).length =
      ((T.produced xs).filter (fun a => a != 0)).length + 1 := by
    rw [hplen, hword, hwlen]
    have hq := T.qlarge
    omega
  obtain ⟨s, hs, hins⟩ := nonzero_filter_one_insertion (T.produced xs) hone
  rw [hplen] at hs
  rw [hword] at hins
  refine ⟨s, hs, ?_⟩
  have hq : (T.word h).length + 1 = T.q := by
    rw [hwlen]
    have hq := T.qlarge
    omega
  have hsch := schedule_list (T.word h) s (by omega)
  rw [hq] at hsch
  have hmaps : (List.range T.q).map (fun j => T.letter j (xs.getD j 0)) =
      (List.range T.q).map (schedule (T.word h) s) := by
    rw [← T.produced_map_read xs hlen, hins, hsch]
  have hrow : ∀ j < T.q, xs.getD j 0 = T.inv j (schedule (T.word h) s j) := by
    intro j hj
    have he := congrArg (fun v : List Nat => v.getD j 0) hmaps
    have hletter : T.letter j (xs.getD j 0) = schedule (T.word h) s j := by
      simpa [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hj] using he
    have hjxs : j < xs.length := by omega
    have hvalue : xs.getD j 0 < T.q := by
      rw [← List.getElem_eq_getD (h := hjxs)]
      exact hlabels _ (List.getElem_mem hjxs)
    have hinv := congrArg (T.inv j) hletter
    rw [T.invLetter j hj _ hvalue] at hinv
    exact hinv
  have hread : (List.range T.q).map (fun j => xs.getD j 0) = xs := by
    rw [← hlen, range_read]
  calc
    xs = (List.range T.q).map (fun j => xs.getD j 0) := hread.symm
    _ = T.scheduledLabels h s := by
      unfold scheduledLabels
      apply List.map_congr_left
      intro j hj
      exact hrow j (List.mem_range.mp hj)

/-- The diagonal input is literally the list of q copies of h. -/
theorem diagonal_scheduled_labels (h : Nat) (hh : h < T.q) :
    T.scheduledLabels h h = List.replicate T.q h := by
  unfold scheduledLabels
  have he : (List.range T.q).map
      (fun j => T.inv j (schedule (T.word h) h j)) =
      (List.range T.q).map (Function.const Nat h) := by
    apply List.map_congr_left
    intro j hj
    have hj' := List.mem_range.mp hj
    change T.inv j (schedule (T.word h) h j) = h
    rw [← T.diagonal h hh j hj', T.invLetter j hj' h hh]
  rw [he, List.map_const, List.length_range]

/-- Actual-cost optimality and unique attainment. Applying this general
theorem to an enlarged or iterated strict Table covers every actual
input in that alphabet, not only the scheduled candidates. -/
theorem actual_cost_minimum_unique (hold : T.Strict)
    (h : Nat) (hh : h < T.q) (xs : List Nat)
    (hlen : xs.length = T.q) (hlabels : ∀ a ∈ xs, a < T.q)
    (hword : (T.produced xs).filter (fun a => a != 0) = T.word h) :
    T.oldCost h h ≤ T.actualCost xs ∧
      (T.actualCost xs = T.oldCost h h ↔ xs = List.replicate T.q h) := by
  obtain ⟨s, hs, hx⟩ := T.actual_word_exhaustive h hh xs hlen hlabels hword
  have hcost : T.actualCost xs = T.oldCost h s := by
    rw [hx, T.scheduled_actual_cost]
  constructor
  · by_cases he : s = h
    · rw [hcost, he]; exact Int.le_refl _
    · have hlt := hold h hh s hs he
      omega
  · constructor
    · intro he
      have hsh : s = h := by
        by_cases hn : s = h
        · exact hn
        · have hlt := hold h hh s hs hn
          omega
      rw [hx, hsh, T.diagonal_scheduled_labels h hh]
    · intro hrepl
      rw [hrepl, ← T.diagonal_scheduled_labels h hh, T.scheduled_actual_cost]

theorem actual_cost_eq_iff_all (hold : T.Strict)
    (h : Nat) (hh : h < T.q) (xs : List Nat)
    (hlen : xs.length = T.q) (hlabels : ∀ a ∈ xs, a < T.q)
    (hword : (T.produced xs).filter (fun a => a != 0) = T.word h) :
    T.actualCost xs = T.oldCost h h ↔ ∀ a ∈ xs, a = h := by
  rw [(T.actual_cost_minimum_unique hold h hh xs hlen hlabels hword).2,
    List.eq_replicate_iff]
  exact ⟨fun h => h.2, fun h => ⟨hlen, h⟩⟩

end WordEnlarge.Table

#print axioms WordEnlarge.Table.nonzero_filter_eq_self_of_length
#print axioms WordEnlarge.Table.nonzero_filter_one_insertion
#print axioms WordEnlarge.Table.produced_length_full
#print axioms WordEnlarge.Table.produced_map_read
#print axioms WordEnlarge.Table.actual_word_exhaustive
#print axioms WordEnlarge.Table.diagonal_scheduled_labels
#print axioms WordEnlarge.Table.actual_cost_minimum_unique
#print axioms WordEnlarge.Table.actual_cost_eq_iff_all



/-! Hexagon 2612.13386v1, Section 4.3, "Stretch every block".
Formalizes the ordered schedule cost identity and strict-margin consequence.
The concrete seed and strict enlarged tables are proved above.
This part establishes the cost identities used in the final assembly. -/
namespace OrderedWords

/-- Costs of the preceding letter, the unit, and the next letter in a slot.
At the first and last boundary the unused letter cost may be arbitrary. -/
structure Block where
  prev : Int
  unit : Int
  next : Int

def sumPrev (bs : List Block) : Int := (bs.map Block.prev).sum

def sumCounts (ns : List Nat) : Int := (ns.map Int.ofNat).sum

/-- All base schedule costs, in order of the unique unit slot. -/
def baseCosts : List Block → List Int
  | [] => []
  | b :: bs => (b.unit + sumPrev bs) :: (baseCosts bs).map (fun c => b.next + c)

/-- Weighted sum of base costs with the corresponding unit counts. -/
def dot : List Nat → List Int → Int
  | n :: ns, c :: cs => (Int.ofNat n) * c + dot ns cs
  | _, _ => 0

/-- Prefix count u is the number of units before this block.
The remaining later units count is precisely the count of the next letter. -/
def stretchCost : List Block → List Nat → Int → Int
  | b :: bs, n :: ns, u =>
      u*b.prev + (Int.ofNat n)*b.unit + sumCounts ns*b.next +
        stretchCost bs ns (u + Int.ofNat n)
  | _, _, _ => 0

theorem base_length (bs : List Block) : (baseCosts bs).length = bs.length := by
  induction bs with
  | nil => rfl
  | cons b bs ih => simp [baseCosts, ih]

theorem dot_map_add (ns : List Nat) (cs : List Int) (w : Int)
    (hl : ns.length = cs.length) :
    dot ns (cs.map (fun c => w+c)) = sumCounts ns*w + dot ns cs := by
  induction ns generalizing cs with
  | nil => cases cs <;> simp [dot, sumCounts] at *
  | cons n ns ih =>
    cases cs with
    | nil => simp at hl
    | cons c cs =>
      simp only [List.length_cons, Nat.succ.injEq] at hl
      simp only [dot, List.map_cons, ih cs hl, sumCounts, List.sum_cons,
        Int.mul_add, Int.add_mul]
      omega

/-- The complete cost identity: beforeUnits units contribute previous-letter
costs in every remaining slot; all other terms are the weighted base schedules. -/
theorem stretch_identity (bs : List Block) (ns : List Nat) (u : Int)
    (hl : bs.length = ns.length) :
    stretchCost bs ns u = u*sumPrev bs + dot ns (baseCosts bs) := by
  induction bs generalizing ns u with
  | nil => cases ns <;> simp [stretchCost, sumPrev, dot] at *
  | cons b bs ih =>
    cases ns with
    | nil => simp at hl
    | cons n ns =>
      simp only [List.length_cons, Nat.succ.injEq] at hl
      have he : ns.length = (baseCosts bs).length := by rw [base_length]; exact hl.symm
      simp only [stretchCost, baseCosts, dot, ih ns _ hl, dot_map_add ns (baseCosts bs) b.next he,
        sumPrev, List.map_cons, List.sum_cons, Int.add_mul, Int.mul_add]
      omega

/-- Subtracting a fixed diagonal cost from every base schedule subtracts
exactly the total unit budget times that cost. -/
theorem dot_normalize (ns : List Nat) (cs : List Int) (c : Int)
    (hl : ns.length = cs.length) :
    dot ns (cs.map (fun w => w-c)) = dot ns cs - sumCounts ns*c := by
  induction ns generalizing cs with
  | nil => cases cs <;> simp [dot, sumCounts] at *
  | cons n ns ih =>
    cases cs with
    | nil => simp at hl
    | cons w cs =>
      simp only [List.length_cons, Nat.succ.injEq] at hl
      simp only [dot, List.map_cons, ih cs hl, sumCounts, List.sum_cons,
        Int.mul_sub, Int.add_mul]
      omega

/-- Equation (stretch): normalized cost of the actual block-count schedule
is the unit-count-weighted sum of normalized base margins. -/
theorem normalized_stretch (bs : List Block) (ns : List Nat) (c : Int)
    (hl : bs.length = ns.length) :
    stretchCost bs ns 0 - sumCounts ns*c = dot ns ((baseCosts bs).map (fun w => w-c)) := by
  rw [stretch_identity bs ns 0 hl, Int.zero_mul, Int.zero_add,
    dot_normalize ns (baseCosts bs) c (by rw [base_length]; exact hl.symm)]

/-- Model of the letter-count calculation before block j, under total unit
budget a. The ordered stretched word has a*nLetters letters: in the block,
previous-letter count is beforeUnits and next-letter count is a-beforeUnits-unitsHere. -/
theorem block_counts (a beforeUnits here : Nat) (h : beforeUnits+here ≤ a) :
    beforeUnits + (a-(beforeUnits+here)) + here = a ∧
      beforeUnits ≤ a ∧ a-(beforeUnits+here) ≤ a := by omega

/-- The number of radical letters already consumed before block j. -/
theorem consumed_before (a j beforeUnits : Nat) (h : beforeUnits ≤ j*a) :
    (j*a-beforeUnits)+beforeUnits = j*a := by omega

/-- No cancellation: nonnegative margins, and every positive count times a
strictly positive margin is a positive cost contribution. -/
theorem dot_nonneg (ns : List Nat) (ms : List Int)
    (hl : ns.length = ms.length) (hm : ∀ x ∈ ms, 0 ≤ x) : 0 ≤ dot ns ms := by
  induction ns generalizing ms with
  | nil => exact Int.le_refl 0
  | cons n ns ih =>
    cases ms with
    | nil => simp at hl
    | cons m ms =>
      simp only [List.length_cons, Nat.succ.injEq] at hl
      have hh : 0 ≤ m := hm m (by simp)
      have ht := ih ms hl (fun x hx => hm x (by simp [hx]))
      have hp : 0 ≤ (Int.ofNat n)*m := Int.mul_nonneg (Int.natCast_nonneg n) hh
      simp only [dot]
      omega

theorem dot_zero_iff (ns : List Nat) (ms : List Int)
    (hl : ns.length = ms.length) (hm : ∀ x ∈ ms, 0 ≤ x) :
    dot ns ms = 0 ↔ ∀ p ∈ ns.zip ms, p.1 = 0 ∨ p.2 = 0 := by
  induction ns generalizing ms with
  | nil => simp [dot]
  | cons n ns ih =>
    cases ms with
    | nil => simp at hl
    | cons m ms =>
      simp only [List.length_cons, Nat.succ.injEq] at hl
      have hh : 0 ≤ m := hm m (by simp)
      have htail : ∀ x ∈ ms, 0 ≤ x := fun x hx => hm x (by simp [hx])
      have ht := dot_nonneg ns ms hl htail
      have hp : 0 ≤ (Int.ofNat n)*m := Int.mul_nonneg (Int.natCast_nonneg n) hh
      simp only [dot, List.zip_cons_cons, List.mem_cons]
      constructor
      · intro hz p hmem
        have hprod : (Int.ofNat n)*m=0 := by omega
        have hrest : dot ns ms=0 := by omega
        rcases hmem with he | he
        · subst p
          rcases Int.mul_eq_zero.mp hprod with h0 | h0
          · left; exact Int.ofNat_eq_zero.mp h0
          · exact Or.inr h0
        · exact (ih ms hl htail).mp hrest p he
      · intro hz
        have hhead := hz (n,m) (Or.inl rfl)
        have hrest := (ih ms hl htail).mpr (fun p hp => hz p (Or.inr hp))
        rcases hhead with h0 | h0
        · change n = 0 at h0
          simp [h0,hrest]
        · change m = 0 at h0
          simp [h0,hrest]

/-- Precise strict-margin consequence of (stretch): the minimum is zero,
and equality holds exactly if no units were placed at a nonzero-margin slot.
The paper's unique zero base margin at h therefore forces every unit into h. -/
theorem strict_stretch (bs : List Block) (ns : List Nat) (c : Int)
    (hl : bs.length = ns.length) (hm : ∀ x ∈ baseCosts bs, c ≤ x) :
    0 ≤ stretchCost bs ns 0 - sumCounts ns*c ∧
    (stretchCost bs ns 0 - sumCounts ns*c = 0 ↔
      ∀ p ∈ ns.zip (baseCosts bs), p.1 = 0 ∨ p.2 = c) := by
  rw [normalized_stretch bs ns c hl]
  have hlen : ns.length = ((baseCosts bs).map (fun w => w-c)).length := by
    simp [base_length, hl]
  have hnon : ∀ x ∈ (baseCosts bs).map (fun w => w-c), 0 ≤ x := by
    intro x hx
    obtain ⟨w,hw,he⟩ := List.mem_map.mp hx
    have h := hm w hw
    omega
  refine ⟨dot_nonneg _ _ hlen hnon, ?_⟩
  rw [dot_zero_iff _ _ hlen hnon]
  have zipShift : ∀ (ns : List Nat) (cs : List Int),
      ns.zip (cs.map (fun w => w-c)) = (ns.zip cs).map (fun p => (p.1,p.2-c)) := by
    intro ns cs
    induction ns generalizing cs with
    | nil => rfl
    | cons n ns ih => cases cs <;> simp [ih]
  rw [zipShift]
  constructor
  · intro h p hp
    have hh := h (p.1,p.2-c) (List.mem_map.mpr ⟨p,hp,rfl⟩)
    rcases hh with he | he
    · exact Or.inl he
    · right; omega
  · intro h p hp
    obtain ⟨w,hw,he⟩ := List.mem_map.mp hp
    subst p
    rcases h w hw with h0 | h0
    · exact Or.inl h0
    · right; omega

/-- Explicit unique-slot conclusion for arbitrary block number and counts.
The base hypothesis is precisely C_hs > C_hh when s ≠ h. -/
theorem unique_zero_slot (bs : List Block) (ns : List Nat) (c : Int) (h : Nat)
    (hl : bs.length = ns.length)
    (hmin : ∀ x ∈ baseCosts bs, c ≤ x)
    (hstrict : ∀ j (hj : j < (baseCosts bs).length), j ≠ h →
      c < (baseCosts bs)[j]'hj)
    (hz : stretchCost bs ns 0 - sumCounts ns*c = 0) :
    ∀ j (hj : j < ns.length), j ≠ h → ns[j]'hj = 0 := by
  have hzips := (strict_stretch bs ns c hl hmin).2.mp hz
  intro j hj hne
  have hjc : j < (baseCosts bs).length := by rw [base_length, hl]; exact hj
  have hjz : j < (ns.zip (baseCosts bs)).length := by rw [List.length_zip]; omega
  have hp : (ns[j]'hj, (baseCosts bs)[j]'hjc) ∈ ns.zip (baseCosts bs) := by
    apply List.mem_iff_getElem.mpr
    exact ⟨j, hjz, List.getElem_zip⟩
  have hlt := hstrict j hjc hne
  rcases hzips _ hp with h0 | he
  · exact h0
  · change (baseCosts bs)[j]'hjc = c at he
    omega

#print axioms OrderedWords.unique_zero_slot
#print axioms OrderedWords.stretch_identity
#print axioms OrderedWords.normalized_stretch
#print axioms OrderedWords.block_counts
#print axioms OrderedWords.dot_zero_iff
#print axioms OrderedWords.strict_stretch
end OrderedWords

namespace Stretch
open WordEnlarge OrderedWords
def nz (b : List Nat) := b.filter (· != 0)
def units (b : List Nat) := b.length-(nz b).length
def counts (bs : List (List Nat)) := bs.map units
def expanded (a : Nat) (W : List Nat) := W.flatMap (List.replicate a)
def FlatOK (a : Nat) (bs : List (List Nat)) := ∀ b ∈ bs, b.length=a
def Shape (W : List Nat) : Nat → Nat → List (List Nat) → Prop
 | _,_,[] => True
 | j,u,b::bs => nz b = List.replicate u (W.getD (j-1) 0) ++ List.replicate (counts bs).sum (W.getD j 0) ∧ Shape W (j+1) (u+units b) bs
def letterW (T : Table) (j a : Nat) : Int := T.weight j (T.inv j a)
def rowBlock (T : Table) (h j : Nat) : Block := ⟨letterW T j ((T.word h).getD (j-1) 0), letterW T j 0, letterW T j ((T.word h).getD j 0)⟩
def blocks (T : Table) (h : Nat) := (List.range T.q).map (rowBlock T h)
def encode (T : Table) : Nat → List (List Nat) → List (List Nat)
 | _, [] => []
 | j,b::bs => (b.map (T.letter j)) :: encode T (j+1) bs
def paid (T : Table) : Nat → List (List Nat) → Int
 | _, [] => 0
 | j,b::bs => (b.map (T.weight j)).sum + paid T (j+1) bs
def Valid (T : Table) (xs : List (List Nat)) := ∀ b ∈ xs, ∀ x ∈ b, x<T.q
end Stretch

namespace Stretch
open WordEnlarge OrderedWords
theorem block_balance (b : List Nat) : (nz b).length + units b=b.length := by
  have h : (nz b).length ≤ b.length := List.length_filter_le (· != 0) b
  unfold units
  omega

theorem length_expanded (a : Nat) (W : List Nat) : (expanded a W).length = a*W.length := by
  induction W with
  | nil => simp [expanded]
  | cons w W ih =>
    simp [expanded,List.flatMap_cons,List.length_append,Nat.mul_add,Nat.add_comm] at ih ⊢
    omega

theorem length_balance (a : Nat) (bs : List (List Nat)) (hb : FlatOK a bs) :
    (bs.flatMap nz).length + (counts bs).sum=a*bs.length := by
  induction bs with
  | nil => simp [counts]
  | cons b bs ih =>
    have hhead := hb b (by simp)
    have htail : FlatOK a bs := fun c hc => hb c (by simp [hc])
    have hrest := ih htail
    have hbal := block_balance b
    simp only [List.flatMap_cons,List.length_append,counts,List.map_cons,List.sum_cons,List.length_cons,Nat.mul_succ] at hrest ⊢
    omega

/-- Equal concatenations with equal first-part lengths identify each part. -/
theorem split_equal {X Y U V : List Nat} (he : X++Y=U++V) (hl : X.length=U.length) : X=U ∧ Y=V := by
  constructor
  · have h := congrArg (List.take X.length) he
    rw [List.take_append_length,hl,List.take_append_length] at h
    exact h
  · have h := congrArg (List.drop X.length) he
    rw [List.drop_append_length,hl,List.drop_append_length] at h
    exact h

/-- Recursion on the actual remaining input blocks.
The unconsumed output list is u copies of the preceding word letter,
followed by all stretched letters at and after index j. -/
theorem split_suffix (a : Nat) (W : List Nat) (bs : List (List Nat)) (j u : Nat)
    (hlen : (W.drop j).length+1=bs.length) (hb : FlatOK a bs)
    (hu : u+(counts bs).sum=a)
    (hw : bs.flatMap nz = List.replicate u (W.getD (j-1) 0) ++ expanded a (W.drop j)) :
    Shape W j u bs := by
  induction bs generalizing j u with
  | nil => exact True.intro
  | cons b bs ih =>
    have hhead := hb b (by simp)
    have htail : FlatOK a bs := fun c hc => hb c (by simp [hc])
    have hbal := block_balance b
    have hbudget : u+units b+(counts bs).sum=a := by
      simpa [counts,Nat.add_assoc] using hu
    have hnz : (nz b).length = u+(counts bs).sum := by omega
    have hv : (counts bs).sum≤a := by omega
    cases hs : W.drop j with
    | nil =>
      have hlength : bs.length=0 := by
        rw [hs] at hlen
        simp only [List.length_nil,List.length_cons] at hlen
        omega
      have hn : bs=[] := List.length_eq_zero_iff.mp hlength
      subst bs
      constructor
      · simpa [expanded,hs,counts] using hw
      · exact True.intro
    | cons w ws =>
      have hletter : W.getD j 0=w := by
        have hh := congrArg (fun l : List Nat => l[0]?) hs
        rw [List.getElem?_drop,Nat.add_zero] at hh
        simp [List.getD_eq_getElem?_getD,hh]
      have hnext : W.drop (j+1)=ws := by
        rw [← List.drop_drop,hs]
        rfl
      have hlen' : (W.drop (j+1)).length+1=bs.length := by
        rw [hnext]
        simp [hs] at hlen
        omega
      have hnewu : a-(counts bs).sum=u+units b := by omega
      have hrep : List.replicate a w =
          List.replicate (counts bs).sum w ++ List.replicate (u+units b) w := by
        rw [List.replicate_append_replicate]
        congr 1
        omega
      have he : nz b ++ bs.flatMap nz =
          (List.replicate u (W.getD (j-1) 0) ++ List.replicate (counts bs).sum w) ++
          (List.replicate (u+units b) w ++ expanded a ws) := by
        simpa only [List.flatMap_cons,hs,expanded,hrep,List.append_assoc] using hw
      have hh : (nz b).length =
          (List.replicate u (W.getD (j-1) 0) ++ List.replicate (counts bs).sum w).length := by
        simp [hnz]
      obtain ⟨hpart,hrest⟩ := split_equal he hh
      constructor
      · rw [← hletter] at hpart
        exact hpart
      · apply ih (j+1) (u+units b) hlen' htail hbudget
        rw [hnext,show j+1-1=j by omega,hletter]
        exact hrest

/-- Actual unique block decomposition asserted in §4.3, with exactly a
unit slots in total. -/
theorem split_blocks (a : Nat) (W : List Nat) (bs : List (List Nat))
    (hlen : W.length+1=bs.length) (hb : FlatOK a bs)
    (hw : bs.flatMap nz = expanded a W) : (counts bs).sum=a ∧ Shape W 0 0 bs := by
  have hbal := length_balance a bs hb
  rw [hw,length_expanded,← hlen,Nat.mul_add,Nat.mul_one] at hbal
  have hc : (counts bs).sum=a := by omega
  refine ⟨hc,?_⟩
  apply split_suffix a W bs 0 0
  · simpa using hlen
  · exact hb
  · simpa using hc
  · simpa using hw

#print axioms Stretch.split_blocks
end Stretch

namespace Stretch
open WordEnlarge OrderedWords
-- The actual letter chosen at row j for a unit in slot s.
def rowCost (T : Table) (h : Nat) (rows : List Nat) (s : Nat) : Int :=
  (rows.map (fun j => letterW T j (schedule (T.word h) s j))).sum

theorem rowCost_unit (T : Table) (h j : Nat) :
    letterW T j (schedule (T.word h) j j) = (rowBlock T h j).unit := by
  simp [schedule,rowBlock]

theorem rowCost_before (T : Table) (h j s : Nat) (hs : j<s) :
    letterW T j (schedule (T.word h) s j) = (rowBlock T h j).next := by
  simp [schedule,rowBlock,show j≠s by omega,hs]

theorem rowCost_after (T : Table) (h j s : Nat) (hs : s<j) :
    letterW T j (schedule (T.word h) s j) = (rowBlock T h j).prev := by
  simp [schedule,rowBlock,show j≠s by omega,show ¬ j<s by omega]

/-- For each increasing list of row indices, baseCosts reads the
actual costs, with the unit in each candidate row in turn. -/
theorem base_eq_rows (T : Table) (h : Nat) (rows : List Nat)
    (hr : rows.Pairwise (fun j s => j<s)) :
    baseCosts (rows.map (rowBlock T h)) = rows.map (rowCost T h rows) := by
  induction rows with
  | nil => rfl
  | cons j rows ih =>
    obtain ⟨hhead,htail⟩ := List.pairwise_cons.mp hr
    have hprev : sumPrev (rows.map (rowBlock T h)) = rowCost T h rows j := by
      unfold sumPrev rowCost
      rw [List.map_map]
      apply congrArg List.sum
      apply List.map_congr_left
      intro s hs
      exact (rowCost_after T h s j (hhead s hs)).symm
    simp only [List.map_cons,baseCosts,ih htail,hprev]
    congr 1
    · change (rowBlock T h j).unit + rowCost T h rows j =
        letterW T j (schedule (T.word h) j j) + rowCost T h rows j
      rw [rowCost_unit]
    · rw [List.map_map]
      apply List.map_congr_left
      intro s hs
      change (rowBlock T h j).next + rowCost T h rows s =
        letterW T j (schedule (T.word h) s j) + rowCost T h rows s
      rw [rowCost_before T h j s (hhead s hs)]

theorem base_eq (T : Table) (h : Nat) :
    baseCosts (blocks T h) = (List.range T.q).map (T.oldCost h) := by
  unfold blocks
  rw [base_eq_rows T h _ List.pairwise_lt_range]
  rfl

theorem blocks_len (T : Table) (h : Nat) : (blocks T h).length=T.q := by
  simp [blocks]

theorem base_eq_index (T : Table) (h j : Nat)
    (hj : j<(baseCosts (blocks T h)).length) :
    (baseCosts (blocks T h))[j]'hj = T.oldCost h j := by
  simp [base_eq]

theorem cost_conclusion (T : Table) (h : Nat) (hh : h<T.q) (ht : T.Strict)
    (ns : List Nat) (hn : ns.length=T.q) :
    sumCounts ns * T.oldCost h h ≤ stretchCost (blocks T h) ns 0 ∧
    (stretchCost (blocks T h) ns 0 = sumCounts ns * T.oldCost h h ↔
      ∀ j (hj : j<ns.length), j≠h → ns[j]'hj=0) := by
  have hl : (blocks T h).length=ns.length := by rw [blocks_len,hn]
  have hmin : ∀ x∈baseCosts (blocks T h), T.oldCost h h ≤ x := by
    rw [base_eq]
    intro x hx
    obtain ⟨j,hj,he⟩ := List.mem_map.mp hx
    subst x
    by_cases hne : j=h
    · simp [hne]
    · exact Int.le_of_lt (ht h hh j (List.mem_range.mp hj) hne)
  have hstrict : ∀ j (hj : j<(baseCosts (blocks T h)).length), j≠h →
      T.oldCost h h < (baseCosts (blocks T h))[j]'hj := by
    intro j hj hne
    rw [base_eq_index]
    have hj' : j<T.q := by rwa [base_length,blocks_len] at hj
    exact ht h hh j hj' hne
  have hmain := strict_stretch (blocks T h) ns (T.oldCost h h) hl hmin
  refine ⟨by omega,?_⟩
  constructor
  · intro he
    exact unique_zero_slot (blocks T h) ns (T.oldCost h h) h hl hmin hstrict (by omega)
  · intro hz
    have hzero : stretchCost (blocks T h) ns 0 - sumCounts ns*T.oldCost h h = 0 := by
      apply hmain.2.mpr
      intro p hp
      obtain ⟨j,hj,he⟩ := List.mem_iff_getElem.mp hp
      have hjn : j<ns.length := by
        rw [List.length_zip] at hj
        omega
      have hjc : j<(baseCosts (blocks T h)).length := by
        rw [List.length_zip] at hj
        omega
      have hpair : (ns[j]'hjn,(baseCosts (blocks T h))[j]'hjc)=p :=
        List.getElem_zip.symm.trans he
      rw [← hpair]
      by_cases hne : j=h
      · right
        change (baseCosts (blocks T h))[j]'hjc=T.oldCost h h
        rw [base_eq_index,hne]
      · exact Or.inl (hz j hjn hne)
    omega

#print axioms Stretch.base_eq_rows
#print axioms Stretch.base_eq
#print axioms Stretch.base_eq_index
#print axioms Stretch.cost_conclusion

end Stretch


namespace Stretch
open WordEnlarge OrderedWords

theorem encode_len (T : Table) (j : Nat) (xs : List (List Nat)) :
    (encode T j xs).length=xs.length := by
  induction xs generalizing j with
  | nil => rfl
  | cons b bs ih => simp [encode, ih]

theorem encode_flat_at (T : Table) (a j : Nat) (xs : List (List Nat))
    (hf : FlatOK a xs) : FlatOK a (encode T j xs) := by
  induction xs generalizing j with
  | nil => simp [FlatOK, encode]
  | cons b bs ih =>
    have hb := hf b (by simp)
    have hbs : FlatOK a bs := fun c hc => hf c (by simp [hc])
    intro c hc
    simp only [encode,List.mem_cons] at hc
    rcases hc with he | he
    · subst c
      simpa using hb
    · exact ih (j+1) hbs c he

theorem encode_flat (T : Table) (a : Nat) (xs : List (List Nat))
    (hf : FlatOK a xs) : FlatOK a (encode T 0 xs) :=
  encode_flat_at T a 0 xs hf

theorem units_zero_cons (b : List Nat) : units (0::b) = units b+1 := by
  have hle : (nz b).length ≤ b.length := List.length_filter_le _ _
  have hz : nz (0::b)=nz b := by simp [nz]
  unfold units
  rw [hz,List.length_cons]
  omega

theorem units_nonzero_cons (x : Nat) (b : List Nat) (hx : x≠0) :
    units (x::b) = units b := by
  simp [units, nz, hx]

theorem split_row_sum (f : Nat → Int) (b : List Nat) :
    (b.map f).sum = ((nz b).map f).sum + (Int.ofNat (units b))*f 0 := by
  induction b with
  | nil => simp [units,nz]
  | cons x b ih =>
    by_cases hx : x=0
    · subst x
      rw [units_zero_cons]
      have hfilter : nz (0::b)=nz b := by simp [nz]
      rw [hfilter]
      simp only [List.map_cons,List.sum_cons,ih,Int.ofNat_eq_natCast,Int.natCast_add,
        Int.ofNat_one,Int.add_mul,Int.one_mul]
      omega
    · rw [units_nonzero_cons x b hx]
      have hfilter : nz (x::b) = x::nz b := by simp [nz, hx]
      rw [hfilter]
      simp only [List.map_cons,List.sum_cons,ih]
      omega

theorem sumCounts_cast (ns : List Nat) :
    sumCounts ns = Int.ofNat ns.sum := by
  induction ns with
  | nil => rfl
  | cons n ns ih =>
    change Int.ofNat n + sumCounts ns = Int.ofNat (n+ns.sum)
    rw [ih]
    exact Int.ofNat_add_ofNat n ns.sum

theorem actual_row_weights (T : Table) (j : Nat) (b : List Nat)
    (hj : j<T.q) (hb : ∀ x∈b, x<T.q) :
    (b.map (T.weight j)).sum =
      ((b.map (T.letter j)).map (letterW T j)).sum := by
  rw [List.map_map]
  congr 1
  apply List.map_congr_left
  intro x hx
  simp only [Function.comp_apply, letterW, T.invLetter j hj x (hb x hx)]

theorem row_pay (T : Table) (h j u : Nat) (b : List Nat) (tail : List (List Nat))
    (hj : j<T.q) (hb : ∀ x∈b, x<T.q)
    (hshape : nz (b.map (T.letter j)) =
      List.replicate u ((T.word h).getD (j-1) 0) ++
      List.replicate (counts tail).sum ((T.word h).getD j 0)) :
    (b.map (T.weight j)).sum =
      (Int.ofNat u)*(rowBlock T h j).prev +
      (Int.ofNat (units (b.map (T.letter j))))*(rowBlock T h j).unit +
      sumCounts (counts tail)*(rowBlock T h j).next := by
  rw [actual_row_weights T j b hj hb, split_row_sum, hshape]
  simp only [List.map_append,List.sum_append,List.map_replicate,List.sum_replicate_int,
    rowBlock,sumCounts_cast,Int.ofNat_eq_natCast]
  omega

theorem paid_eq_at (T : Table) (h j u : Nat) (xs : List (List Nat))
    (hlen : j+xs.length=T.q) (hv : Valid T xs)
    (hs : Shape (T.word h) j u (encode T j xs)) :
    paid T j xs =
      stretchCost ((List.range' j xs.length).map (rowBlock T h))
        (counts (encode T j xs)) (Int.ofNat u) := by
  induction xs generalizing j u with
  | nil => rfl
  | cons b bs ih =>
    have hj : j<T.q := by simp only [List.length_cons] at hlen; omega
    have htail : j+1+bs.length=T.q := by simp only [List.length_cons] at hlen; omega
    have hb : ∀ x∈b, x<T.q := hv b (by simp)
    have hv' : Valid T bs := fun c hc => hv c (by simp [hc])
    change nz (b.map (T.letter j)) =
      List.replicate u ((T.word h).getD (j-1) 0) ++
      List.replicate (counts (encode T (j+1) bs)).sum ((T.word h).getD j 0) ∧
      Shape (T.word h) (j+1) (u+units (b.map (T.letter j))) (encode T (j+1) bs) at hs
    have hrow := row_pay T h j u b (encode T (j+1) bs) hj hb hs.1
    have hrec := ih (j+1) (u+units (b.map (T.letter j))) htail hv' hs.2
    simp only [paid,encode,counts,List.map_cons,List.length_cons,List.range'_succ,stretchCost]
    rw [hrow,hrec]
    simp only [Int.ofNat_eq_natCast,Int.natCast_add,counts]

theorem paid_eq (T : Table) (h : Nat) (xs : List (List Nat))
    (hlen : xs.length=T.q) (hv : Valid T xs)
    (hs : Shape (T.word h) 0 0 (encode T 0 xs)) :
    paid T 0 xs = stretchCost (blocks T h) (counts (encode T 0 xs)) 0 := by
  have hh : 0+xs.length=T.q := by simpa using hlen
  have ht := paid_eq_at T h 0 0 xs hh hv hs
  rw [hlen,←List.range_eq_range'] at ht
  exact ht

#print axioms Stretch.encode_len
#print axioms Stretch.encode_flat
#print axioms Stretch.split_row_sum
#print axioms Stretch.actual_row_weights
#print axioms Stretch.row_pay
#print axioms Stretch.paid_eq_at
#print axioms Stretch.paid_eq
end Stretch


namespace Stretch
open WordEnlarge OrderedWords

/-! Equality in the stretched cost schedule forces every input label to
be the diagonal label. Shape is the actual ordered-letter decomposition
for the encoded blocks; no assertion about costs or the existence of Shape
is used as an input to the preceding arithmetic. -/

private theorem diag_sum_zero_of_get (ns : List Nat)
    (hz : ∀ i (hi : i<ns.length), ns[i]'hi=0) : ns.sum=0 := by
  induction ns with
  | nil => rfl
  | cons n ns ih =>
    have hn : n=0 := hz 0 (by simp)
    have ht : ∀ i (hi : i<ns.length), ns[i]'hi=0 := by
      intro i hi
      have h := hz (i+1) (by simp only [List.length_cons]; omega)
      exact h
    simp [hn, ih ht]

private theorem diag_nz_self (b : List Nat) (h : units b=0) :
    nz b=b := by
  have hle := List.length_filter_le (· != 0) b
  change b.length-(nz b).length=0 at h
  have he : (nz b).length=b.length := by unfold nz at *; omega
  exact List.filter_eq_self.mpr (List.length_filter_eq_length_iff.mp he)

private theorem diag_units_full (b : List Nat) (a : Nat)
    (hl : b.length=a) (hu : units b=a) :
    b=List.replicate a 0 := by
  have hle := List.length_filter_le (· != 0) b
  change b.length-(nz b).length=a at hu
  have hlen : (nz b).length=0 := by unfold nz at *; omega
  have hnil := List.eq_nil_of_length_eq_zero hlen
  apply List.eq_replicate_iff.mpr
  refine ⟨hl, ?_⟩
  intro x hx
  by_cases he : x=0
  · exact he
  · have hm : x ∈ nz b := List.mem_filter.mpr ⟨hx, by simp [he]⟩
    rw [hnil] at hm
    simp at hm

private theorem diag_recover_labels (T : Table) (h j a : Nat)
    (hh : h<T.q) (hj : j<T.q) (b : List Nat) (hb : b.length=a)
    (hv : ∀ x ∈ b, x<T.q)
    (he : b.map (T.letter j)=List.replicate a (schedule (T.word h) h j)) :
    b=List.replicate a h := by
  apply List.eq_replicate_iff.mpr
  refine ⟨hb, ?_⟩
  intro x hx
  have hm : T.letter j x ∈ b.map (T.letter j) :=
    List.mem_map.mpr ⟨x,hx,rfl⟩
  rw [he] at hm
  have heq := (List.mem_replicate.mp hm).2
  have hsame : T.letter j x=T.letter j h :=
    heq.trans (T.diagonal h hh j hj).symm
  have hinv := congrArg (T.inv j) hsame
  rw [T.invLetter j hj x (hv x hx), T.invLetter j hj h hh] at hinv
  exact hinv

private theorem diag_remaining (T : Table) (h a : Nat) (hh : h<T.q)
    (xs : List (List Nat)) (j u : Nat)
    (hlen : j+xs.length=T.q) (hf : FlatOK a xs) (hv : Valid T xs)
    (hs : Shape (T.word h) j u (encode T j xs))
    (hu : u=if j≤h then 0 else a)
    (ht : (counts (encode T j xs)).sum=if j≤h then a else 0)
    (ho : ∀ i (hi : i<(counts (encode T j xs)).length),
      j+i≠h → (counts (encode T j xs))[i]'hi=0) :
    xs=List.replicate xs.length (List.replicate a h) := by
  induction xs generalizing j u with
  | nil => rfl
  | cons b bs ih =>
    let eb := b.map (T.letter j)
    let rest := encode T (j+1) bs
    have hbl : b.length=a := hf b (by simp)
    have heb : eb.length=a := by simp [eb,hbl]
    have hbj : j<T.q := by simp only [List.length_cons] at hlen; omega
    have hnewlen : j+1+bs.length=T.q := by simp only [List.length_cons] at hlen; omega
    have hfb : FlatOK a bs := fun x hx => hf x (List.mem_cons.mpr (Or.inr hx))
    have hvb : Valid T bs := fun x hx => hv x (List.mem_cons.mpr (Or.inr hx))
    have hvhead : ∀ x ∈ b, x<T.q := hv b (by simp)
    change nz eb=List.replicate u ((T.word h).getD (j-1) 0) ++
        List.replicate (counts rest).sum ((T.word h).getD j 0) ∧
      Shape (T.word h) (j+1) (u+units eb) rest at hs
    change units eb+(counts rest).sum=if j≤h then a else 0 at ht
    have hhead_zero : j≠h → units eb=0 := by
      intro hne
      have hz := ho 0 (by simp [encode,counts]) (by simpa using hne)
      exact hz
    have htail_off : ∀ i (hi : i<(counts rest).length),
        j+1+i≠h → (counts rest)[i]'hi=0 := by
      intro i hi hne
      have hidx : i+1<(counts (encode T j (b::bs))).length := by
        change i+1 < (units eb :: counts rest).length
        simp only [List.length_cons]
        omega
      have hz := ho (i+1) hidx (by simpa [Nat.add_assoc,Nat.add_comm i 1] using hne)
      exact hz
    have hdata :
        eb=List.replicate a (schedule (T.word h) h j) ∧
        u+units eb=(if j+1≤h then 0 else a) ∧
        (counts rest).sum=(if j+1≤h then a else 0) := by
      by_cases hlt : j<h
      · have hle : j≤h := by omega
        have hnext : j+1≤h := by omega
        have hne : j≠h := by omega
        have hzero := hhead_zero hne
        have hu0 : u=0 := by simpa [hle] using hu
        have hsum : (counts rest).sum=a := by simp [hle,hzero] at ht; exact ht
        have hnz := hs.1
        rw [hu0,hsum] at hnz
        simp only [List.replicate_zero,List.nil_append] at hnz
        refine ⟨?_, ?_, ?_⟩
        · rw [← diag_nz_self eb hzero,hnz]
          simp [schedule,hne,hlt]
        · simp [hu0,hzero,hnext]
        · simp [hnext,hsum]
      · by_cases he : j=h
        · have hu0 : u=0 := by simp [he] at hu; exact hu
          have hsum0 : (counts rest).sum=0 := diag_sum_zero_of_get _ (fun i hi =>
            htail_off i hi (by omega))
          have hfull : units eb=a := by simp [he,hsum0] at ht; exact ht
          have hnext : ¬j+1≤h := by omega
          refine ⟨?_, ?_, ?_⟩
          · rw [diag_units_full eb a heb hfull]
            simp [schedule,he]
          · simp [hu0,hfull,hnext]
          · simp [hsum0,hnext]
        · have hle : ¬j≤h := by omega
          have hnext : ¬j+1≤h := by omega
          have hua : u=a := by simpa [hle] using hu
          have hzero := hhead_zero he
          have hsum0 : (counts rest).sum=0 := by simp [hle,hzero] at ht; exact ht
          have hnz := hs.1
          rw [hua,hsum0] at hnz
          simp only [List.replicate_zero,List.append_nil] at hnz
          refine ⟨?_, ?_, ?_⟩
          · rw [← diag_nz_self eb hzero,hnz]
            simp [schedule,he,hlt]
          · simp [hua,hzero,hnext]
          · simp [hsum0,hnext]
    have hbdiag := diag_recover_labels T h j a hh hbj b hbl hvhead hdata.1
    have hbsdiag := ih (j+1) (u+units eb) hnewlen hfb hvb hs.2
      hdata.2.1 hdata.2.2 htail_off
    rw [hbdiag,hbsdiag]
    simp only [List.length_cons, List.length_replicate, List.replicate_succ]

theorem forced_diag (T : Table) (h a : Nat) (hh : h<T.q)
    (xs : List (List Nat)) (hlen : xs.length=T.q)
    (hf : FlatOK a xs) (hv : Valid T xs)
    (hs : Shape (T.word h) 0 0 (encode T 0 xs))
    (ht : (counts (encode T 0 xs)).sum=a)
    (ho : ∀ j (hj : j<(counts (encode T 0 xs)).length), j≠h →
      (counts (encode T 0 xs))[j]'hj=0) :
    xs = List.replicate T.q (List.replicate a h) := by
  have h := diag_remaining T h a hh xs 0 0 (by omega) hf hv hs
    (by simp) (by simpa using ht) (by simpa using ho)
  simpa only [hlen] using h

end Stretch

#print axioms Stretch.forced_diag

namespace Stretch
open WordEnlarge OrderedWords

-- The actual diagonal uses the same label in every position of every block.
-- Encoding duplicates the corresponding slot letter, not just its cost.
theorem explicit_diag_encode (T : Table) (j n a h : Nat) :
    encode T j (List.replicate n (List.replicate a h)) =
      (List.range n).map (fun k => List.replicate a (T.letter (j+k) h)) := by
  induction n generalizing j with
  | zero => rfl
  | succ n ih =>
    rw [List.replicate_succ,encode,ih,List.range_succ_eq_map,List.map_cons,List.map_map]
    simp only [List.map_replicate,Nat.add_zero,Function.comp_def]
    congr 1
    apply List.map_congr_left
    intro k _
    rw [show j+1+k = j+(k+1) by omega]

theorem nz_replicate_diag (a v : Nat) :
    nz (List.replicate a v) = if v = 0 then [] else List.replicate a v := by
  by_cases hv : v=0
  · subst v
    simp [nz]
  · simp [nz,hv]

theorem expanded_filter_diag (a : Nat) (W : List Nat) :
    (W.map (List.replicate a)).flatMap nz = expanded a (nz W) := by
  induction W with
  | nil => rfl
  | cons v W ih =>
    simp only [List.map_cons,List.flatMap_cons,ih,expanded,nz]
    by_cases hv : v=0 <;> simp [hv]

theorem filter_schedule_diag (T : Table) (h : Nat) (hh : h<T.q) :
    nz ((List.range T.q).map (fun j => T.letter j h)) = T.word h := by
  have hr : (List.range T.q).map (fun j => T.letter j h) =
      (List.range T.q).map (schedule (T.word h) h) :=
    List.map_congr_left (fun j hj => T.diagonal h hh j (List.mem_range.mp hj))
  rw [hr,show T.q=(T.word h).length+1 by have := T.wordlen h hh; omega]
  rw [schedule_list (T.word h) h (by have := T.wordlen h hh; omega)]
  have hf : nz (T.word h) = T.word h := by
    unfold nz
    apply List.filter_eq_self.mpr
    intro x hx
    have := (T.radical h hh x hx).1
    simp [show x ≠ 0 by omega]
  simp only [nz,List.filter_append,List.filter_cons,List.filter_nil]
  have ht : ((T.word h).take h).filter (· != 0) = (T.word h).take h := by
    apply List.filter_eq_self.mpr
    intro x hx
    have hx' := List.mem_of_mem_take hx
    have := (T.radical h hh x hx').1
    simp [show x ≠ 0 by omega]
  have hd : ((T.word h).drop h).filter (· != 0) = (T.word h).drop h := by
    apply List.filter_eq_self.mpr
    intro x hx
    have hx' := List.mem_of_mem_drop hx
    have := (T.radical h hh x hx').1
    simp [show x ≠ 0 by omega]
  simp [ht,hd,List.take_append_drop]

theorem diag_produces (T : Table) (h a : Nat) (hh : h<T.q) :
    (encode T 0 (List.replicate T.q (List.replicate a h))).flatMap nz = expanded a (T.word h) := by
  rw [explicit_diag_encode]
  simp only [Nat.zero_add]
  have hm : (List.range T.q).map (fun k => List.replicate a (T.letter k h)) =
      ((List.range T.q).map (fun j => T.letter j h)).map (List.replicate a) := by
    rw [List.map_map]
    rfl
  rw [hm]
  rw [expanded_filter_diag,filter_schedule_diag T h hh]

-- Count a copies of each actual weight. No numeric cost table substituted.
theorem int_replicate_sum_diag (a : Nat) (v : Int) :
    (List.replicate a v).sum = (a:Int)*v := by
  induction a with
  | zero => simp
  | succ a ih =>
    rw [List.replicate_succ,List.sum_cons,ih]
    simp [Int.natCast_succ,Int.add_mul,Int.add_comm]

theorem paid_diag_shift (T : Table) (j n a h : Nat) :
    paid T j (List.replicate n (List.replicate a h)) =
      (a:Int)*sumRange n (fun k => T.weight (j+k) h) := by
  induction n generalizing j with
  | zero => simp [paid,sumRange]
  | succ n ih =>
    rw [List.replicate_succ,paid,List.map_replicate,int_replicate_sum_diag,ih]
    have hs : sumRange (n+1) (fun k => T.weight (j+k) h) =
        T.weight j h + sumRange n (fun k => T.weight (j+1+k) h) := by
      unfold sumRange
      rw [List.range_succ_eq_map,List.map_cons,List.map_map,List.sum_cons,Nat.add_zero]
      congr 1
      congr 1
      apply List.map_congr_left
      intro k _
      simp [show j+(k+1)=j+1+k by omega]
    rw [hs,Int.mul_add]

theorem diag_cost (T : Table) (h a : Nat) (hh : h<T.q) :
    paid T 0 (List.replicate T.q (List.replicate a h)) = (a:Int)*T.oldCost h h := by
  rw [paid_diag_shift]
  unfold Table.oldCost
  congr 1
  apply sumRange_congr
  intro j hj
  rw [Nat.zero_add,← T.diagonal h hh j hj,T.invLetter j hj h hh]

#print axioms Stretch.explicit_diag_encode
#print axioms Stretch.nz_replicate_diag
#print axioms Stretch.expanded_filter_diag
#print axioms Stretch.filter_schedule_diag
#print axioms Stretch.diag_produces
#print axioms Stretch.int_replicate_sum_diag
#print axioms Stretch.paid_diag_shift
#print axioms Stretch.diag_cost
end Stretch


/-!
Truncated basis-word multiplication (ordered noncommutative words).
Here none is the zero element on the basis layer, some [] is the unit,
and some w represents the word w. Multiplication concatenates words,
but is zero when the concatenation exceeds the fixed degree bound.
This proves the actual basis-product criterion used in the ordered
word argument; linear combinations and coefficient cancellation in
the full algebra are not modeled here.
-/
namespace Stretch
open WordEnlarge OrderedWords

def wordMul (bound : Nat) : Option (List Nat) → Option (List Nat) → Option (List Nat)
  | some u, some v =>
      if u.length + v.length ≤ bound then some (u ++ v) else none
  | _, _ => none

def letterBasis (a : Nat) : Option (List Nat) :=
  some (if a = 0 then [] else [a])

def multiplyLetter (bound : Nat) (u : Option (List Nat)) (a : Nat) :
    Option (List Nat) :=
  wordMul bound u (letterBasis a)

def truncated (bound : Nat) (letters : List Nat) : Option (List Nat) :=
  letters.foldl (multiplyLetter bound) (some [])

theorem wordMul_none_left (bound : Nat) (v : Option (List Nat)) :
    wordMul bound none v = none := by cases v <;> rfl

theorem wordMul_none_right (bound : Nat) (v : Option (List Nat)) :
    wordMul bound v none = none := by cases v <;> rfl

def validWord (bound : Nat) : Option (List Nat) → Prop
  | none => True
  | some w => w.length ≤ bound

theorem wordMul_valid (bound : Nat) (u v : Option (List Nat)) :
    validWord bound (wordMul bound u v) := by
  cases u with
  | none => cases v <;> trivial
  | some u =>
    cases v with
    | none => trivial
    | some v =>
      by_cases hf : u.length + v.length ≤ bound
      · simp [wordMul, hf, validWord, List.length_append]
      · simp [wordMul, hf, validWord]

theorem wordMul_unit_left (bound : Nat) (v : Option (List Nat))
    (hv : validWord bound v) : wordMul bound (some []) v = v := by
  cases v with
  | none => rfl
  | some v =>
    change v.length ≤ bound at hv
    simp [wordMul, hv]

theorem wordMul_unit_right (bound : Nat) (v : Option (List Nat))
    (hv : validWord bound v) : wordMul bound v (some []) = v := by
  cases v with
  | none => rfl
  | some v =>
    change v.length ≤ bound at hv
    simp [wordMul, hv]

/-- Truncation is associative. If the total length exceeds the bound,
each parenthesization is zero, whether at its first or second product. -/
theorem wordMul_assoc (bound : Nat) (x y z : Option (List Nat)) :
    wordMul bound (wordMul bound x y) z = wordMul bound x (wordMul bound y z) := by
  cases x with
  | none =>
    simp only [wordMul_none_left]
  | some x =>
    cases y with
    | none =>
      simp only [wordMul_none_right, wordMul_none_left]
    | some y =>
      cases z with
      | none =>
        simp only [wordMul_none_right]
      | some z =>
        by_cases hxy : x.length + y.length ≤ bound
        · by_cases hyz : y.length + z.length ≤ bound
          · simp only [wordMul, ite_eq_left hxy, ite_eq_left hyz, List.length_append]
            rw [Nat.add_assoc, List.append_assoc]
          · simp [wordMul, hxy, hyz]
            omega
        · by_cases hyz : y.length + z.length ≤ bound
          · simp [wordMul, hxy, hyz]
            omega
          · simp [wordMul, hxy, hyz]

theorem foldl_zero_absorbing (bound : Nat) (letters : List Nat) :
    letters.foldl (multiplyLetter bound) none = none := by
  induction letters with
  | nil => rfl
  | cons a letters ih =>
    rw [List.foldl_cons]
    change letters.foldl (multiplyLetter bound)
      (wordMul bound none (letterBasis a)) = none
    rw [wordMul_none_left, ih]

theorem nz_cons_zero (letters : List Nat) : nz (0 :: letters) = nz letters := by
  simp [nz]

theorem nz_cons_nonzero (a : Nat) (letters : List Nat) (ha : a ≠ 0) :
    nz (a :: letters) = a :: nz letters := by
  simp [nz, ha]

/-- Strong accumulator invariant: with a valid pre, the entire
left-fold product is its concatenation with the filtered word, exactly
when their combined length fits. Otherwise the result is zero. -/
theorem foldl_word_normal_form (bound : Nat) (letters pre : List Nat)
    (hp : pre.length ≤ bound) :
    letters.foldl (multiplyLetter bound) (some pre) =
      if pre.length + (nz letters).length ≤ bound
        then some (pre ++ nz letters) else none := by
  induction letters generalizing pre with
  | nil =>
    simp [nz, hp]
  | cons a letters ih =>
    rw [List.foldl_cons]
    by_cases ha : a = 0
    · subst a
      have he : multiplyLetter bound (some pre) 0 = some pre := by
        simp [multiplyLetter, letterBasis, wordMul, hp]
      rw [he, ih pre hp, nz_cons_zero]
    · rw [nz_cons_nonzero a letters ha]
      by_cases hfit : pre.length + 1 ≤ bound
      · have he : multiplyLetter bound (some pre) a = some (pre ++ [a]) := by
          simp [multiplyLetter, letterBasis, ha, wordMul, hfit]
        have hp' : (pre ++ [a]).length ≤ bound := by simpa using hfit
        rw [he, ih (pre ++ [a]) hp']
        simp only [List.length_append, List.length_cons, List.length_nil, Nat.zero_add,
          List.append_assoc, List.singleton_append]
        have hadd : pre.length + 1 + (nz letters).length =
            pre.length + ((nz letters).length + 1) := by omega
        rw [hadd]
      · have he : multiplyLetter bound (some pre) a = none := by
          simp [multiplyLetter, letterBasis, ha, wordMul, hfit]
        have hbad : ¬ pre.length + (a :: nz letters).length ≤ bound := by
          simp only [List.length_cons]
          omega
        rw [he, foldl_zero_absorbing, ite_eq_right hbad]

theorem truncated_normal_form (bound : Nat) (letters : List Nat) :
    truncated bound letters =
      if (nz letters).length ≤ bound then some (nz letters) else none := by
  unfold truncated
  rw [foldl_word_normal_form bound letters [] (Nat.zero_le _)]
  simp

/-- Exact characterization for any proposed target word, before the
top-degree specialization. -/
theorem truncated_some_iff (bound : Nat) (letters target : List Nat) :
    truncated bound letters = some target ↔ nz letters = target ∧ target.length ≤ bound := by
  rw [truncated_normal_form]
  by_cases hf : (nz letters).length ≤ bound
  · rw [ite_eq_left hf]
    constructor
    · intro he
      have he' := Option.some.inj he
      exact ⟨he', by rw [← he']; exact hf⟩
    · rintro ⟨he, ht⟩
      rw [he]
  · rw [ite_eq_right hf]
    constructor
    · intro he
      cases he
    · rintro ⟨he, ht⟩
      exact False.elim (hf (by rw [he]; exact ht))

/-- In the top-degree target, the length condition is automatic; hence
the actual truncated product succeeds iff the ordered nonzero letters
are precisely the target word. -/
theorem truncated_iff (bound : Nat) (letters : List Nat) (target : List Nat)
    (ht : target.length = bound) :
    truncated bound letters = some target ↔ nz letters = target := by
  rw [truncated_some_iff, ht]
  exact ⟨fun h => h.1, fun h => ⟨h, Nat.le_refl _⟩⟩

/-- Composition with block concatenation preserves the ordered nonzero
letters, not just the multiset or the total length. -/
theorem flatten_nz (bs : List (List Nat)) :
    nz bs.flatten = bs.flatMap nz := by
  induction bs with
  | nil => rfl
  | cons b bs ih =>
    rw [List.flatten_cons, List.flatMap_cons]
    unfold nz at *
    rw [List.filter_append, ih]

theorem nonzero_letter_budget (letters : List Nat) :
    (nz letters).length ≤ letters.length :=
  List.length_filter_le (fun a => a != 0) letters

#print axioms Stretch.wordMul_none_left
#print axioms Stretch.wordMul_none_right
#print axioms Stretch.wordMul_valid
#print axioms Stretch.wordMul_unit_left
#print axioms Stretch.wordMul_unit_right
#print axioms Stretch.wordMul_assoc
#print axioms Stretch.foldl_zero_absorbing
#print axioms Stretch.foldl_word_normal_form
#print axioms Stretch.truncated_normal_form
#print axioms Stretch.truncated_some_iff
#print axioms Stretch.truncated_iff
#print axioms Stretch.flatten_nz
#print axioms Stretch.nonzero_letter_budget

end Stretch

namespace Stretch
open WordEnlarge OrderedWords

/-- A coefficient after the input substitutions and normalized word
selector. None is zero. Some z denotes the single Laurent term t^z
with coefficient one. Truncation and unit removal are computed,
not supplied as a selected-schedule hypothesis. -/
def coefficient (T : Table) (a h : Nat) (xs : List (List Nat)) : Option Int :=
  if truncated (a*(T.q-1)) (encode T 0 xs).flatten = some (expanded a (T.word h)) then
    some (paid T 0 xs - (a:Int)*T.oldCost h h)
  else none

theorem surviving_minimum (T : Table) (ht : T.Strict) (h a : Nat) (hh : h<T.q)
    (xs : List (List Nat)) (hlen : xs.length=T.q) (hf : FlatOK a xs) (hv : Valid T xs)
    (hw : (encode T 0 xs).flatMap nz=expanded a (T.word h)) :
    (a:Int)*T.oldCost h h ≤ paid T 0 xs ∧
    (paid T 0 xs=(a:Int)*T.oldCost h h ↔ xs=List.replicate T.q (List.replicate a h)) := by
  have hb := encode_flat T a xs hf
  have len : (T.word h).length + 1 = (encode T 0 xs).length := by
    rw [T.wordlen h hh, encode_len, hlen]
    have hq := T.qlarge
    omega
  have ⟨htotal,hshape⟩ := split_blocks a (T.word h) (encode T 0 xs) len hb hw
  have hcnt : (counts (encode T 0 xs)).length=T.q := by
    rw [counts,List.length_map,encode_len,hlen]
  have hc := cost_conclusion T h hh ht (counts (encode T 0 xs)) hcnt
  rw [sumCounts_cast,htotal,←paid_eq T h xs hlen hv hshape] at hc
  refine ⟨hc.1, ?_, ?_⟩
  · intro he
    exact forced_diag T h a hh xs hlen hf hv hshape htotal (hc.2.mp he)
  · intro he
    rw [he]
    exact diag_cost T h a hh

/-- The actual coefficient-level polynomiality and diagonal limit:
zero coefficients vanish identically, the others are nonnegative
powers, and exponent zero occurs exactly on the unit diagonal. -/
theorem coefficient_certificate (T : Table) (ht : T.Strict) (h a : Nat)
    (hh : h<T.q) (xs : List (List Nat)) (hlen : xs.length=T.q)
    (hf : FlatOK a xs) (hv : Valid T xs) :
    (∀ z : Int, coefficient T a h xs = some z → 0 ≤ z) ∧
    (coefficient T a h xs = some 0 ↔ xs = List.replicate T.q (List.replicate a h)) := by
  have htgt : (expanded a (T.word h)).length=a*(T.q-1) := by
    rw [length_expanded,T.wordlen h hh]
  unfold coefficient
  have hprod := truncated_iff _ (encode T 0 xs).flatten _ htgt
  rw [flatten_nz] at hprod
  split
  · rename_i hw
    obtain ⟨hn,he⟩ := surviving_minimum T ht h a hh xs hlen hf hv (hprod.mp hw)
    constructor
    · intro z hz
      have hh' := Option.some.inj hz
      omega
    · rw [← he,Option.some.injEq]
      omega
  · rename_i hw
    constructor
    · intro z hz
      contradiction
    · constructor
      · intro hz
        contradiction
      · intro hd
        apply False.elim
        apply hw
        apply hprod.mpr
        rw [hd]
        exact diag_produces T h a hh

/-- Passing to nonnegative exponents loses no information on valid
inputs. An absent monomial represents zero, not a constant term. -/
def polynomialEntry (T : Table) (a h : Nat) (xs : List (List Nat)) : Option Nat :=
  (coefficient T a h xs).map Int.toNat

def constantTerm {K : Type} [Zero K] [One K] : Option Nat → K
  | some 0 => 1
  | _ => 0

theorem regular_specialization {K : Type} [Zero K] [One K]
    (T : Table) (ht : T.Strict) (h a : Nat) (hh : h<T.q)
    (xs : List (List Nat)) (hlen : xs.length=T.q) (hf : FlatOK a xs) (hv : Valid T xs) :
    (polynomialEntry T a h xs).map Int.ofNat = coefficient T a h xs ∧
    constantTerm (K:=K) (polynomialEntry T a h xs) =
      if xs = List.replicate T.q (List.replicate a h) then 1 else 0 := by
  obtain ⟨hn,he⟩ := coefficient_certificate T ht h a hh xs hlen hf hv
  unfold polynomialEntry
  cases hm : coefficient T a h xs with
  | none =>
    have hne : xs ≠ List.replicate T.q (List.replicate a h) := by
      intro e
      have hzero := he.mpr e
      rw [hm] at hzero
      contradiction
    simp [constantTerm,hne]
  | some z =>
    have hz := hn z hm
    constructor
    · simp [Int.toNat_of_nonneg hz]
    · by_cases hd : xs = List.replicate T.q (List.replicate a h)
      · have heq := Option.some.inj (hm.symm.trans (he.mpr hd))
        rw [ite_eq_left hd,heq]
        rfl
      · have hnz : z ≠ 0 := by
          intro e
          apply hd
          exact he.mp (by rw [hm,e])
        rw [ite_eq_right hd]
        change constantTerm (K:=K) (some z.toNat) = 0
        have hp : 0 < z.toNat := by omega
        cases hnat : z.toNat with
        | zero => omega
        | succ n => rfl

theorem actual_diagonal (T : Table) (ht : T.Strict) (h a : Nat) (hh : h<T.q) :
    coefficient T a h (List.replicate T.q (List.replicate a h)) = some 0 := by
  let xs := List.replicate T.q (List.replicate a h)
  have hl : xs.length = T.q := List.length_replicate
  have hf : FlatOK a xs := by
    intro row hr
    have hr' := (List.mem_replicate.mp hr).2
    rw [hr', List.length_replicate]
  have hv : Valid T xs := by
    intro row hr x hx
    have hr' := (List.mem_replicate.mp hr).2
    rw [hr'] at hx
    rw [(List.mem_replicate.mp hx).2]
    exact hh
  exact (coefficient_certificate T ht h a hh xs hl hf hv).2.mpr rfl

/-- The same explicit table works at all positive stretching factors.
Here b = q-1 is the number of radical letters and the input tuple is
written in q successive blocks of a labels. -/
theorem all_alphabets_and_stretches (b : Nat) (hb : 3 ≤ b) :
    ∃ T : Table, T.q=b+1 ∧ T.Strict ∧
      ∀ a : Nat, 1 ≤ a → ∀ h<T.q, ∀ xs : List (List Nat),
        xs.length=T.q → FlatOK a xs → Valid T xs →
        (∀ z : Int, coefficient T a h xs = some z → 0 ≤ z) ∧
        (coefficient T a h xs = some 0 ↔ xs = List.replicate T.q (List.replicate a h)) := by
  obtain ⟨T,hq,ht⟩ := WordEnlarge.all_sizes (b-3)
  refine ⟨T,by omega,ht,?_⟩
  intro a _ h hh xs hl hf hv
  exact coefficient_certificate T ht h a hh xs hl hf hv

end Stretch
#print axioms Stretch.regular_specialization
#print axioms Stretch.actual_diagonal
#print axioms Stretch.surviving_minimum
#print axioms Stretch.coefficient_certificate
#print axioms Stretch.all_alphabets_and_stretches


namespace SparseMap
open WordEnlarge Stretch

theorem single_letter_budget (T : Table) (j h : Nat) (hj : j<T.q) (hh : h<T.q) :
    T.letter j h<T.q ∧ (T.letter j h=0 ↔ j=h) :=
  ⟨T.letterRange j hj h hh,T.unit j hj h hh⟩

-- Every actual input letter belongs to the low alphabet 0,...,q-1.
-- Slot indices are tracked by the remaining block length.
theorem encode_valid_at (T : Table) (j : Nat) (xs : List (List Nat))
    (hlen : j+xs.length ≤ T.q) (hv : Valid T xs) :
    ∀ x ∈ (encode T j xs).flatten, x<T.q := by
  induction xs generalizing j with
  | nil => simp [encode]
  | cons b bs ih =>
    have hj : j<T.q := by simp only [List.length_cons] at hlen; omega
    have ht : j+1+bs.length ≤ T.q := by simp only [List.length_cons] at hlen; omega
    have hvb : ∀ x ∈ b, x<T.q := hv b (by simp)
    have hvs : Valid T bs := fun row hr => hv row (by simp [hr])
    intro x hx
    simp only [encode,List.flatten_cons,List.mem_append] at hx
    rcases hx with hm | hm
    · obtain ⟨y,hy,rfl⟩ := List.mem_map.mp hm
      exact T.letterRange j hj y (hvb y hy)
    · exact ih (j+1) ht hvs x hm

theorem flat_repeated_length (a : Nat) (bs : List (List Nat)) (hf : FlatOK a bs) :
    bs.flatten.length = bs.length*a := by
  induction bs with
  | nil => simp
  | cons b bs ih =>
    have hb := hf b (by simp)
    have ht : FlatOK a bs := fun row hr => hf row (by simp [hr])
    simp [List.flatten_cons,hb,ih ht,Nat.succ_mul,Nat.add_comm]

theorem encoded_budget (T : Table) (a : Nat) (xs : List (List Nat))
    (hlen : xs.length=T.q) (hf : FlatOK a xs) (hv : Valid T xs) :
    (encode T 0 xs).flatten.length = T.q*a ∧
      ∀ x∈(encode T 0 xs).flatten,x<T.q := by
  constructor
  · rw [flat_repeated_length a _ (encode_flat T a xs hf),
      encode_len,hlen]
  · apply encode_valid_at T 0 xs
    · omega
    · exact hv

theorem target_budget (T : Table) (a h : Nat) (hh : h<T.q) :
    (expanded a (T.word h)).length = a*(T.q-1) ∧
      ∀ x∈expanded a (T.word h), 0<x ∧ x<T.q := by
  constructor
  · rw [length_expanded,T.wordlen h hh]
  · intro x hx
    unfold expanded at hx
    obtain ⟨y,hy,hrep⟩ := List.mem_flatMap.mp hx
    have he := (List.mem_replicate.mp hrep).2
    rw [he]
    exact T.radical h hh y hy

-- Positive stretching is injective on actual words, even repeated letters.
theorem expanded_injective (a : Nat) (ha : 1≤a) (W V : List Nat)
    (he : expanded a W=expanded a V) : W=V := by
  induction W generalizing V with
  | nil =>
    cases V with
    | nil => rfl
    | cons y ys =>
      have h := congrArg List.length he
      simp [length_expanded,Nat.mul_succ] at h
      omega
  | cons x xs ih =>
    cases V with
    | nil =>
      have h := congrArg List.length he
      simp [length_expanded,Nat.mul_succ] at h
      omega
    | cons y ys =>
      change List.replicate a x ++ expanded a xs =
        List.replicate a y ++ expanded a ys at he
      obtain ⟨hhead,htail⟩ := split_equal he (by simp)
      have hpos : a= (a-1)+1 := by omega
      have hxy := congrArg List.head? hhead
      rw [hpos,List.replicate_succ,List.replicate_succ] at hxy
      simp only [List.head?_cons,Option.some.injEq] at hxy
      rw [hxy,ih ys htail]

theorem target_distinct (T : Table) (a : Nat) (ha : 1≤a) (h g : Nat)
    (hh : h<T.q) (hg : g<T.q)
    (he : expanded a (T.word h) = expanded a (T.word g)) : h=g :=
  T.distinct h hh g hg (expanded_injective a ha _ _ he)

#print axioms SparseMap.single_letter_budget
#print axioms SparseMap.encode_valid_at
#print axioms SparseMap.flat_repeated_length
#print axioms SparseMap.encoded_budget
#print axioms SparseMap.target_budget
#print axioms SparseMap.expanded_injective
#print axioms SparseMap.target_distinct
end SparseMap


/-! Signed Laurent weights for actual input blocks. Over the nonzero
parameter the product of all the actual mode scalars is the signed
power of the total paid cost, normalized by the diagonal output cost.
If that cost is nonnegative, the same expression is a natural power,
which has a well-defined specialization at zero. -/
namespace SparseMap
open Lean.Grind WordEnlarge Stretch
variable {F : Type} [Field F]

def payProduct (weight : Nat → Nat → F) : Nat → List (List Nat) → F
  | _,[] => 1
  | j,b::bs => (b.map (weight j)).prod * payProduct weight (j+1) bs

def inputWeight (T : Table) (t : F) (j x : Nat) : F := t ^ (T.weight j x)
def outputWeight (T : Table) (a : Nat) (t : F) (h : Nat) : F :=
  t ^ (-((a:Int)*T.oldCost h h))

theorem block_product (t : F) (ht : t≠0) (w : Nat → Int) (b : List Nat) :
    (b.map (fun x => t ^ (w x))).prod = t ^ (b.map w).sum := by
  induction b with
  | nil => exact (Field.zpow_zero t).symm
  | cons x b ih =>
    simp only [List.map_cons,List.prod_cons,List.sum_cons]
    rw [ih, Field.zpow_add ht]

/-- Exact actual product of weights in the listed slots, even with negative
integer exponents, over every field and nonzero parameter. -/
theorem actual_product (T : Table) (t : F) (ht : t≠0) (j : Nat) (xs : List (List Nat)) :
    payProduct (inputWeight T t) j xs = t ^ (paid T j xs) := by
  induction xs generalizing j with
  | nil => exact (Field.zpow_zero t).symm
  | cons b bs ih =>
    change (b.map (fun x => t ^ (T.weight j x))).prod * payProduct (inputWeight T t) (j+1) bs =
      t ^ ((b.map (T.weight j)).sum + paid T (j+1) bs)
    rw [block_product t ht (T.weight j) b,ih,Field.zpow_add ht]

/-- The output normalization cancels the diagonal cost, and a proved
nonnegative margin is represented by its natural exponent. -/
theorem normalized_product (T : Table) (a h : Nat) (t : F) (ht : t≠0)
    (xs : List (List Nat))
    (hn : 0 ≤ paid T 0 xs - (a:Int)*T.oldCost h h) :
    outputWeight T a t h * payProduct (inputWeight T t) 0 xs =
      t ^ (paid T 0 xs - (a:Int)*T.oldCost h h).toNat := by
  rw [outputWeight,actual_product T t ht,← Field.zpow_add ht]
  have he : -((a:Int)*T.oldCost h h)+paid T 0 xs =
      ((paid T 0 xs-(a:Int)*T.oldCost h h).toNat : Int) := by omega
  rw [he,Field.zpow_natCast]

/-- Direct evaluation of the regular monomial at the singular parameter. -/
theorem zero_natural (n : Nat) : (0:F)^n = if n=0 then 1 else 0 := by
  cases n with
  | zero => rw [Semiring.pow_zero]; rfl
  | succ n => rw [Semiring.pow_succ,Semiring.mul_zero]; rfl

end SparseMap
#print axioms SparseMap.block_product
#print axioms SparseMap.actual_product
#print axioms SparseMap.normalized_product
#print axioms SparseMap.zero_natural



/-!
Coefficient-line closure lemma for the ordered-word degeneration.
We use the Std field interface and availability of a point outside every finite
list. No polynomial identity theorem is assumed: a Horner-list root bound
is proved by synthetic division. A polynomial here is a finite expression
built from constants, coordinates, addition and multiplication.
-/

namespace ClosureLine
open Lean.Grind

universe u v
variable {F : Type u} [Field F]

def eval : List F → F → F
  | [], _ => 0
  | a :: p, t => a + t * eval p t

def quotient (r : F) : List F → List F
  | [] => []
  | _ :: [] => []
  | _ :: b :: p => eval (b :: p) r :: quotient r (b :: p)

theorem quotient_lt (r : F) {p : List F} (h : p ≠ []) :
    (quotient r p).length < p.length := by
  induction p with
  | nil => contradiction
  | cons a p ih =>
    cases p with
    | nil => simp [quotient]
    | cons b p =>
      have hh := ih (by simp)
      simp only [quotient, List.length_cons]
      simp only [List.length_cons] at hh
      omega

theorem synthetic (p : List F) (r t : F) :
    eval p t = eval p r + (t - r) * eval (quotient r p) t := by
  induction p with
  | nil =>
    simp only [eval, quotient]
    grind
  | cons a p ih =>
    cases p with
    | nil =>
      simp only [eval, quotient]
      grind
    | cons b p =>
      change a + t * eval (b :: p) t =
        a + r * eval (b :: p) r + (t-r) *
          (eval (b :: p) r + t * eval (quotient r (b :: p)) t)
      rw [ih]
      grind

/-- A polynomial with some nonzero value has only finitely many roots.
Its roots are covered by an explicit existential finite list. -/
theorem finite_roots (p : List F) (hne : ∃ t, eval p t ≠ 0) :
    ∃ roots : List F, ∀ t, eval p t = 0 → t ∈ roots := by
  induction n : p.length using Nat.strongRecOn generalizing p with
  | ind n ih =>
    by_cases hr : ∃ r, eval p r = 0
    · obtain ⟨r, hr⟩ := hr
      obtain ⟨s, hs⟩ := hne
      have hq : ∃ t, eval (quotient r p) t ≠ 0 := by
        refine ⟨s, ?_⟩
        intro h0
        apply hs
        rw [synthetic p r s, hr, h0]
        grind
      have hp : p ≠ [] := by
        intro he
        subst p
        exact hs rfl
      obtain ⟨roots, hroots⟩ := ih (quotient r p).length
        (by rw [← n]; exact quotient_lt r hp) (quotient r p) hq rfl
      refine ⟨r :: roots, ?_⟩
      intro t ht
      by_cases he : t = r
      · simp [he]
      · have hm := synthetic p r t
        rw [ht, hr] at hm
        have hz : (t - r) * eval (quotient r p) t = 0 := by grind
        rcases Field.of_mul_eq_zero hz with h | h
        · have : t = r := by grind
          contradiction
        · exact List.mem_cons_of_mem r (hroots t h)
    · refine ⟨[], ?_⟩
      intro t ht
      exact False.elim (hr ⟨t, ht⟩)

/-- This is the only infinitude input: an arbitrary finite list does not
exhaust the field. -/
def InfinitePoints (F : Type u) : Prop :=
  ∀ xs : List F, ∃ t : F, t ∉ xs

theorem zero_at_origin_of_nonzero_vanish
    (inf : InfinitePoints F) (p : List F)
    (h : ∀ t : F, t ≠ 0 → eval p t = 0) : eval p 0 = 0 := by
  by_cases hn : eval p 0 = 0
  · exact hn
  · exfalso
    obtain ⟨roots, hroots⟩ := finite_roots p ⟨0, hn⟩
    obtain ⟨t, ht⟩ := inf (0 :: roots)
    have ht0 : t ≠ 0 := by
      intro he
      subst t
      exact ht (by simp)
    exact ht (List.mem_cons_of_mem 0 (hroots t (h t ht0)))

def addCoeff : List F → List F → List F
  | [], q => q
  | p, [] => p
  | a :: p, b :: q => (a+b) :: addCoeff p q

theorem eval_addCoeff (p q : List F) (t : F) :
    eval (addCoeff p q) t = eval p t + eval q t := by
  induction p generalizing q with
  | nil =>
    simp only [addCoeff, eval]
    grind
  | cons a p ih =>
    cases q with
    | nil =>
      simp only [addCoeff, eval]
      grind
    | cons b q =>
      change a+b + t * eval (addCoeff p q) t =
        (a + t * eval p t) + (b + t * eval q t)
      rw [ih]
      grind

def scaleCoeff (a : F) : List F → List F
  | [] => []
  | b :: p => (a*b) :: scaleCoeff a p

theorem eval_scaleCoeff (p : List F) (a t : F) :
    eval (scaleCoeff a p) t = a * eval p t := by
  induction p with
  | nil =>
    simp only [scaleCoeff, eval]
    grind
  | cons b p ih =>
    change a*b + t * eval (scaleCoeff a p) t =
      a * (b + t * eval p t)
    rw [ih]
    grind

def mulCoeff : List F → List F → List F
  | [], _ => []
  | a :: p, q => addCoeff (scaleCoeff a q) (0 :: mulCoeff p q)

theorem eval_mulCoeff (p q : List F) (t : F) :
    eval (mulCoeff p q) t = eval p t * eval q t := by
  induction p with
  | nil =>
    simp only [mulCoeff, eval]
    grind
  | cons a p ih =>
    rw [mulCoeff, eval_addCoeff, eval_scaleCoeff]
    change a * eval q t + (0 + t * eval (mulCoeff p q) t) =
      (a + t * eval p t) * eval q t
    rw [ih]
    grind

def monoCoeff : Nat → List F
  | 0 => [1]
  | n+1 => 0 :: monoCoeff n

theorem eval_monoCoeff (n : Nat) (t : F) :
    eval (monoCoeff n) t = t ^ n := by
  induction n with
  | zero =>
    simp only [monoCoeff, eval, Semiring.pow_zero]
    grind
  | succ n ih =>
    change 0 + t * eval (monoCoeff n) t = t ^ (n+1)
    rw [ih, Semiring.pow_succ]
    grind

/-- Arbitrary index sets are permitted: every expression uses finitely
many coordinates because its syntax is inductive. -/
inductive Expr (F : Type u) (I : Type v)
  | const : F → Expr F I
  | var : I → Expr F I
  | add : Expr F I → Expr F I → Expr F I
  | mul : Expr F I → Expr F I → Expr F I

variable {I : Type v}

def Expr.value : Expr F I → (I → F) → F
  | .const a, _ => a
  | .var i, y => y i
  | .add p q, y => p.value y + q.value y
  | .mul p q, y => p.value y * q.value y

/-- The coefficient family has no negative exponents. None means
identically zero; Some 0 means the constant one, even at the origin. -/
def line (e : I → Option Nat) (t : F) (i : I) : F :=
  match e i with
  | none => 0
  | some n => t ^ n

/-- The support at zero is exactly the entries labeled Some 0. -/
theorem line_zero (e : I → Option Nat) (i : I) :
    line (F := F) e 0 i = if e i = some 0 then 1 else 0 := by
  cases h : e i with
  | none => simp [line, h]
  | some n =>
    cases n with
    | zero => simp [line, h, Semiring.pow_zero]
    | succ n =>
      simp only [line, h, Option.some.injEq, Nat.succ_ne_zero, ↓reduceIte]
      rw [Semiring.pow_succ]
      grind

def specialize (e : I → Option Nat) : Expr F I → List F
  | .const a => [a]
  | .var i => match e i with
    | none => []
    | some n => monoCoeff n
  | .add p q => addCoeff (specialize e p) (specialize e q)
  | .mul p q => mulCoeff (specialize e p) (specialize e q)

theorem specialize_value (e : I → Option Nat) (p : Expr F I) (t : F) :
    eval (specialize e p) t = p.value (line e t) := by
  induction p with
  | const a =>
    simp only [specialize, eval, Expr.value]
    grind
  | var i =>
    cases h : e i with
    | none => simp [specialize, Expr.value, line, h, eval]
    | some n => simp [specialize, Expr.value, line, h, eval_monoCoeff]
  | add p q hp hq =>
    simp only [specialize, eval_addCoeff, hp, hq, Expr.value]
  | mul p q hp hq =>
    simp only [specialize, eval_mulCoeff, hp, hq, Expr.value]

/-- Zariski closure defined by all finite polynomial expressions over F
vanishing on the actual set S. -/
def InClosure (S : (I → F) → Prop) (y : I → F) : Prop :=
  ∀ p : Expr F I, (∀ x, S x → p.value x = 0) → p.value y = 0

/-- Punctured monomial line implies its special value belongs to
the zero-set closure of the actual restriction family. -/
theorem monomial_line_in_closure
    (inf : InfinitePoints F) (e : I → Option Nat) (S : (I → F) → Prop)
    (h : ∀ t : F, t ≠ 0 → S (line e t)) :
    InClosure S (line e 0) := by
  intro p hp
  rw [← specialize_value e p 0]
  apply zero_at_origin_of_nonzero_vanish inf
  intro t ht
  rw [specialize_value]
  exact hp _ (h t ht)

#print axioms ClosureLine.synthetic
#print axioms ClosureLine.finite_roots
#print axioms ClosureLine.zero_at_origin_of_nonzero_vanish
#print axioms ClosureLine.eval_addCoeff
#print axioms ClosureLine.eval_scaleCoeff
#print axioms ClosureLine.eval_mulCoeff
#print axioms ClosureLine.eval_monoCoeff
#print axioms ClosureLine.line_zero
#print axioms ClosureLine.specialize_value
#print axioms ClosureLine.monomial_line_in_closure

end ClosureLine

/-! Closure of a family of actual sparse restrictions, using coordinates.
The definition of the family below is independent of the cost table. -/
namespace SparseMap
open Lean.Grind WordEnlarge Stretch ClosureLine
variable {F : Type} [Field F]

/-- One output label and q successive blocks of a input labels.
Each label is in {0,...,q-1}; there is no condition on the word produced. -/
structure Cell (q a : Nat) where
  h : Nat
  hlt : h < q
  xs : List (List Nat)
  len : xs.length = q
  flat : FlatOK a xs
  labels : ∀ b ∈ xs, ∀ x ∈ b, x < q

/-- Single-coordinate input and output rows. Each input slot in a block
uses the same row dictionary. Inputs select the unit or one radical letter;
outputs read one word of top length. -/
structure Rows (F : Type) (q a : Nat) where
  positive : 1 ≤ a
  src : Nat → Nat → Nat
  iw : Nat → Nat → F
  outWord : Nat → List Nat
  ow : Nat → F
  src_ok : ∀ j<q, ∀ h<q, src j h < q
  distinct : ∀ h<q, ∀ g<q, outWord h = outWord g → h=g
  out_ok : ∀ h<q, (outWord h).length = a*(q-1) ∧
    ∀ x ∈ outWord h, 0<x ∧ x<q

def inputs (src : Nat → Nat → Nat) : Nat → List (List Nat) → List (List Nat)
  | _, [] => []
  | j, b::bs => b.map (src j) :: inputs src (j+1) bs

theorem inputs_encode (T : Table) (j : Nat) (xs : List (List Nat)) :
    inputs T.letter j xs = encode T j xs := by
  induction xs generalizing j with
  | nil => rfl
  | cons b bs ih => simp only [inputs,encode,ih]

variable {q a : Nat}

/-- Coordinate expansion of the sparse row maps on the truncated
word multiplication tensor. Each row selects only one source index,
so no summation over other basis entries survives. -/
def restrictRows (R : Rows F q a) (i : Cell q a) : F :=
  if truncated (a*(q-1)) (inputs R.src 0 i.xs).flatten = some (R.outWord i.h) then
    R.ow i.h * payProduct R.iw 0 i.xs
  else 0

def SparseImage (y : Cell q a → F) : Prop :=
  ∃ R : Rows F q a, y = restrictRows R

def delta (i : Cell q a) : F :=
  if i.xs = List.replicate q (List.replicate a i.h) then 1 else 0

def construct (T : Table) (a : Nat) (ha : 1≤a) (t : F) : Rows F T.q a where
  positive := ha
  src := T.letter
  iw := inputWeight T t
  outWord := fun h => expanded a (T.word h)
  ow := outputWeight T a t
  src_ok := T.letterRange
  distinct := fun h hh g hg => target_distinct T a ha h g hh hg
  out_ok := fun h hh => target_budget T a h hh

def exponents (T : Table) (a : Nat) (i : Cell T.q a) : Option Nat :=
  polynomialEntry T a i.h i.xs

theorem nonzero_coordinate (T : Table) (htab : T.Strict) (a : Nat) (ha : 1≤a)
    (t : F) (ht : t≠0) (i : Cell T.q a) :
    line (exponents T a) t i = restrictRows (construct T a ha t) i := by
  have hh := coefficient_certificate T htab i.h a i.hlt i.xs i.len i.flat i.labels
  unfold restrictRows
  simp only [construct,inputs_encode]
  unfold line exponents polynomialEntry
  unfold coefficient at hh ⊢
  by_cases hm : truncated (a*(T.q-1)) (encode T 0 i.xs).flatten = some (expanded a (T.word i.h))
  · simp only [ite_eq_left hm] at hh ⊢
    have hn := hh.1 _ rfl
    exact (normalized_product T a i.h t ht i.xs hn).symm
  · simp only [ite_eq_right hm]
    rfl

theorem actual_sparse_member (T : Table) (htab : T.Strict) (a : Nat) (ha : 1≤a)
    (t : F) (ht : t≠0) : SparseImage (line (exponents T a) t) :=
  ⟨construct T a ha t, funext (nonzero_coordinate T htab a ha t ht)⟩

theorem zero_is_diagonal (T : Table) (htab : T.Strict) (a : Nat) :
    line (F:=F) (exponents T a) 0 = delta := by
  funext i
  rw [line_zero]
  have hreg := (regular_specialization (K:=F) T htab i.h a i.hlt i.xs i.len i.flat i.labels).2
  unfold exponents delta
  rw [← hreg]
  cases polynomialEntry T a i.h i.xs with
  | none => rfl
  | some n => cases n <;> rfl

theorem table_closure (inf : InfinitePoints F) (T : Table) (htab : T.Strict)
    (a : Nat) (ha : 1≤a) : InClosure (SparseImage (F:=F) (q:=T.q) (a:=a)) delta := by
  rw [←zero_is_diagonal T htab a]
  exact monomial_line_in_closure inf _ _ (actual_sparse_member T htab a ha)

/-- Over any infinite field, for every b >= 3 and a >= 1,
the width-(b+1) diagonal lies in the polynomial zero-set closure
of the sparse row restrictions of the degree-(ba) truncation. -/
theorem free_word_lower (inf : InfinitePoints F) (b a : Nat) (hb : 3≤b) (ha : 1≤a) :
    InClosure (SparseImage (F:=F) (q:=b+1) (a:=a)) delta := by
  obtain ⟨T,hq,htab⟩ := all_sizes (b-3)
  have h : T.q=b+1 := by omega
  rw [←h]
  exact table_closure inf T htab a ha

end SparseMap
#print axioms SparseMap.inputs_encode
#print axioms SparseMap.nonzero_coordinate
#print axioms SparseMap.actual_sparse_member
#print axioms SparseMap.zero_is_diagonal
#print axioms SparseMap.table_closure
#print axioms SparseMap.free_word_lower


/-! Enumerate the full truncated-word basis, including the empty word.
The label zero denotes the unit and is not a radical letter.
The enumeration is constructive and contains every legal word exactly once. -/
namespace FullMap
open Stretch

def legal (q r : Nat) (w : List Nat) : Prop :=
  w.length ≤ r ∧ ∀ x ∈ w, 0 < x ∧ x < q

def alphabet (q : Nat) : List Nat :=
  List.range' 1 (q-1)

theorem alphabet_iff (q x : Nat) : x ∈ alphabet q ↔ 0 < x ∧ x < q := by
  rw [alphabet, List.mem_range'_1]
  omega

theorem alphabet_nodup (q : Nat) : (alphabet q).Nodup := by
  unfold alphabet
  exact List.nodup_range'

def words (q : Nat) : Nat → List (List Nat)
  | 0 => [[]]
  | r + 1 => [] :: (alphabet q).flatMap (fun a => (words q r).map (List.cons a))

theorem empty_mem_words (q r : Nat) : [] ∈ words q r := by
  cases r <;> simp [words]

theorem cons_words_iff (q r a : Nat) (w : List Nat) :
    a :: w ∈ words q (r+1) ↔ a ∈ alphabet q ∧ w ∈ words q r := by
  constructor
  · intro h
    have hm : a :: w ∈ (alphabet q).flatMap (fun b => (words q r).map (List.cons b)) :=
      (List.mem_cons.mp h).resolve_left (by simp)
    obtain ⟨b, hb, ht⟩ := List.mem_flatMap.mp hm
    obtain ⟨v, hv, he⟩ := List.mem_map.mp ht
    injection he with hab hw
    simpa [hab, hw] using And.intro hb hv
  · rintro ⟨ha, hw⟩
    exact List.mem_cons_of_mem _ (List.mem_flatMap.mpr
      ⟨a, ha, List.mem_map.mpr ⟨w, hw, rfl⟩⟩)

theorem words_iff (q r : Nat) (w : List Nat) : w ∈ words q r ↔ legal q r w := by
  induction r generalizing w with
  | zero =>
      cases w <;> simp [words, legal]
  | succ r ih =>
      cases w with
      | nil => simp [words, legal]
      | cons a w =>
          rw [cons_words_iff, alphabet_iff, ih]
          simp only [legal, List.length_cons, List.forall_mem_cons]
          constructor
          · rintro ⟨ha, hl, hw⟩
            exact ⟨by omega, ha, hw⟩
          · rintro ⟨hl, ha, hw⟩
            exact ⟨ha, by omega, hw⟩

theorem words_nodup (q r : Nat) : (words q r).Nodup := by
  induction r with
  | zero => simp [words]
  | succ r ih =>
      rw [words, List.nodup_cons]
      constructor
      · simp [List.mem_flatMap, List.mem_map]
      · rw [List.nodup_iff_pairwise_ne, List.pairwise_flatMap]
        constructor
        · intro a _
          exact List.Pairwise.map (List.cons a)
            (fun x y hxy he => hxy (List.cons.inj he).2) ih
        · apply (alphabet_nodup q).imp
          intro a b hab u hu v hv he
          obtain ⟨u', _, rfl⟩ := List.mem_map.mp hu
          obtain ⟨v', _, rfl⟩ := List.mem_map.mp hv
          exact hab (List.cons.inj he).1

theorem low_legal (q r x : Nat) (hr : 1 ≤ r) (hx : x < q) :
    legal q r (if x=0 then [] else [x]) := by
  by_cases h : x = 0
  · simp [h, legal]
  · simp [h, legal, hr, hx]
    omega

end FullMap

#print axioms FullMap.alphabet_iff
#print axioms FullMap.alphabet_nodup
#print axioms FullMap.empty_mem_words
#print axioms FullMap.cons_words_iff
#print axioms FullMap.words_iff
#print axioms FullMap.words_nodup
#print axioms FullMap.low_legal


namespace FullMap
open Stretch SparseMap Lean.Grind
variable {F : Type} [Field F]

def low (x : Nat) : List Nat := if x=0 then [] else [x]

def pairs (src : Nat→Nat→Nat) (iw : Nat→Nat→F) :
    Nat → List (List Nat) → List (F × List Nat)
  | _,[] => []
  | j,b::bs => b.map (fun x=>(iw j x,low (src j x))) ++ pairs src iw (j+1) bs

-- Std's Field interface supplies the multiplicative laws but not
-- the typeclass instance used by List.prod_append.
theorem field_prod_append (xs ys : List F) : (xs++ys).prod=xs.prod*ys.prod := by
  induction xs with
  | nil => simp only [List.nil_append,List.prod_nil,Semiring.one_mul]
  | cons x xs ih =>
    simp only [List.cons_append,List.prod_cons,ih,Semiring.mul_assoc]

theorem pair_prod (src : Nat→Nat→Nat) (iw : Nat→Nat→F) (j : Nat)
    (xs : List (List Nat)) :
    ((pairs src iw j xs).map Prod.fst).prod=payProduct iw j xs := by
  induction xs generalizing j with
  | nil => rfl
  | cons b bs ih =>
    simp [pairs,payProduct,List.map_append,List.map_map,Function.comp_def,field_prod_append,ih]

-- The entire ordered list of word basis elements, before multiplication.
omit [Field F] in
theorem pair_words (src : Nat→Nat→Nat) (iw : Nat→Nat→F) (j : Nat)
    (xs : List (List Nat)) :
    (pairs src iw j xs).map Prod.snd = ((inputs src j xs).flatten).map low := by
  induction xs generalizing j with
  | nil => rfl
  | cons b bs ih =>
    simp [pairs,inputs,List.flatten_cons,List.map_append,List.map_map,Function.comp_def,ih]

theorem fold_map_low (r : Nat) (letters : List Nat) (u : Option (List Nat)) :
    (letters.map low).foldl (fun u w=>wordMul r u (some w)) u =
      letters.foldl (multiplyLetter r) u := by
  induction letters generalizing u with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.map_cons,List.foldl_cons]
    exact ih (wordMul r u (some (low x)))

omit [Field F] in
theorem pair_fold (src : Nat→Nat→Nat) (iw : Nat→Nat→F) (r j : Nat)
    (xs : List (List Nat)) :
    ((pairs src iw j xs).map Prod.snd).foldl (fun u w=>wordMul r u (some w)) (some []) =
      truncated r (inputs src j xs).flatten := by
  rw [pair_words,fold_map_low]
  rfl

omit [Field F] in
theorem lower_input_valid {q a : Nat} (R : Rows F q a) (j : Nat)
    (xs : List (List Nat)) (hlen : j+xs.length ≤ q)
    (hlabels : ∀ b∈xs, ∀ x∈b, x<q) :
    ∀ x∈(inputs R.src j xs).flatten, x<q := by
  induction xs generalizing j with
  | nil => simp [inputs]
  | cons b bs ih =>
    have hj : j<q := by simp only [List.length_cons] at hlen; omega
    have ht : j+1+bs.length ≤ q := by simp only [List.length_cons] at hlen; omega
    intro x hx
    simp only [inputs,List.flatten_cons,List.mem_append] at hx
    rcases hx with hm|hm
    · obtain ⟨y,hy,rfl⟩ := List.mem_map.mp hm
      exact R.src_ok j hj y (hlabels b (by simp) y hy)
    · exact ih (j+1) ht (fun c hc => hlabels c (by simp [hc])) x hm

omit [Field F] in
theorem pair_mem {q a : Nat} (R : Rows F q a) (i : Cell q a)
    (p : F × List Nat) (hp : p∈pairs R.src R.iw 0 i.xs) :
    ∃ x<q,p.2=low x := by
  have hm : p.2 ∈ (pairs R.src R.iw 0 i.xs).map Prod.snd :=
    List.mem_map.mpr ⟨p,hp,rfl⟩
  rw [pair_words] at hm
  obtain ⟨x,hx,he⟩ := List.mem_map.mp hm
  have hl : 0+i.xs.length ≤ q := by simp [i.len]
  exact ⟨x,lower_input_valid R 0 i.xs hl i.labels x hx,he.symm⟩

#print axioms FullMap.field_prod_append
#print axioms FullMap.pair_prod
#print axioms FullMap.pair_words
#print axioms FullMap.fold_map_low
#print axioms FullMap.pair_fold
#print axioms FullMap.lower_input_valid
#print axioms FullMap.pair_mem

end FullMap


/-! Coordinate contraction of a general row family against the bounded
ordered-word product: all source words are summed, before making any
sparsity assumption on the rows. -/
namespace FullMap
open Stretch Lean.Grind
variable {F : Type} [Field F]

def contract (W : List (List Nat)) (r : Nat) (out : List Nat → F) :
    List (List Nat → F) → Option (List Nat) → F
  | [],acc => (W.map (fun w => out w * (if acc = some w then 1 else 0))).sum
  | input::rows,acc => (W.map (fun w => input w * contract W r out rows (wordMul r acc (some w)))).sum

def pick (z : F) (w x : List Nat) : F := if x=w then z else 0

theorem sum_pick_absent (W : List (List Nat)) (y : List Nat) (hy : y∉W)
    (z : F) (f : List Nat → F) : (W.map (fun x => pick z y x * f x)).sum=0 := by
  induction W with
  | nil => rfl
  | cons x W ih =>
    have he : x≠y := by
      intro h
      subst x
      exact hy (by simp)
    have htail : y∉W := fun h => hy (List.mem_cons.mpr (Or.inr h))
    rw [List.map_cons,List.sum_cons,show pick z y x=0 by simp [pick,he],Semiring.zero_mul,ih htail,Semiring.add_zero]

/-- Summation against a genuine sparse row is selection, provided every
source basis word appears once and the selected word is included. -/
theorem sum_pick_mul (W : List (List Nat)) (nd : W.Nodup) (y : List Nat) (hy : y∈W)
    (z : F) (f : List Nat → F) : (W.map (fun x => pick z y x * f x)).sum=z*f y := by
  induction W with
  | nil => simp at hy
  | cons x W ih =>
    have hn := List.nodup_cons.mp nd
    by_cases he : x=y
    · subst x
      simp only [List.map_cons,List.sum_cons,pick,ite_true]
      rw [show (W.map (fun x => (if x=y then z else 0)*f x)).sum=0 by
        exact sum_pick_absent W y hn.1 z f,Semiring.add_zero]
    · have htail : y∈W := by
        rcases List.mem_cons.mp hy with he'|he'
        · exact False.elim (he he'.symm)
        · exact he'
      simp only [List.map_cons,List.sum_cons]
      rw [show pick z y x=0 by simp [pick,he],Semiring.zero_mul,ih hn.2 htail,Semiring.add_comm 0 _,Semiring.add_zero]

/-- General coordinate sum evaluated on the specified sparse inputs.
The proof removes one summation at a time, retaining the actual wordMul
recursion and the terminal output coordinate test. -/
theorem contract_sparse (W : List (List Nat)) (nd : W.Nodup) (r : Nat)
    (y : List Nat) (hy : y∈W) (oz : F) (pairs : List (F × List Nat))
    (hm : ∀ p∈pairs,p.2∈W) (acc : Option (List Nat)) :
    contract W r (pick oz y) (pairs.map (fun p=>pick p.1 p.2)) acc =
      if (pairs.map Prod.snd).foldl (fun u w=>wordMul r u (some w)) acc = some y
      then oz * (pairs.map Prod.fst).prod else 0 := by
  induction pairs generalizing acc with
  | nil =>
    simp only [List.map_nil,List.foldl_nil,List.prod_nil,contract]
    rw [sum_pick_mul W nd y hy oz]
    split <;> simp [*,Semiring.mul_one,Semiring.mul_zero]
  | cons p pairs ih =>
    have hp := hm p (by simp)
    have htail : ∀ p∈pairs,p.2∈W := fun p hp => hm p (List.mem_cons.mpr (Or.inr hp))
    simp only [List.map_cons,List.foldl_cons,List.prod_cons,contract]
    rw [sum_pick_mul W nd p.2 hp p.1,ih htail]
    split
    · rw [← Semiring.mul_assoc,CommRing.mul_comm p.1 oz,Semiring.mul_assoc]
    · rw [Semiring.mul_zero]

end FullMap
#print axioms FullMap.sum_pick_absent
#print axioms FullMap.sum_pick_mul
#print axioms FullMap.contract_sparse

/-! Full coordinate restrictions, with no sparsity or equality constraints
on the rows in different slots. The calculation below turns the sparse
certificate into a lower bound for this full image. -/
namespace FullMap
open WordEnlarge Stretch Lean.Grind SparseMap ClosureLine

variable {F : Type} [Field F] {q a : Nat}

/-- Input matrix entry at block j, position k, target label x, source
word w. Values outside the finite index ranges are ignored. -/
abbrev InputMatrices (F : Type) := Nat → Nat → Nat → List Nat → F
abbrev OutputMatrix (F : Type) := Nat → List Nat → F

def readBlock (A : InputMatrices F) (j : Nat) :
    Nat → List Nat → List (List Nat → F)
  | _, [] => []
  | k, x::xs => A j k x :: readBlock A j (k+1) xs

def readSlots (A : InputMatrices F) : Nat → List (List Nat) → List (List Nat → F)
  | _, [] => []
  | j, b::bs => readBlock A j 0 b ++ readSlots A (j+1) bs

omit [Field F] in
theorem readBlock_length (A : InputMatrices F) (j k : Nat) (b : List Nat) :
    (readBlock A j k b).length = b.length := by
  induction b generalizing k with
  | nil => rfl
  | cons x b ih => simp only [readBlock, List.length_cons,ih]

omit [Field F] in
theorem readSlots_length (A : InputMatrices F) (j : Nat) (xs : List (List Nat))
    (hf : FlatOK a xs) : (readSlots A j xs).length = xs.length*a := by
  induction xs generalizing j with
  | nil => simp [readSlots]
  | cons b bs ih =>
    have hb := hf b (by simp)
    have ht : FlatOK a bs := fun y hy => hf y (by simp [hy])
    simp only [readSlots, List.length_append,readBlock_length,hb, ih (j+1) ht,
      List.length_cons,Nat.succ_mul]
    omega

/-- Sum over all source words at every slot, with tensors written in
the word basis. The empty initial accumulator is the unit. -/
def transformed (A : InputMatrices F) (B : OutputMatrix F) (i : Cell q a) : F :=
  contract (words q (a*(q-1))) (a*(q-1)) (B i.h) (readSlots A 0 i.xs) (some [])

def Image (y : Cell q a → F) : Prop :=
  ∃ A : InputMatrices F, ∃ B : OutputMatrix F, y = transformed A B

def sparseInputs (R : Rows F q a) : InputMatrices F :=
  fun j _ x => pick (R.iw j x) (low (R.src j x))

def sparseOutput (R : Rows F q a) : OutputMatrix F :=
  fun h => pick (R.ow h) (R.outWord h)

theorem read_picks (R : Rows F q a) (j k : Nat) (b : List Nat) :
    readBlock (sparseInputs R) j k b =
      b.map (fun x => pick (R.iw j x) (low (R.src j x))) := by
  induction b generalizing k with
  | nil => rfl
  | cons x b ih =>
    rw [readBlock, ih, List.map_cons]
    rfl

theorem all_picks (R : Rows F q a) (j : Nat) (xs : List (List Nat)) :
    readSlots (sparseInputs R) j xs =
      (pairs R.src R.iw j xs).map (fun p => pick p.1 p.2) := by
  induction xs generalizing j with
  | nil => rfl
  | cons b bs ih =>
    rw [readSlots, read_picks, ih, pairs, List.map_append, List.map_map]
    rfl

theorem sparse_is_full (R : Rows F q a) (hq : 2 ≤ q) (i : Cell q a) :
    transformed (sparseInputs R) (sparseOutput R) i = restrictRows R i := by
  have hr : 1 ≤ a*(q-1) := Nat.mul_pos R.positive (by omega)
  have hout : R.outWord i.h ∈ words q (a*(q-1)) := by
    apply (words_iff _ _ _).mpr
    obtain ⟨hl,hv⟩ := R.out_ok i.h i.hlt
    exact ⟨Nat.le_of_eq hl,hv⟩
  have hm : ∀ p∈pairs R.src R.iw 0 i.xs, p.2∈words q (a*(q-1)) := by
    intro p hp
    obtain ⟨x,hx,he⟩ := pair_mem R i p hp
    rw [he]
    exact (words_iff _ _ _).mpr (low_legal q _ x hr hx)
  unfold transformed sparseOutput
  rw [all_picks, contract_sparse _ (words_nodup _ _) _ _ hout _ _ hm, pair_fold, pair_prod]
  rfl

theorem image_inclusion (hq : 2 ≤ q) (y : Cell q a → F)
    (h : SparseImage y) : Image y := by
  obtain ⟨R,rfl⟩ := h
  exact ⟨sparseInputs R,sparseOutput R,(funext (sparse_is_full R hq)).symm⟩

theorem universal_closure (inf : InfinitePoints F) (b a : Nat) (hb : 3≤b) (ha : 1≤a) :
    InClosure (Image (F:=F) (q:=b+1) (a:=a)) delta := by
  intro p hp
  exact free_word_lower inf b a hb ha p
    (fun y hy => hp y (image_inclusion (by omega) y hy))

end FullMap
#print axioms FullMap.readBlock_length
#print axioms FullMap.readSlots_length
#print axioms FullMap.read_picks
#print axioms FullMap.all_picks
#print axioms FullMap.sparse_is_full
#print axioms FullMap.image_inclusion
#print axioms FullMap.universal_closure

/-! Component-gating for genuinely summed coordinate contractions. -/
namespace MultiMap
open FullMap Lean.Grind
variable {F : Type} [Field F] {m : Nat}

def gate (c : Fin m) (row : List Nat → F) (d : Fin m) : List Nat → F :=
  if d=c then row else fun _ => 0

theorem sum_zeros {A : Type} (xs : List A) : (xs.map (fun _ => (0:F))).sum=0 := by
  induction xs with
  | nil => rfl
  | cons x xs ih => rw [List.map_cons,List.sum_cons,ih,Semiring.add_zero]

theorem contract_zero_out (W : List (List Nat)) (r : Nat)
    (rows : List (List Nat → F)) (acc : Option (List Nat)) :
    contract W r (fun _ => 0) rows acc=0 := by
  induction rows generalizing acc with
  | nil =>
    unfold contract
    have he : (W.map (fun w => (0:F) * (if acc=some w then 1 else 0))) =
        W.map (fun _ => (0:F)) := List.map_congr_left (fun w _ => Semiring.zero_mul _)
    rw [he,sum_zeros]
  | cons row rows ih =>
    unfold contract
    have he : (W.map (fun w => row w * contract W r (fun _ => 0) rows (Stretch.wordMul r acc (some w)))) =
        W.map (fun _ => (0:F)) := by
      apply List.map_congr_left
      intro w hw
      rw [ih,Semiring.mul_zero]
    rw [he,sum_zeros]

theorem contract_zero_head (W : List (List Nat)) (r : Nat) (out : List Nat → F)
    (rows : List (List Nat → F)) (acc : Option (List Nat)) :
    contract W r out ((fun _ => 0)::rows) acc=0 := by
  unfold contract
  have he : (W.map (fun w => (0:F)*contract W r out rows (Stretch.wordMul r acc (some w)))) =
      W.map (fun _ => (0:F)) := List.map_congr_left (fun w _ => Semiring.zero_mul _)
  rw [he,sum_zeros]

/-- The gate keeps exactly a component's own input and output rows; any
mismatched component gives an actual zero summand contraction. -/
theorem gated_contract (W : List (List Nat)) (r : Nat)
    (out : List Nat → F) (rows : List (List Nat → F)) (ds : List (Fin m))
    (hl : ds.length = rows.length) (c h : Fin m) (acc : Option (List Nat)) :
    contract W r (gate c out h)
      (List.zipWith (fun row d => row d) (rows.map (gate c)) ds) acc =
      if h=c ∧ ds=List.replicate rows.length c then contract W r out rows acc else 0 := by
  by_cases hout : h=c
  · subst h
    induction rows generalizing ds acc with
    | nil =>
      cases ds with
      | nil => simp [gate]
      | cons d ds => simp at hl
    | cons row rows ih =>
      cases ds with
      | nil => simp at hl
      | cons d ds =>
        simp only [List.length_cons,Nat.succ.injEq] at hl
        simp only [List.map_cons,List.zipWith_cons_cons, List.length_cons,List.replicate_succ,List.cons.injEq,true_and]
        by_cases hd : d=c
        · subst d
          simp only [gate,ite_true,true_and]
          by_cases ht : ds=List.replicate rows.length c
          · rw [ite_eq_left ht]
            unfold contract
            congr 1
            apply List.map_congr_left
            intro w hw
            have he := ih ds hl (Stretch.wordMul r acc (some w))
            simp only [gate,ite_true,true_and,ite_eq_left ht] at he
            rw [he]
          · rw [ite_eq_right ht]
            unfold contract
            have he : (W.map (fun w => row w * contract W r out
                (List.zipWith (fun row d => row d) (rows.map (gate c)) ds)
                (Stretch.wordMul r acc (some w)))) = W.map (fun _ => (0:F)) := by
              apply List.map_congr_left
              intro w hw
              have hc := ih ds hl (Stretch.wordMul r acc (some w))
              simp only [gate,ite_true,true_and,ite_eq_right ht] at hc
              rw [hc,Semiring.mul_zero]
            rw [he,sum_zeros]
        · simp [gate,hd]
          exact contract_zero_head W r out _ acc
  · simp [gate,hout]
    exact contract_zero_out W r _ acc

end MultiMap
#print axioms MultiMap.sum_zeros
#print axioms MultiMap.contract_zero_out
#print axioms MultiMap.contract_zero_head
#print axioms MultiMap.gated_contract
/-! Direct sums in full matrix coordinates. -/
namespace MultiMap
open FullMap SparseMap ClosureLine Lean.Grind

variable {F : Type} [Field F] {m q a : Nat}

structure ProductCell (m q a : Nat) where
  base : Cell q a
  output : Fin m
  tags : List (Fin m)
  size : tags.length = q*a

/-- The two families of matrices have separate source and target component
indices. No block-diagonal constraints are imposed in the definition. -/
abbrev Inputs (F : Type) (m : Nat) := Fin m → InputMatrices (Fin m → F)
abbrev Outputs (F : Type) (m : Nat) := Fin m → OutputMatrix (Fin m → F)

def term (A : Inputs F m) (B : Outputs F m) (i : ProductCell m q a) (c : Fin m) : F :=
  contract (words q (a*(q-1))) (a*(q-1)) (fun w => B c i.base.h w i.output)
    (List.zipWith (fun (row : List Nat → Fin m → F) d w => row w d)
      (readSlots (A c) 0 i.base.xs) i.tags) (some [])

def actual (A : Inputs F m) (B : Outputs F m) (i : ProductCell m q a) : F :=
  ((List.finRange m).map (term A B i)).sum

def productImage (y : ProductCell m q a → F) : Prop :=
  ∃ A : Inputs F m, ∃ B : Outputs F m, y = actual A B

def wideDelta (i : ProductCell m q a) : F :=
  if i.tags = List.replicate (q*a) i.output ∧
     i.base.xs = List.replicate q (List.replicate a i.base.h) then 1 else 0

def diagLift (y : Cell q a → F) (i : ProductCell m q a) : F :=
  if i.tags = List.replicate (q*a) i.output then y i.base else 0

def liftIn (A : InputMatrices F) : Inputs F m :=
  fun c j k x w d => gate c (A j k x) d w

def liftOut (B : OutputMatrix F) : Outputs F m :=
  fun c h w d => gate c (B h) d w

def turn (row : List Nat → Fin m → F) (d : Fin m) (w : List Nat) : F := row w d

theorem block_gate (A : InputMatrices F) (c : Fin m) (j k : Nat) (xs : List Nat) :
    (readBlock (liftIn A c) j k xs).map turn =
    (readBlock A j k xs).map (gate c) := by
  induction xs generalizing k with
  | nil => rfl
  | cons x xs ih =>
    simp only [readBlock, List.map_cons, ih]
    rfl

theorem slots_gate (A : InputMatrices F) (c : Fin m) (j : Nat) (xs : List (List Nat)) :
    (readSlots (liftIn A c) j xs).map turn =
    (readSlots A j xs).map (gate c) := by
  induction xs generalizing j with
  | nil => rfl
  | cons x xs ih => simp only [readSlots, List.map_append, block_gate, ih]

omit [Field F] in
theorem zip_turn (rs : List (List Nat → Fin m → F)) (ds : List (Fin m)) :
    List.zipWith (fun (row : List Nat → Fin m → F) d w => row w d) rs ds =
    List.zipWith (fun (row : Fin m → List Nat → F) d => row d) (rs.map turn) ds := by
  induction rs generalizing ds with
  | nil => rfl
  | cons r rs ih =>
    cases ds with
    | nil => rfl
    | cons d ds =>
      simp only [List.zipWith, List.map_cons, ih]
      rfl

theorem term_gate (A : InputMatrices F) (B : OutputMatrix F) (i : ProductCell m q a)
    (c : Fin m) :
    term (liftIn A) (liftOut B) i c =
      if i.output=c ∧ i.tags=List.replicate (q*a) c then transformed A B i.base else 0 := by
  have hl : (readSlots A 0 i.base.xs).length = q*a := by
    rw [readSlots_length A 0 _ i.base.flat, i.base.len]
  unfold term liftOut
  rw [zip_turn, slots_gate, gated_contract _ _ (B i.base.h) _ _ (i.size.trans hl.symm),
    hl]
  rfl

theorem sum_at (cs : List (Fin m)) (nd : cs.Nodup) (h : Fin m) (z : F) :
    (cs.map (fun c => if h=c then z else 0)).sum = if h ∈ cs then z else 0 := by
  induction cs with
  | nil => simp
  | cons c cs ih =>
    obtain ⟨hn,ht⟩ := List.nodup_cons.mp nd
    rw [List.map_cons,List.sum_cons,ih ht]
    by_cases eq : h=c
    · subst h
      simp [hn,Semiring.add_zero]
    · simp [eq,Semiring.add_comm (0:F),Semiring.add_zero]

theorem actual_lift (A : InputMatrices F) (B : OutputMatrix F) :
    actual (liftIn A) (liftOut B) = diagLift (m:=m) (q:=q) (a:=a) (transformed A B) := by
  funext i
  have he : term (liftIn A) (liftOut B) i =
      fun c => if i.output = c then diagLift (transformed A B) i else 0 := by
    funext c
    rw [term_gate]
    by_cases eq : i.output = c
    · subst c
      simp [diagLift]
    · simp [eq]
  unfold actual
  rw [he,sum_at _ (List.nodup_finRange _),ite_eq_left (List.mem_finRange i.output)]

theorem lift_image (y : Cell q a → F) (hy : FullMap.Image y) :
    productImage (diagLift (m:=m) y) := by
  obtain ⟨A,B,rfl⟩ := hy
  exact ⟨liftIn A,liftOut B,(actual_lift A B).symm⟩

/-- Polynomial pullback needs neither a choice of curve nor a common
denominator. The same actual restriction is copied into all blocks. -/
def pull : Expr F (ProductCell m q a) → Expr F (Cell q a)
  | .const z => .const z
  | .var i => if i.tags=List.replicate (q*a) i.output then .var i.base else .const 0
  | .add p r => .add (pull p) (pull r)
  | .mul p r => .mul (pull p) (pull r)

theorem pull_value (p : Expr F (ProductCell m q a)) (y : Cell q a → F) :
    (pull p).value y = p.value (diagLift y) := by
  induction p with
  | const => rfl
  | var i =>
    simp only [pull,Expr.value,diagLift]
    split <;> rfl
  | add p r ip ir => simp only [pull,Expr.value,ip,ir]
  | mul p r ip ir => simp only [pull,Expr.value,ip,ir]

theorem lift_closure (y : Cell q a → F) (hy : InClosure FullMap.Image y) :
    InClosure productImage (diagLift (m:=m) y) := by
  intro p hp
  rw [← pull_value]
  apply hy
  intro z hz
  rw [pull_value]
  exact hp _ (lift_image z hz)

theorem lift_delta :
    diagLift (F:=F) (m:=m) (q:=q) (a:=a) delta = wideDelta := by
  funext i
  by_cases h : i.tags=List.replicate (q*a) i.output <;> simp [diagLift,wideDelta,delta,h]

theorem direct_sum_lower (inf : InfinitePoints F) (b a m : Nat) (hb : 3≤b) (ha : 1≤a) :
    InClosure (productImage (F:=F) (m:=m) (q:=b+1) (a:=a)) wideDelta := by
  rw [← lift_delta]
  exact lift_closure _ (universal_closure inf b a hb ha)

end MultiMap
#print axioms MultiMap.block_gate
#print axioms MultiMap.slots_gate
#print axioms MultiMap.zip_turn
#print axioms MultiMap.term_gate
#print axioms MultiMap.sum_at
#print axioms MultiMap.actual_lift
#print axioms MultiMap.lift_image
#print axioms MultiMap.pull_value
#print axioms MultiMap.lift_closure
#print axioms MultiMap.lift_delta
#print axioms MultiMap.direct_sum_lower

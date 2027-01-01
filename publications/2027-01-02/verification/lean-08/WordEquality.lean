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


/-! A determinant functional via alternating deletion of a column.
The argument uses no division by 2, and so works in all characteristics.
-/
namespace Exterior
open Lean.Grind
variable {F I : Type} [Field F]

/-- Alternate over the possible columns of the first row, deleting the
chosen column from the argument of the continuation. -/
def wedge (f : I → F) : (List I → F) → List I → F
  | _, [] => 0
  | g, c::cs => f c * g cs - wedge f (fun xs => g (c::xs)) cs

theorem wedge_add_row (f g : I → F) (k : List I → F) (cs : List I) :
    wedge (fun i => f i+g i) k cs = wedge f k cs + wedge g k cs := by
  induction cs generalizing k with
  | nil => simp [wedge,Semiring.add_zero]
  | cons c cs ih =>
    simp only [wedge,ih]
    grind

theorem wedge_scale_row (f : I → F) (z : F) (k : List I → F) (cs : List I) :
    wedge (fun i => z*f i) k cs = z*wedge f k cs := by
  induction cs generalizing k with
  | nil => simp [wedge,Semiring.mul_zero]
  | cons c cs ih =>
    simp only [wedge,ih]
    grind

theorem wedge_add_fun (f : I → F) (g h : List I → F) (cs : List I) :
    wedge f (fun xs => g xs+h xs) cs = wedge f g cs + wedge f h cs := by
  induction cs generalizing g h with
  | nil => simp [wedge,Semiring.add_zero]
  | cons c cs ih =>
    simp only [wedge,ih]
    grind

theorem wedge_scale_fun (f : I → F) (z : F) (g : List I → F) (cs : List I) :
    wedge f (fun xs => z*g xs) cs = z*wedge f g cs := by
  induction cs generalizing g with
  | nil => simp [wedge,Semiring.mul_zero]
  | cons c cs ih =>
    simp only [wedge,ih]
    grind

theorem wedge_sub_fun (f : I → F) (g h : List I → F) (cs : List I) :
    wedge f (fun xs => g xs-h xs) cs = wedge f g cs - wedge f h cs := by
  induction cs generalizing g h with
  | nil => simp only [wedge]; grind
  | cons c cs ih =>
    simp only [wedge,ih]
    grind

theorem wedge_zero_fun (f : I → F) (cs : List I) : wedge f (fun _ => 0) cs=0 := by
  induction cs with
  | nil => rfl
  | cons c cs ih => simp only [wedge,ih]; grind

theorem wedge_zero_on (f : I → F) (g : List I → F) (cs : List I)
    (h : ∀ c∈cs, f c=0) : wedge f g cs=0 := by
  induction cs generalizing g with
  | nil => rfl
  | cons c cs ih =>
    have hc := h c (by simp)
    have ht : ∀ d∈cs, f d=0 := fun d hd => h d (by simp [hd])
    rw [wedge,hc,Semiring.zero_mul,ih _ ht]
    grind

/-- Two adjacent equal rows annihilate the alternating deletion operator.
This is proved directly, not by dividing an antisymmetry identity by two. -/
theorem wedge_square (f : I → F) (g : List I → F) (cs : List I) :
    wedge f (wedge f g) cs=0 := by
  induction cs generalizing g with
  | nil => rfl
  | cons c cs ih =>
    simp only [wedge]
    rw [wedge_sub_fun,wedge_scale_fun,ih]
    grind

/-- Changing the order of adjacent deletion operators reverses sign. -/
theorem wedge_swap (f g : I → F) (k : List I → F) (cs : List I) :
    wedge f (wedge g k) cs = -wedge g (wedge f k) cs := by
  induction cs generalizing k with
  | nil => simp only [wedge]; grind
  | cons c cs ih =>
    simp only [wedge]
    rw [wedge_sub_fun,wedge_scale_fun,wedge_sub_fun,wedge_scale_fun,ih]
    grind

/-- Terminal result in a zero-dimensional column space. -/
def emptyValue (cs : List I) : F := if cs.isEmpty then 1 else 0

/-- Apply the alternating deletion operators in the listed row order. -/
def evaluate : List (I → F) → List I → F
  | [] => emptyValue
  | f::fs => wedge f (evaluate fs)

/-- Linearity in a row at an arbitrary position. -/
theorem evaluate_add (u v : List (I → F)) (f g : I → F) (cs : List I) :
    evaluate (u++(fun i => f i+g i)::v) cs =
      evaluate (u++f::v) cs + evaluate (u++g::v) cs := by
  induction u generalizing cs with
  | nil => exact wedge_add_row f g (evaluate v) cs
  | cons x u ih =>
    change wedge x (evaluate (u++(fun i => f i+g i)::v)) cs =
      wedge x (evaluate (u++f::v)) cs + wedge x (evaluate (u++g::v)) cs
    have he : evaluate (u++(fun i => f i+g i)::v) =
        (fun ys => evaluate (u++f::v) ys + evaluate (u++g::v) ys) := funext ih
    rw [he,wedge_add_fun]

theorem evaluate_scale (u v : List (I → F)) (f : I → F) (z : F) (cs : List I) :
    evaluate (u++(fun i => z*f i)::v) cs = z*evaluate (u++f::v) cs := by
  induction u generalizing cs with
  | nil => exact wedge_scale_row f z (evaluate v) cs
  | cons x u ih =>
    change wedge x (evaluate (u++(fun i => z*f i)::v)) cs =
      z*wedge x (evaluate (u++f::v)) cs
    have he : evaluate (u++(fun i => z*f i)::v) =
        (fun ys => z*evaluate (u++f::v) ys) := funext ih
    rw [he,wedge_scale_fun]

/-- Move the first of the two equal rows across the intervening rows. -/
theorem evaluate_dup_head (x : I → F) (v w : List (I → F)) (cs : List I) :
    evaluate (x::(v++x::w)) cs=0 := by
  induction v generalizing cs with
  | nil => exact wedge_square x (evaluate w) cs
  | cons y v ih =>
    change wedge x (wedge y (evaluate (v++x::w))) cs=0
    rw [wedge_swap]
    have he : wedge x (evaluate (v++x::w)) = (fun _ => (0:F)) := funext ih
    rw [he,wedge_zero_fun]
    grind

theorem evaluate_dup (u : List (I → F)) (x : I → F) (v w : List (I → F)) (cs : List I) :
    evaluate (u++x::v++x::w) cs=0 := by
  induction u generalizing cs with
  | nil => exact evaluate_dup_head x v w cs
  | cons y u ih =>
    change wedge y (evaluate (u++x::v++x::w)) cs=0
    have he : evaluate (u++x::v++x::w) = (fun _ => (0:F)) := funext ih
    rw [he,wedge_zero_fun]

/-- Standard coordinate row. -/
def basis [DecidableEq I] (i : I) (j : I) : F := if i=j then 1 else 0

/-- The value on the identity rows for any ordered list of distinct columns. -/
theorem evaluate_identity [DecidableEq I] (cs : List I) (hd : cs.Nodup) :
    evaluate (cs.map (basis (F:=F))) cs=(1:F) := by
  induction cs with
  | nil => rfl
  | cons c cs ih =>
    have hn := List.nodup_cons.mp hd
    change wedge (basis c) (evaluate (cs.map (basis (F:=F)))) (c::cs)=1
    rw [wedge]
    have hz : wedge (basis c) (fun xs => evaluate (cs.map (basis (F:=F))) (c::xs)) cs=0 := by
      apply wedge_zero_on
      intro d hd
      have he : c≠d := by
        intro he
        subst d
        exact hn.1 hd
      simp [basis,he]
    rw [hz,ih hn.2]
    simp only [basis,ite_true]; grind

/-- Determinant functional of arbitrary lists of rows on the n columns. -/
def D {n : Nat} (rows : List (Fin n → F)) : F := evaluate rows (List.finRange n)

theorem D_identity (n : Nat) :
    D ((List.finRange n).map (fun i j => if i=j then (1:F) else 0))=1 :=
  evaluate_identity (List.finRange n) (List.nodup_finRange n)

theorem D_duplicate {n : Nat} (u v w : List (Fin n → F)) (x : Fin n → F) :
    D (u++x::v++x::w)=0 := evaluate_dup u x v w (List.finRange n)

theorem D_add {n : Nat} (u v : List (Fin n → F)) (f g : Fin n → F) :
    D (u++(fun i => f i+g i)::v)=D (u++f::v)+D (u++g::v) :=
  evaluate_add u v f g (List.finRange n)

theorem D_scale {n : Nat} (u v : List (Fin n → F)) (f : Fin n → F) (z : F) :
    D (u++(fun i => z*f i)::v)=z*D (u++f::v) :=
  evaluate_scale u v f z (List.finRange n)

end Exterior
#print axioms Exterior.wedge_add_row
#print axioms Exterior.wedge_scale_row
#print axioms Exterior.wedge_add_fun
#print axioms Exterior.wedge_scale_fun
#print axioms Exterior.wedge_sub_fun
#print axioms Exterior.wedge_zero_fun
#print axioms Exterior.wedge_zero_on
#print axioms Exterior.wedge_square
#print axioms Exterior.wedge_swap
#print axioms Exterior.evaluate_add
#print axioms Exterior.evaluate_scale
#print axioms Exterior.evaluate_dup_head
#print axioms Exterior.evaluate_dup
#print axioms Exterior.evaluate_identity
#print axioms Exterior.D_identity
#print axioms Exterior.D_duplicate
#print axioms Exterior.D_add
#print axioms Exterior.D_scale


/-! Multilinear extension from independent rank-one row factors.
The coefficient list is fixed by the coordinate ranges, not chosen from L.
All proofs use only field laws and finite sums, without an infinitude input. -/
namespace RowExtension
open Lean.Grind
variable {F : Type} [Field F]

abbrev Factors (F : Type) (k n : Nat) := Fin k → Fin n → F
abbrev Index (k n : Nat) := Fin k → Fin n
abbrev Row (F : Type) (n : Nat) := Fin n → F

def pureRow {n k : Nat} (u : Factors F k n) (x : Index k n) : F :=
  ((List.finRange k).map (fun j => u j (x j))).prod

def unitVec {n : Nat} (i : Fin n) : Row F n := fun j => if j=i then 1 else 0

def basisFactors {n k : Nat} (x : Index k n) : Factors F k n := fun j => unitVec (x j)

def consIndex {n k : Nat} (i : Fin n) (x : Index k n) : Index (k+1) n :=
  Fin.cases i x

def indices : (k n : Nat) → List (Index k n)
  | 0, _ => [fun j => Fin.elim0 j]
  | k+1, n => (List.finRange n).flatMap (fun i => (indices k n).map (consIndex i))

def consFactors {k n : Nat} (v : Row F n) (u : Factors F k n) : Factors F (k+1) n :=
  Fin.cases v u

def tailFactors {k n : Nat} (u : Factors F (k+1) n) : Factors F k n :=
  fun i => u i.succ

def replace {k n : Nat} (u : Factors F k n) (j : Fin k) (v : Row F n) : Factors F k n :=
  fun i => if i=j then v else u i

def rowAdd {n : Nat} (v w : Row F n) : Row F n :=
  fun i => v i + w i

def rowScale {n : Nat} (c : F) (v : Row F n) : Row F n :=
  fun i => c*v i

def Linear {n : Nat} (l : Row F n → F) : Prop :=
  (∀ v w, l (rowAdd v w) = l v + l w) ∧
  (∀ c v, l (rowScale c v) = c * l v)

def ML {n k : Nat} (L : Factors F k n → F) : Prop :=
  ∀ (u : Factors F k n) (j : Fin k), Linear (fun v => L (replace u j v))

omit [Field F] in
theorem cons_tail {k n : Nat} (u : Factors F (k+1) n) :
    consFactors (u 0) (tailFactors u) = u := by
  funext j
  exact Fin.cases rfl (fun _ => rfl) j

omit [Field F] in
theorem replace_head {k n : Nat} (v w : Row F n) (u : Factors F k n) :
    replace (consFactors v u) 0 w = consFactors w u := by
  funext j
  refine Fin.cases ?_ (fun i => ?_) j
  · simp [replace,consFactors]
  · simp [replace,consFactors,Fin.succ_ne_zero]

omit [Field F] in
theorem replace_tail {k n : Nat} (v w : Row F n) (u : Factors F k n) (j : Fin k) :
    replace (consFactors v u) j.succ w = consFactors v (replace u j w) := by
  funext i
  refine Fin.cases ?_ (fun l => ?_) i
  · simp [replace,consFactors,Ne.symm (Fin.succ_ne_zero j)]
  · simp [replace,consFactors]

theorem head_linear {k n : Nat} (L : Factors F (k+1) n → F) (h : ML L)
    (u : Factors F k n) : Linear (fun v => L (consFactors v u)) := by
  have hl := h (consFactors (fun _ => 0) u) 0
  rcases hl with ⟨ha,hs⟩
  constructor
  · intro v w
    simpa only [replace_head] using ha v w
  · intro c v
    simpa only [replace_head] using hs c v

theorem tail_ML {k n : Nat} (L : Factors F (k+1) n → F) (h : ML L)
    (v : Row F n) : ML (fun u => L (consFactors v u)) := by
  intro u j
  rcases h (consFactors v u) j.succ with ⟨ha,hs⟩
  constructor
  · intro a b
    simpa only [replace_tail] using ha a b
  · intro c a
    simpa only [replace_tail] using hs c a

def rowSum {n : Nat} : List (Row F n) → Row F n
  | [] => fun _ => 0
  | v::vs => rowAdd v (rowSum vs)

theorem rowSum_eval {n : Nat} (vs : List (Row F n)) (i : Fin n) :
    rowSum vs i = (vs.map (fun v => v i)).sum := by
  induction vs with
  | nil => rfl
  | cons v vs ih =>
    change v i + rowSum vs i = v i + (vs.map (fun v => v i)).sum
    rw [ih]

theorem linear_zero {n : Nat} (l : Row F n → F) (h : Linear l) :
    l (fun _ => 0) = 0 := by
  have he : rowScale (0:F) (fun _ : Fin n => (0:F)) = fun _ => 0 := by
    funext i
    exact Semiring.zero_mul _
  have hh := h.2 (0:F) (fun _ => 0)
  rw [he,Semiring.zero_mul] at hh
  exact hh

theorem linear_sum {n : Nat} (l : Row F n → F) (h : Linear l) (vs : List (Row F n)) :
    l (rowSum vs) = (vs.map l).sum := by
  induction vs with
  | nil => exact linear_zero l h
  | cons v vs ih =>
    change l (rowAdd v (rowSum vs)) = l v + (vs.map l).sum
    rw [h.1,ih]

theorem sum_select_absent {n : Nat} (xs : List (Fin n)) (i : Fin n)
    (h : i ∉ xs) (v : Row F n) :
    (xs.map (fun j => if i=j then v j else 0)).sum=0 := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    have he : i≠x := by intro hh; exact h (by simp [hh])
    have ht : i∉xs := fun hh => h (List.mem_cons_of_mem _ hh)
    simp only [List.map_cons,List.sum_cons,he,ite_false,ih ht]
    grind

theorem sum_select {n : Nat} (xs : List (Fin n)) (nd : xs.Nodup)
    (i : Fin n) (h : i ∈ xs) (v : Row F n) :
    (xs.map (fun j => if i=j then v j else 0)).sum=v i := by
  induction xs with
  | nil => simp at h
  | cons x xs ih =>
    have hd := List.nodup_cons.mp nd
    by_cases he : i=x
    · subst x
      simp only [List.map_cons,List.sum_cons,ite_true]
      rw [sum_select_absent xs i hd.1 v,
        Semiring.add_zero]
    · have ht : i∈xs := (List.mem_cons.mp h).resolve_left he
      simp only [List.map_cons,List.sum_cons,he,ite_false,ih hd.2 ht]
      grind

theorem basis_expansion {n : Nat} (v : Row F n) :
    rowSum ((List.finRange n).map (fun i => rowScale (v i) (unitVec i))) = v := by
  funext j
  rw [rowSum_eval,List.map_map]
  have he : (List.finRange n).map ((fun u => u j) ∘
      (fun i => rowScale (v i) (unitVec i))) =
      (List.finRange n).map (fun i => if j=i then v i else 0) := by
    apply List.map_congr_left
    intro i _
    simp only [Function.comp_apply,rowScale,unitVec]
    split <;> simp [Semiring.mul_one,Semiring.mul_zero]
  rw [he]
  exact sum_select _ (List.nodup_finRange n) j (List.mem_finRange j) v

theorem linear_basis {n : Nat} (l : Row F n → F) (h : Linear l) (v : Row F n) :
    l v = ((List.finRange n).map (fun i => v i * l (unitVec i))).sum := by
  rw [←basis_expansion v,linear_sum l h,List.map_map]
  apply congrArg List.sum
  apply List.map_congr_left
  intro i _
  -- rewrite the original vector, not its scalar entries
  simp only [basis_expansion,Function.comp_apply,h.2]

theorem pureRow_cons {k n : Nat} (v : Row F n) (u : Factors F k n)
    (i : Fin n) (x : Index k n) :
    pureRow (consFactors v u) (consIndex i x) = v i * pureRow u x := by
  simp [pureRow,List.finRange_succ,consFactors,consIndex,List.map_map,Function.comp_def]

theorem basis_cons {k n : Nat} (i : Fin n) (x : Index k n) :
    basisFactors (F:=F) (consIndex i x) = consFactors (unitVec i) (basisFactors x) := by
  funext j
  exact Fin.cases rfl (fun _ => rfl) j

/-- Every assignment of coordinate indices occurs in the fixed list. -/
theorem indices_mem {k n : Nat} (x : Index k n) : x ∈ indices k n := by
  induction k with
  | zero =>
    have he : x = (fun j : Fin 0 => Fin.elim0 j) := by
      funext j
      exact Fin.elim0 j
    simp [indices,he]
  | succ k ih =>
    have he : consIndex (x 0) (fun j => x j.succ) = x := by
      funext j
      exact Fin.cases rfl (fun _ => rfl) j
    rw [←he]
    exact List.mem_flatMap.mpr ⟨x 0,List.mem_finRange _,List.mem_map.mpr
      ⟨fun j => x j.succ,ih _,rfl⟩⟩

theorem consIndex_inj {k n : Nat} (i j : Fin n) (x y : Index k n)
    (h : consIndex i x = consIndex j y) : i=j ∧ x=y := by
  refine ⟨congrFun h 0,?_⟩
  funext l
  exact congrFun h l.succ

/-- The coordinate enumeration actually has no repetitions. -/
theorem indices_nodup (k n : Nat) : (indices k n).Nodup := by
  induction k with
  | zero => simp [indices]
  | succ k ih =>
    rw [indices,List.nodup_iff_pairwise_ne,List.pairwise_flatMap]
    constructor
    · intro i _
      exact List.Pairwise.map (consIndex i)
        (fun x y hxy he => hxy (consIndex_inj i i x y he).2) ih
    · apply (List.nodup_finRange n).imp
      intro i j hij x hx y hy he
      obtain ⟨u,_,rfl⟩ := List.mem_map.mp hx
      obtain ⟨v,_,rfl⟩ := List.mem_map.mp hy
      exact hij (consIndex_inj i j u v he).1

def coeffs {k n : Nat} (L : Factors F k n → F) : List (Index k n × F) :=
    (indices k n).map (fun x => (x,L (basisFactors x)))

theorem sum_append_field (xs ys : List F) : (xs++ys).sum=xs.sum+ys.sum := by
  induction xs with
  | nil => simp only [List.nil_append,List.sum_nil]; grind
  | cons x xs ih =>
    simp only [List.cons_append,List.sum_cons,ih]
    grind

theorem sum_flatmap_field {A : Type} (xs : List A) (f : A → List F) :
    (xs.flatMap f).sum = (xs.map (fun x => (f x).sum)).sum := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.flatMap_cons,List.map_cons,List.sum_cons,sum_append_field,ih]

theorem scale_sum (c : F) (xs : List F) :
    (xs.map (fun x => c*x)).sum=c*xs.sum := by
  induction xs with
  | nil => simp only [List.map_nil,List.sum_nil,Semiring.mul_zero]
  | cons x xs ih =>
    simp only [List.map_cons,List.sum_cons,ih,Semiring.left_distrib]

/-- Expansion over the fixed list of all coordinate choices. -/
theorem extend_index {k n : Nat} (L : Factors F k n → F) (h : ML L)
    (u : Factors F k n) :
    ((indices k n).map (fun x => L (basisFactors x) * pureRow u x)).sum = L u := by
  induction k with
  | zero =>
    have he : basisFactors (F:=F) (fun j : Fin 0 => Fin.elim0 j : Index 0 n) = u := by
      funext j
      exact Fin.elim0 j
    simp [indices,pureRow,he,Semiring.mul_one,Semiring.add_zero]
  | succ k ih =>
    let v := u 0
    let tail := tailFactors u
    have hu : consFactors v tail=u := cons_tail u
    rw [←hu]
    -- Expand the fixed index list into first coordinate and remaining index.
    rw [indices,List.map_flatMap,sum_flatmap_field]
    simp only [List.map_map,Function.comp_def,basis_cons,pureRow_cons]
    have hmap :
        (List.finRange n).map (fun i =>
          ((indices k n).map (fun x => L (consFactors (unitVec i) (basisFactors x)) *
            (v i * pureRow tail x))).sum) =
        (List.finRange n).map (fun i => v i * L (consFactors (unitVec i) tail)) := by
      apply List.map_congr_left
      intro i _
      have he : ((indices k n).map (fun x => L (consFactors (unitVec i) (basisFactors x)) *
          (v i * pureRow tail x))) =
        ((indices k n).map (fun x =>
          L (consFactors (unitVec i) (basisFactors x)) * pureRow tail x)).map
          (fun z => v i * z) := by
        rw [List.map_map]
        apply List.map_congr_left
        intro x _
        simp only [Function.comp_apply]
        grind
      rw [he,scale_sum,ih (fun u' => L (consFactors (unitVec i) u'))
        (tail_ML L h (unitVec i)) tail]
    rw [hmap]
    exact (linear_basis (fun v' => L (consFactors v' tail)) (head_linear L h tail) v).symm

/-- Canonical coefficients are L evaluated on the Kronecker basis. -/
theorem extend_coeffs {k n : Nat} (L : Factors F k n → F) (h : ML L)
    (u : Factors F k n) :
    ((coeffs L).map (fun p => p.2 * pureRow u p.1)).sum = L u := by
  unfold coeffs
  rw [List.map_map]
  exact extend_index L h u

theorem extend {k n : Nat} (L : Factors F k n → F) (h : ML L) :
    ∃ cs : List (Index k n × F), ∀ u, (cs.map (fun p => p.2 * pureRow u p.1)).sum = L u :=
  ⟨coeffs L,extend_coeffs L h⟩

#print axioms RowExtension.head_linear
#print axioms RowExtension.tail_ML
#print axioms RowExtension.basis_expansion
#print axioms RowExtension.linear_basis
#print axioms RowExtension.pureRow_cons
#print axioms RowExtension.indices_mem
#print axioms RowExtension.indices_nodup
#print axioms RowExtension.extend_index
#print axioms RowExtension.extend_coeffs
#print axioms RowExtension.extend

end RowExtension


/-!
# Scalar-source collision at nonzero Cayley terms

The finite counting core: an ordered product with total radical word
length at most k-a must use at least a scalar (empty-word) slots.
If n chosen row terms use m source components, and n*a > k*m,
two distinct rows must select the same component's scalar basis
column in the same slot. This is the repeated-column witness used
by determinant/Cayley grouping. The determinant expansion and the
translation from a particular tensor algebra remain external.
-/
namespace ScalarCollision

-- Empty words contribute one scalar incidence; a nonempty word
-- contributes at least one unit of radical length.
theorem length_le_empty_add_wordlength (xs : List α) (f : α → List Nat) :
    xs.length ≤ (xs.filter (fun x => decide (f x = []))).length +
      (xs.map (fun x => (f x).length)).sum := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    by_cases hx : f x = []
    · simp [hx]
      omega
    · have hp : 0 < (f x).length := List.length_pos_iff.mpr hx
      simp [hx]
      omega

def emptySlots (w : Fin k → List Nat) : List (Fin k) :=
  (List.finRange k).filter (fun j => decide (w j = []))

theorem emptySlots_mem (w : Fin k → List Nat) (j : Fin k) :
    j ∈ emptySlots w ↔ w j = [] := by
  simp [emptySlots,List.mem_finRange]

theorem emptySlots_nodup (w : Fin k → List Nat) : (emptySlots w).Nodup :=
  List.Nodup.sublist List.filter_sublist (List.nodup_finRange k)

theorem enough_empty_slots (w : Fin k → List Nat) (a : Nat)
    (ha : a ≤ k) (hlen : ((List.finRange k).map (fun j => (w j).length)).sum ≤ k-a) :
    a ≤ (emptySlots w).length := by
  have h := length_le_empty_add_wordlength (List.finRange k) w
  change (List.finRange k).length ≤ (emptySlots w).length +
    ((List.finRange k).map (fun j => (w j).length)).sum at h
  rw [List.length_finRange] at h
  omega

-- For every row h, record each empty-letter slot together with its
-- source component. Distinct row incidence lists are not assumed
-- disjoint; the proof below derives disjointness from no collision.
def rowHits (c : Fin n → Fin m) (w : Fin n → Fin k → List Nat)
    (h : Fin n) : List (Fin k × Fin m) :=
  (emptySlots (w h)).map (fun j => (j,c h))

def hits (c : Fin n → Fin m) (w : Fin n → Fin k → List Nat) :
    List (Fin k × Fin m) :=
  (List.finRange n).flatMap (rowHits c w)

def universePairs (k m : Nat) : List (Fin k × Fin m) :=
  (List.finRange k).flatMap (fun j => (List.finRange m).map (fun d => (j,d)))

theorem sum_map_ge (xs : List α) (f : α → Nat) (a : Nat)
    (h : ∀ x∈xs,a≤f x) : xs.length*a ≤ (xs.map f).sum := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    have hhead := h x (by simp)
    have htail := ih (fun y hy => h y (by simp [hy]))
    simp only [List.length_cons,List.map_cons,List.sum_cons,Nat.succ_mul]
    omega

theorem sum_const (xs : List α) (a : Nat) :
    (xs.map (fun _ => a)).sum = xs.length*a := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    simp only [List.map_cons,List.sum_cons,List.length_cons,Nat.succ_mul,ih]
    omega

theorem hits_lower (c : Fin n → Fin m) (w : Fin n → Fin k → List Nat) (a : Nat)
    (h : ∀ i : Fin n, a ≤ (emptySlots (w i)).length) :
    n*a ≤ (hits c w).length := by
  unfold hits
  rw [List.length_flatMap]
  have hl := sum_map_ge (List.finRange n) (fun i => (rowHits c w i).length) a
    (fun i _ => by simpa [rowHits] using h i)
  rwa [List.length_finRange] at hl

theorem universe_length (k m : Nat) : (universePairs k m).length = k*m := by
  unfold universePairs
  rw [List.length_flatMap]
  simp only [List.length_map,List.length_finRange,sum_const]

theorem universe_mem (k m : Nat) (p : Fin k × Fin m) :
    p ∈ universePairs k m := by
  unfold universePairs
  refine List.mem_flatMap.mpr ⟨p.1,List.mem_finRange p.1,?_⟩
  refine List.mem_map.mpr ⟨p.2,List.mem_finRange p.2,?_⟩
  exact Prod.eta p

theorem rowHits_nodup (c : Fin n → Fin m) (w : Fin n → Fin k → List Nat)
    (h : Fin n) : (rowHits c w h).Nodup := by
  unfold rowHits
  exact List.Pairwise.map (fun j => (j,c h))
    (fun x y hne he => hne (congrArg Prod.fst he)) (emptySlots_nodup (w h))

def HasCollision (c : Fin n → Fin m) (w : Fin n → Fin k → List Nat) : Prop :=
  ∃ (j : Fin k) (h g : Fin n), h ≠ g ∧ c h = c g ∧ w h j = [] ∧ w g j = []

theorem hits_nodup_of_no_collision
    (c : Fin n → Fin m) (w : Fin n → Fin k → List Nat)
    (hn : ¬ HasCollision c w) : (hits c w).Nodup := by
  rw [hits,List.nodup_iff_pairwise_ne,List.pairwise_flatMap]
  constructor
  · intro h _
    exact rowHits_nodup c w h
  · apply (List.nodup_finRange n).imp
    intro h g hne p hp q hq he
    obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hp
    obtain ⟨l,hl,rfl⟩ := List.mem_map.mp hq
    have hjl : j=l := congrArg Prod.fst he
    have hcg : c h=c g := congrArg Prod.snd he
    subst l
    exact hn ⟨j,h,g,hne,hcg,(emptySlots_mem (w h) j).mp hj,
      (emptySlots_mem (w g) j).mp hl⟩

-- The capacity form can also be applied directly to an arbitrary
-- collision-free chosen tuple, without assuming an excess.
theorem capacity_of_no_collision
    (c : Fin n → Fin m) (w : Fin n → Fin k → List Nat) (a : Nat)
    (hrows : ∀ h : Fin n, a ≤ (emptySlots (w h)).length)
    (hn : ¬ HasCollision c w) : n*a ≤ k*m := by
  have nd := hits_nodup_of_no_collision c w hn
  have hs : hits c w ⊆ universePairs k m := fun p _ => universe_mem k m p
  have upper := List.Nodup.length_le_of_subset nd hs
  rw [universe_length] at upper
  exact Nat.le_trans (hits_lower c w a hrows) upper

/-- A purely finite pigeonhole bound for these actual scalar incidences. -/
theorem collision_of_excess_empty
    (c : Fin n → Fin m) (w : Fin n → Fin k → List Nat) (a : Nat)
    (hrows : ∀ h : Fin n, a ≤ (emptySlots (w h)).length)
    (hexcess : k*m<n*a) : HasCollision c w := by
  apply Classical.byContradiction
  intro hn
  have hcap := capacity_of_no_collision c w a hrows hn
  omega

/-- For each chosen tensor row term the actual ordered source-word
length is at most k-a. The over-capacity assumption forces a repeated
scalar-source column in one slot, across two distinct output rows. -/
theorem scalar_collision (n k m a : Nat) (c : Fin n → Fin m)
    (w : Fin n → Fin k → List Nat) (ha : a≤k) (hexcess : k*m<n*a)
    (hbudget : ∀ h : Fin n,
      ((List.finRange k).map (fun j => (w h j).length)).sum ≤ k-a) :
    ∃ (j : Fin k) (h g : Fin n), h≠g ∧ c h=c g ∧ w h j=[] ∧ w g j=[] := by
  exact collision_of_excess_empty c w a
    (fun h => enough_empty_slots (w h) a ha (hbudget h)) hexcess

-- The selected source basis column really is the pair
-- (source component, word); the collision is equality of these columns.
theorem actual_scalar_column_collision (n k m a : Nat) (c : Fin n → Fin m)
    (w : Fin n → Fin k → List Nat) (ha : a≤k) (hexcess : k*m<n*a)
    (hbudget : ∀ h : Fin n,
      ((List.finRange k).map (fun j => (w h j).length)).sum ≤ k-a) :
    ∃ (j : Fin k) (h g : Fin n), h≠g ∧
      (c h,w h j)=(c g,w g j) ∧ w h j=[] := by
  obtain ⟨j,h,g,hne,hc,hh,hg⟩ := scalar_collision n k m a c w ha hexcess hbudget
  exact ⟨j,h,g,hne,Prod.ext hc (hh.trans hg.symm),hh⟩

#print axioms ScalarCollision.length_le_empty_add_wordlength
#print axioms ScalarCollision.enough_empty_slots
#print axioms ScalarCollision.hits_lower
#print axioms ScalarCollision.universe_length
#print axioms ScalarCollision.hits_nodup_of_no_collision
#print axioms ScalarCollision.capacity_of_no_collision
#print axioms ScalarCollision.collision_of_excess_empty
#print axioms ScalarCollision.scalar_collision
#print axioms ScalarCollision.actual_scalar_column_collision

end ScalarCollision


/-! The product of alternating input determinants is multilinear in the
factors of one decomposable output row. All row identities are derived from
Exterior.D rather than postulated. -/
namespace Cayley
open RowExtension Lean.Grind
variable {F : Type} [Field F] {k n : Nat}

def K (us : List (Factors F k n)) : F :=
  ((List.finRange k).map (fun j => Exterior.D (us.map (fun u => u j)))).prod

theorem prod_ones {I : Type} (xs : List I) : (xs.map (fun _ => (1:F))).prod=1 := by
  induction xs with
  | nil => rfl
  | cons x xs ih => rw [List.map_cons,List.prod_cons,ih,Semiring.mul_one]

theorem prod_zero_of_member (xs : List F) (h : (0:F)∈xs) : xs.prod=0 := by
  induction xs with
  | nil => simp at h
  | cons x xs ih =>
    rcases List.mem_cons.mp h with hx | hx
    · rw [← hx,List.prod_cons,Semiring.zero_mul]
    · rw [List.prod_cons,ih hx,Semiring.mul_zero]

/-- When a factor index occurs exactly once, addition in that coordinate
makes the whole product additive. -/
theorem prod_change_add {I : Type} [DecidableEq I] (xs : List I) (nd : xs.Nodup)
    (j : I) (hj : j∈xs) (f g h : I→F)
    (he : f j=g j+h j) (hout : ∀ i, i≠j → f i=g i ∧ f i=h i) :
    (xs.map f).prod=(xs.map g).prod+(xs.map h).prod := by
  induction xs with
  | nil => simp at hj
  | cons i xs ih =>
    have hn := List.nodup_cons.mp nd
    simp only [List.map_cons,List.prod_cons]
    by_cases hd : i=j
    · subst i
      have hfg : xs.map f=xs.map g := by
        apply List.map_congr_left
        intro i hi
        exact (hout i (fun he => hn.1 (he ▸ hi))).1
      have hfh : xs.map f=xs.map h := by
        apply List.map_congr_left
        intro i hi
        exact (hout i (fun he => hn.1 (he ▸ hi))).2
      rw [he,← hfg,← hfh]
      grind
    · have hj' : j∈xs := by
        rcases List.mem_cons.mp hj with hx | hx
        · exact False.elim (hd hx.symm)
        · exact hx
      rw [ih hn.2 hj',← (hout i hd).1,← (hout i hd).2]
      grind

/-- Scalar multiplication in that same single factor. -/
theorem prod_change_scale {I : Type} [DecidableEq I] (xs : List I) (nd : xs.Nodup)
    (j : I) (hj : j∈xs) (z : F) (f g : I→F)
    (he : f j=z*g j) (hout : ∀ i, i≠j → f i=g i) :
    (xs.map f).prod=z*(xs.map g).prod := by
  induction xs with
  | nil => simp at hj
  | cons i xs ih =>
    have hn := List.nodup_cons.mp nd
    simp only [List.map_cons,List.prod_cons]
    by_cases hd : i=j
    · subst i
      have hfg : xs.map f=xs.map g := by
        apply List.map_congr_left
        intro i hi
        exact hout i (fun he => hn.1 (he ▸ hi))
      rw [he,hfg]
      grind
    · have hj' : j∈xs := by
        rcases List.mem_cons.mp hj with hx | hx
        · exact False.elim (hd hx.symm)
        · exact hx
      rw [ih hn.2 hj',hout i hd]
      grind

/-- A decomposable row entry contributes one row in each input determinant. -/
theorem K_ml (pre post : List (Factors F k n)) :
    ML (fun u => K (pre ++ u :: post)) := by
  intro u j
  constructor
  · intro v w
    unfold K
    apply prod_change_add _ (List.nodup_finRange k) j (List.mem_finRange j)
    · simp only [List.map_append,List.map_cons,replace,ite_true]
      exact Exterior.D_add (pre.map (fun u => u j)) (post.map (fun u => u j)) v w
    · intro i hi
      simp [List.map_append,replace,hi]
  · intro z v
    unfold K
    apply prod_change_scale _ (List.nodup_finRange k) j (List.mem_finRange j)
    · simp only [List.map_append,List.map_cons,replace,ite_true]
      exact Exterior.D_scale (pre.map (fun u => u j)) (post.map (fun u => u j)) v z
    · intro i hi
      simp [List.map_append,replace,hi]

/-- On the common diagonal each determinant is the identity determinant. -/
theorem K_diag (n k : Nat) :
    K ((List.finRange n).map (fun h => fun (_ : Fin k) (i : Fin n) => if h=i then (1:F) else 0))=1 := by
  unfold K
  have he : ((List.finRange k).map (fun j => Exterior.D
      (((List.finRange n).map (fun h => fun (_ : Fin k) (i : Fin n) => if h=i then (1:F) else 0)).map (fun u => u j)))) =
      (List.finRange k).map (fun _ => (1:F)) := by
    apply List.map_congr_left
    intro j hj
    simp only [List.map_map,Function.comp_def]
    exact Exterior.D_identity n
  rw [he,prod_ones]

/-- Two distinct source positions with equal images produce two equal rows
at possibly separated positions in the mapped list. -/
theorem equal_images_decompose {I A : Type} (xs : List I) (f : I→A) (h g : I)
    (hne : h≠g) (hh : h∈xs) (hg : g∈xs) (he : f h=f g) :
    ∃ pre mid post : List A, xs.map f=pre++f h::mid++f h::post := by
  induction xs with
  | nil => simp at hh
  | cons x xs ih =>
    by_cases hx : x=h
    · subst x
      have ht : g∈xs := by
        rcases List.mem_cons.mp hg with hg'|hg'
        · exact False.elim (hne hg'.symm)
        · exact hg'
      obtain ⟨a,b,hab,_⟩ := List.eq_append_cons_of_mem ht
      refine ⟨[],a.map f,b.map f,?_⟩
      rw [hab]
      simp [he]
    · by_cases hy : x=g
      · subst x
        have ht : h∈xs := by
          rcases List.mem_cons.mp hh with hh'|hh'
          · exact False.elim (hne hh')
          · exact hh'
        obtain ⟨a,b,hab,_⟩ := List.eq_append_cons_of_mem ht
        refine ⟨[],a.map f,b.map f,?_⟩
        rw [hab]
        simp [he]
      · have hh' : h∈xs := by
          rcases List.mem_cons.mp hh with he'|he'
          · exact False.elim (hx he'.symm)
          · exact he'
        have hg' : g∈xs := by
          rcases List.mem_cons.mp hg with he'|he'
          · exact False.elim (hy he'.symm)
          · exact he'
        obtain ⟨pre,mid,post,he'⟩ := ih hh' hg'
        exact ⟨f x::pre,mid,post,by simp [he']⟩

/-- A repeated row in any input factor kills the entire determinant product. -/
theorem K_dup (u : Fin n → Factors F k n) (j : Fin k) (h g : Fin n)
    (hne : h≠g) (he : u h j=u g j) : K ((List.finRange n).map u)=0 := by
  unfold K
  apply prod_zero_of_member
  apply List.mem_map.mpr
  refine ⟨j,List.mem_finRange j,?_⟩
  simp only [List.map_map,Function.comp_def]
  obtain ⟨pre,mid,post,hd⟩ := equal_images_decompose (List.finRange n)
    (fun h => u h j) h g hne (List.mem_finRange h) (List.mem_finRange g) he
  rw [hd,Exterior.D_duplicate]

end Cayley
#print axioms Cayley.prod_ones
#print axioms Cayley.prod_zero_of_member
#print axioms Cayley.prod_change_add
#print axioms Cayley.prod_change_scale
#print axioms Cayley.K_ml
#print axioms Cayley.K_diag
#print axioms Cayley.equal_images_decompose
#print axioms Cayley.K_dup


namespace Cayley
open RowExtension Lean.Grind

variable {F : Type} [Field F]

-- Basic finite sums over the Std field interface.
private theorem wb_sum_append (xs ys : List F) : (xs++ys).sum=xs.sum+ys.sum := by
  induction xs with
  | nil => simp only [List.nil_append,List.sum_nil]; grind
  | cons a xs ih =>
    simp only [List.cons_append,List.sum_cons,ih,Semiring.add_assoc]

private theorem wb_sum_flatMap (xs : List α) (f : α → List β) (g : β → F) :
    ((xs.flatMap f).map g).sum = (xs.map (fun x => ((f x).map g).sum)).sum := by
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    simp only [List.flatMap_cons,List.map_append,wb_sum_append,List.map_cons,List.sum_cons,ih]

private theorem wb_sum_mul_left (a : F) (xs : List α) (f : α → F) :
    a*(xs.map f).sum = (xs.map (fun x=>a*f x)).sum := by
  induction xs with
  | nil => simp [Semiring.mul_zero]
  | cons b xs ih =>
    simp only [List.map_cons,List.sum_cons,Semiring.left_distrib,ih]

private theorem wb_sum_zero (xs : List α) (f : α → F)
    (h : ∀ x∈xs, f x=0) : (xs.map f).sum=0 := by
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    rw [List.map_cons,List.sum_cons,h a (by simp),ih (fun x hx=>h x (by simp [hx])),Semiring.add_zero]

-- Each term's coefficient is the terminal output-coordinate sum
-- computed from its actual truncated ordered product.
def rowTerms (W : List (List Nat)) (r : Nat) (out : List Nat → F) :
    (k : Nat) → Option (List Nat) → List ((Fin k → List Nat) × F)
  | 0, acc => [(fun j => Fin.elim0 j, FullMap.contract W r out [] acc)]
  | k+1, acc => W.flatMap (fun w =>
      (rowTerms W r out k (Stretch.wordMul r acc (some w))).map
        (fun p => (Fin.cases w p.1,p.2)))

def rowLength {k : Nat} (u : Fin k → List Nat) : Nat :=
  ((List.finRange k).map (fun j => (u j).length)).sum

theorem rowLength_cons (w : List Nat) (u : Fin k → List Nat) :
    rowLength (Fin.cases w u) = w.length+rowLength u := by
  simp [rowLength,List.finRange_succ,List.map_map,Function.comp_def]

theorem rowTerms_none (W : List (List Nat)) (r : Nat) (out : List Nat → F)
    (k : Nat) (p : (Fin k → List Nat) × F)
    (hp : p ∈ rowTerms W r out k none) : p.2=0 := by
  induction k with
  | zero =>
    simp only [rowTerms,List.mem_singleton] at hp
    subst p
    simp only [FullMap.contract]
    apply wb_sum_zero
    intro x _
    simp [Semiring.mul_zero]
  | succ k ih =>
    simp only [rowTerms,List.mem_flatMap,List.mem_map] at hp
    obtain ⟨w,_,v,hv,rfl⟩ := hp
    have hv' : v ∈ rowTerms W r out k none := by
      simpa only [Stretch.wordMul_none_left] using hv
    exact ih v hv'

/-- Any term of nonzero coefficient has a word budget after including
the current accumulator. This holds for arbitrary lists W (even with
repetition or emptiness); overflow is absorbed by the zero state. -/
theorem rowTerms_budget (W : List (List Nat)) (r : Nat) (out : List Nat → F)
    (k : Nat) (acc : List Nat) (hacc : acc.length≤r)
    (p : (Fin k→List Nat) × F) (hp : p∈rowTerms W r out k (some acc))
    (hn : p.2≠0) : acc.length + rowLength p.1 ≤ r := by
  induction k generalizing acc with
  | zero =>
    simpa [rowLength] using hacc
  | succ k ih =>
    simp only [rowTerms,List.mem_flatMap,List.mem_map] at hp
    obtain ⟨w,_,v,hv,he⟩ := hp
    subst p
    rw [rowLength_cons]
    by_cases h : acc.length+w.length≤r
    · have hv' : v ∈ rowTerms W r out k (some (acc++w)) := by
        simpa [Stretch.wordMul,h] using hv
      have hb := ih (acc++w) (by simpa using h) v hv' hn
      simp only [List.length_append] at hb
      omega
    · have hv' : v ∈ rowTerms W r out k none := by
        simpa [Stretch.wordMul,h] using hv
      exact False.elim (hn (rowTerms_none W r out k v hv'))

-- Expand the actual multilinear ordered product contraction.
theorem rowTerms_expand (W : List (List Nat)) (r : Nat) (out : List Nat → F)
    (k : Nat) (rows : Fin k → List Nat → F) (acc : Option (List Nat)) :
    FullMap.contract W r out ((List.finRange k).map rows) acc =
      ((rowTerms W r out k acc).map
        (fun p => p.2*((List.finRange k).map (fun j => rows j (p.1 j))).prod)).sum := by
  induction k generalizing acc with
  | zero =>
    simp [rowTerms,Semiring.mul_one,Semiring.add_zero]
  | succ k ih =>
    simp only [List.finRange_succ,List.map_cons,List.map_map,Function.comp_def,FullMap.contract,
      rowTerms,wb_sum_flatMap]
    congr 1
    apply List.map_congr_left
    intro w hw
    rw [ih (fun j => rows j.succ) (Stretch.wordMul r acc (some w)),wb_sum_mul_left]
    congr 1
    apply List.map_congr_left
    intro p hp
    simp only [Fin.cases_zero,Fin.cases_succ,List.prod_cons]
    grind

-- Filtering only zero contributions does not change the sum.
private theorem wb_filter_zero (xs : List α) (pred : α → Bool) (f : α → F)
    (h : ∀ p∈xs,pred p=false → f p=0) :
    ((xs.filter pred).map f).sum=(xs.map f).sum := by
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    have ht : ∀ p∈xs,pred p=false → f p=0 := fun p hp => h p (by simp [hp])
    by_cases he : pred a=true
    · simp [he,ih ht]
    · have hf : pred a=false := Bool.eq_false_of_ne_true he
      simp [hf,ih ht,h a (by simp) hf]
      grind

def boundedTerms (W : List (List Nat)) (r : Nat) (out : List Nat → F) (k : Nat) :
    List ((Fin k → List Nat) × F) :=
  (rowTerms W r out k (some [])).filter (fun p=>decide (rowLength p.1 ≤ r))

theorem boundedTerms_budget (W : List (List Nat)) (r : Nat) (out : List Nat → F)
    (k : Nat) (p : (Fin k→List Nat) × F)
    (hp : p∈boundedTerms W r out k) : rowLength p.1≤r := by
  exact of_decide_eq_true (List.mem_filter.mp hp).2

theorem boundedTerms_expand (W : List (List Nat)) (r : Nat) (out : List Nat → F)
    (k : Nat) (rows : Fin k → List Nat → F) :
    FullMap.contract W r out ((List.finRange k).map rows) (some []) =
      ((boundedTerms W r out k).map
        (fun p=>p.2*((List.finRange k).map (fun j=>rows j (p.1 j))).prod)).sum := by
  rw [rowTerms_expand]
  unfold boundedTerms
  symm
  apply wb_filter_zero
  intro p hp hf
  have hz : p.2=0 := by
    apply Classical.byContradiction
    intro hn
    have hb := rowTerms_budget W r out k [] (by simp) p hp hn
    have hlen : rowLength p.1≤r := by simpa using hb
    simp [hlen] at hf
  rw [hz,Semiring.zero_mul]

-- Actual ordered direct-sum tensor coordinate over all source components.
def actualFlat {n k m : Nat} (W : List (List Nat)) (r : Nat)
    (cols : Fin k → Fin m → List Nat → Fin n → F)
    (out : Fin n → Fin m → List Nat → F) (h : Fin n) (x : Index k n) : F :=
  ((List.finRange m).map (fun c =>
    FullMap.contract W r (out h c)
      ((List.finRange k).map (fun j w => cols j c w (x j))) (some []))).sum

/-- A fixed output row has a finite expansion into pure coordinate rows.
Each summand is labeled by one actual source component and an ordered
tuple of words with total length at most r. Coefficients are obtained
from the terminal output sum; no x-dependent choices occur. -/
theorem actualFlat_budget {n k m : Nat} (W : List (List Nat)) (r : Nat)
    (cols : Fin k → Fin m → List Nat → Fin n → F)
    (out : Fin n → Fin m → List Nat → F) (h : Fin n) :
    ∃ ts : List (Fin m × (Fin k → List Nat) × F),
      (∀ t∈ts, ((List.finRange k).map (fun j => (t.2.1 j).length)).sum ≤ r) ∧
      ∀ x : Index k n, actualFlat W r cols out h x =
        (ts.map (fun t => t.2.2*pureRow (fun j=>cols j t.1 (t.2.1 j)) x)).sum := by
  let ts := (List.finRange m).flatMap (fun c =>
    (boundedTerms W r (out h c) k).map (fun p => (c,p.1,p.2)))
  refine ⟨ts,?_,?_⟩
  · intro t ht
    obtain ⟨c,_,hc⟩ := List.mem_flatMap.mp ht
    obtain ⟨p,hp,rfl⟩ := List.mem_map.mp hc
    exact boundedTerms_budget W r (out h c) k p hp
  · intro x
    unfold actualFlat ts
    rw [wb_sum_flatMap]
    congr 1
    apply List.map_congr_left
    intro c hc
    rw [boundedTerms_expand W r (out h c) k (fun j w => cols j c w (x j))]
    simp only [List.map_map,pureRow]
    rfl

#print axioms Cayley.rowLength_cons
#print axioms Cayley.rowTerms_none
#print axioms Cayley.rowTerms_budget
#print axioms Cayley.rowTerms_expand
#print axioms Cayley.boundedTerms_budget
#print axioms Cayley.boundedTerms_expand
#print axioms Cayley.actualFlat_budget
end Cayley

namespace Cayley
open Lean.Grind RowExtension ClosureLine
variable {F : Type} [Field F] {k n m : Nat}

abbrev Point (k n : Nat) := Fin n × Index k n
abbrev Form (F : Type) (k n : Nat) := Expr F (Point k n)
abbrev Tensor (F : Type) (k n : Nat) := Point k n → F

def plusList {I : Type} : List (Expr F I) → Expr F I
  | [] => .const 0
  | x :: xs => .add x (plusList xs)

theorem plus_value {I J : Type} (ls : List J) (e : J → Expr F I) (y : I → F) :
    (plusList (ls.map e)).value y = (ls.map (fun j => (e j).value y)).sum := by
  induction ls with
  | nil => rfl
  | cons x xs ih => simp only [List.map_cons,plusList,Expr.value,List.sum_cons,ih]

/-- Extend a function on pure rows by expanding the remaining rows
in their tensor-product coordinate bases. -/
def polynomial (G : List (Factors F k n) → F) :
    List (Fin n) → List (Factors F k n) → Form F k n
  | [], pre => .const (G pre)
  | h::hs, pre => plusList ((indices k n).map (fun x =>
      .mul (polynomial G hs (pre ++ [basisFactors x])) (.var (h,x))))

theorem expand (G : List (Factors F k n) → F)
    (h : Fin n) (hs : List (Fin n)) (pre : List (Factors F k n)) (Y : Tensor F k n) :
    (polynomial G (h::hs) pre).value Y =
    ((indices k n).map (fun x => (polynomial G hs (pre ++ [basisFactors x])).value Y * Y (h,x))).sum := by
  rw [polynomial,plus_value]
  rfl

def AllLinear (G : List (Factors F k n) → F) : Prop :=
  ∀ pre post : List (Factors F k n), ML (fun u => G (pre ++ u :: post))

theorem linear_sum_right {I : Type} (is : List I) (A : I → Factors F k n → F)
    (f : I → F) (ha : ∀ i, ML (A i)) :
    ML (fun u => (is.map (fun i => A i u * f i)).sum) := by
  induction is with
  | nil =>
    intro u j
    constructor
    · intro v w; exact (Semiring.add_zero (0:F)).symm
    · intro z v; exact (Semiring.mul_zero z).symm
  | cons i is ih =>
    intro u j
    have hl := ha i u j
    have hr := ih u j
    simp only [Linear] at hl hr
    constructor
    · intro v w
      simp only [List.map_cons,List.sum_cons]
      rw [hl.1 v w,hr.1 v w]
      grind
    · intro z v
      simp only [List.map_cons,List.sum_cons]
      rw [hl.2 z v,hr.2 z v]
      grind

theorem polynomial_ml (G : List (Factors F k n) → F) (hg : AllLinear G)
    (Y : Tensor F k n) (hs : List (Fin n)) (pre post : List (Factors F k n)) :
    ML (fun u => (polynomial G hs (pre ++ u :: post)).value Y) := by
  induction hs generalizing post with
  | nil => exact hg pre post
  | cons h hs ih =>
    simp only [expand,List.append_assoc,List.cons_append]
    exact linear_sum_right (indices k n)
      (fun x u => (polynomial G hs (pre ++ u :: (post ++ [basisFactors x]))).value Y)
      (fun x => Y (h,x)) (fun x => ih _)

def ExtendsPure (F : Type) [Field F] (k n : Nat) : Prop :=
  ∀ (L : Factors F k n → F), ML L → ∀ u : Factors F k n,
    ((coeffs L).map (fun p => p.2 * pureRow u p.1)).sum = L u

theorem one_step (ext : ExtendsPure F k n) (G : List (Factors F k n) → F)
    (hg : AllLinear G) (Y : Tensor F k n) (hs : List (Fin n))
    (pre : List (Factors F k n)) (u : Factors F k n) :
    ((indices k n).map (fun x => (polynomial G hs (pre ++ [basisFactors x])).value Y *
      pureRow u x)).sum = (polynomial G hs (pre ++ [u])).value Y := by
  have t := ext _ (polynomial_ml G hg Y hs pre []) u
  simp only [coeffs,List.map_map,Function.comp_def] at t
  exact t

theorem eval_pure (ext : ExtendsPure F k n) (G : List (Factors F k n) → F)
    (hg : AllLinear G) (u : Fin n → Factors F k n)
    (hs : List (Fin n)) (pre : List (Factors F k n)) :
    (polynomial G hs pre).value (fun p => pureRow (u p.1) p.2) = G (pre ++ hs.map u) := by
  induction hs generalizing pre with
  | nil => simp only [List.map_nil,List.append_nil,polynomial,Expr.value]
  | cons h hs ih =>
    rw [expand,one_step ext G hg _ _ _ (u h),ih,List.append_assoc]
    rfl

theorem finite_add {I : Type} (xs : List I) (f g : I → F) :
    (xs.map (fun i => f i + g i)).sum = (xs.map f).sum + (xs.map g).sum := by
  induction xs with
  | nil => exact (Semiring.add_zero (0:F)).symm
  | cons i is ih =>
    simp only [List.map_cons,List.sum_cons,ih]
    grind

theorem finite_scale {I : Type} (xs : List I) (z : F) (f : I → F) :
    (xs.map (fun i => z * f i)).sum = z * (xs.map f).sum := by
  induction xs with
  | nil => exact (Semiring.mul_zero z).symm
  | cons i is ih =>
    simp only [List.map_cons,List.sum_cons,ih,Semiring.left_distrib]

/-- If every pure choice in one row is killed, so is the linear combination. -/
theorem annihilate {I J : Type} (xs : List I) (A : I → F) (ts : List J)
    (wt : J → F) (B : J → I → F)
    (kill : ∀ t ∈ ts, (xs.map (fun x => A x * B t x)).sum = 0) :
    (xs.map (fun x => A x * (ts.map (fun t => wt t * B t x)).sum)).sum = 0 := by
  induction ts with
  | nil =>
    simp only [List.map_nil,List.sum_nil,Semiring.mul_zero]
    clear kill
    induction xs with
    | nil => rfl
    | cons i is ih => simp only [List.map_cons,List.sum_cons,ih,Semiring.add_zero]
  | cons t ts ih =>
    have ht := kill t (by simp)
    have hs := ih (fun y hy => kill y (by simp [hy]))
    have e : ∀ x, A x * (wt t * B t x) = wt t * (A x * B t x) := by intro x; grind
    simp only [List.map_cons,List.sum_cons,Semiring.left_distrib,e]
    rw [finite_add,finite_scale,ht,hs,Semiring.mul_zero,Semiring.add_zero]

/-- Arbitrary finite row expansions inside one common set of pure terms.
Only choices of one such term per row have to be checked. -/
theorem eval_zero {J : Type} (ext : ExtendsPure F k n)
    (G : List (Factors F k n) → F) (hg : AllLinear G) (Y : Tensor F k n)
    (U : J → Factors F k n)
    (hy : ∀ h : Fin n, ∃ ts : List (J × F),
      ∀ x, Y (h,x) = (ts.map (fun p => p.2 * pureRow (U p.1) x)).sum)
    (hs : List (Fin n)) (pre : List (Factors F k n))
    (hz : ∀ ls : List J, ls.length = hs.length → G (pre ++ ls.map U) = 0) :
    (polynomial G hs pre).value Y = 0 := by
  induction hs generalizing pre with
  | nil =>
    have h := hz [] rfl
    simp only [List.map_nil,List.append_nil] at h
    exact h
  | cons h hs ih =>
    obtain ⟨ts,ht⟩ := hy h
    rw [expand]
    simp only [ht]
    apply annihilate _ _ ts Prod.snd (fun p => pureRow (U p.1))
    intro p _
    rw [one_step ext G hg]
    apply ih
    intro ls hl
    rw [List.append_assoc]
    exact hz (p.1::ls) (by simp [hl])

end Cayley

namespace Cayley
open Lean.Grind RowExtension ClosureLine
variable {F : Type} [Field F] {k n m a : Nat}

def separating (F : Type) [Field F] (k n : Nat) : Form F k n :=
  polynomial K (List.finRange n) []

def diagonal (p : Point k n) : F :=
  if ∀ j, p.1 = p.2 j then 1 else 0

theorem ext_ok : ExtendsPure F k n :=
  fun L h u => extend_coeffs L h u

theorem prod_test {I : Type} (ls : List I) (P : I → Prop) [DecidablePred P] :
    (ls.map (fun i => if P i then (1:F) else 0)).prod =
      (if ∀ i∈ls, P i then (1:F) else 0) := by
  classical
  induction ls with
  | nil => simp
  | cons i is ih =>
    by_cases h : P i
    · simp [h,ih,Semiring.one_mul]
    · simp [h,Semiring.zero_mul]

theorem separator_diagonal :
    (separating F k n).value diagonal = 1 := by
  let u : Fin n → Factors F k n := fun h _ i => if h=i then 1 else 0
  have eq : diagonal (F:=F) (k:=k) (n:=n) = (fun p => pureRow (u p.1) p.2) := by
    funext p
    unfold pureRow diagonal u
    rw [prod_test _ (fun j => p.1=p.2 j)]
    simp
  unfold separating
  rw [eq,eval_pure ext_ok K K_ml]
  exact K_diag n k

abbrev Columns (F : Type) (k n m : Nat) := Fin k → Fin m → List Nat → Fin n → F

def Budget (m k r : Nat) :=
  {t : Fin m × (Fin k → List Nat) //
    ((List.finRange k).map (fun j => (t.2 j).length)).sum ≤ r}

def factorsOf {r : Nat} (cols : Columns F k n m) (t : Budget m k r) :
    Factors F k n := fun j => cols j t.val.1 (t.val.2 j)

theorem reindex {I : Type} (xs : List I) (hl : xs.length = n) :
    ∃ f : Fin n → I, xs = (List.finRange n).map f := by
  subst n
  refine ⟨xs.get,?_⟩
  apply List.ext_getElem
  · simp
  · intro i h h'
    simp [List.get_eq_getElem]

theorem killed (cols : Columns F k n m) (ha : a ≤ k) (hex : k*m < n*a)
    (ls : List (Budget m k (k-a))) (hl : ls.length = (List.finRange n).length) :
    K (ls.map (factorsOf cols)) = 0 := by
  obtain ⟨f,hf⟩ := reindex ls (n:=n) (by simpa using hl)
  obtain ⟨j,h,g,hne,hc,hh,hg⟩ := ScalarCollision.scalar_collision n k m a
    (fun i => (f i).val.1) (fun i => (f i).val.2) ha hex (fun i => (f i).property)
  rw [hf,List.map_map]
  apply K_dup _ j h g hne
  simp only [Function.comp_def,factorsOf]
  rw [hc,hh,hg]

/-- Even the enlarged family with arbitrary finite row-by-row lists of
budgeted word tuples and arbitrary coefficients obeys the obstruction.
Only the input matrix columns have to be shared across the rows. -/
def BudgetImage (m r : Nat) (Y : Tensor F k n) : Prop :=
  ∃ cols : Columns F k n m, ∀ h : Fin n, ∃ ts : List (Budget m k r × F),
    ∀ x, Y (h,x) = (ts.map (fun p => p.2 * pureRow (factorsOf cols p.1) x)).sum

theorem separator_zero (ha : a≤k) (hex : k*m<n*a) (Y : Tensor F k n)
    (hy : BudgetImage m (k-a) Y) : (separating F k n).value Y = 0 := by
  obtain ⟨cols,ht⟩ := hy
  exact eval_zero ext_ok K K_ml Y (factorsOf cols) ht (List.finRange n) [] (killed cols ha hex)

theorem budget_upper (ha : a≤k)
    (h : InClosure (BudgetImage (F:=F) (k:=k) (n:=n) m (k-a)) diagonal) :
    n*a ≤ k*m := by
  apply Nat.le_of_not_gt
  intro hex
  have e := h _ (separator_zero ha hex)
  rw [separator_diagonal] at e
  exact Field.zero_ne_one e.symm

end Cayley

namespace Cayley
open Lean.Grind RowExtension ClosureLine FullMap
variable {F : Type} [Field F] {k n m a : Nat}

/-- Actual full restriction image at target width n. The slot count k,
word basis W and number of source components m do not depend on n. -/
def ImageAt (m : Nat) (W : List (List Nat)) (r : Nat) (Y : Tensor F k n) : Prop :=
  ∃ cols : Columns F k n m, ∃ out : Fin n → Fin m → List Nat → F,
    ∀ h x, Y (h,x) = actualFlat W r cols out h x

theorem image_budget (W : List (List Nat)) (r : Nat) (Y : Tensor F k n)
    (hy : ImageAt m W r Y) : BudgetImage m r Y := by
  obtain ⟨cols,out,e⟩ := hy
  refine ⟨cols,?_⟩
  intro h
  obtain ⟨ts,hb,ht⟩ := actualFlat_budget W r cols out h
  let lift : {t // t ∈ ts} → Budget m k r × F :=
    fun p => (⟨(p.val.1,p.val.2.1),hb p.val p.property⟩,p.val.2.2)
  refine ⟨ts.attach.map lift,?_⟩
  intro x
  rw [e,ht,List.map_map]
  exact congrArg List.sum (List.attach_map_val (l:=ts)
    (f:=fun t => t.2.2*pureRow (fun j => cols j t.1 (t.2.1 j)) x)).symm

theorem flat_upper (W : List (List Nat)) (ha : a≤k)
    (h : InClosure (ImageAt (F:=F) (k:=k) (n:=n) m W (k-a)) diagonal) : n*a ≤ k*m := by
  apply budget_upper (F:=F) ha
  intro p hp
  exact h p (fun Y hy => hp Y (image_budget W _ Y hy))

def Attains (F : Type) [Field F] (b a m n : Nat) : Prop :=
  InClosure (ImageAt (F:=F) (k:=(b+1)*a) (n:=n) m (words (b+1) (a*b)) (a*b)) diagonal

/-- Vanishing-polynomial upper bound for the direct product, without
DVR curve selection, a characteristic condition, or a symmetry assumption. -/
theorem free_upper {b : Nat} (ha : 1≤a) (h : Attains F b a m n) : n ≤ m*(b+1) := by
  have hk : a ≤ (b+1)*a := by rw [Nat.succ_mul]; omega
  have hr : (b+1)*a-a = a*b := by rw [Nat.succ_mul,Nat.mul_comm b a]; omega
  have hh := flat_upper (F:=F) (m:=m) (n:=n) (words (b+1) (a*b)) hk (by rw [hr]; exact h)
  rw [Nat.mul_comm _ m,← Nat.mul_assoc] at hh
  exact Nat.le_of_mul_le_mul_right hh ha

end Cayley
#print axioms Cayley.plus_value
#print axioms Cayley.expand
#print axioms Cayley.linear_sum_right
#print axioms Cayley.polynomial_ml
#print axioms Cayley.one_step
#print axioms Cayley.eval_pure
#print axioms Cayley.finite_add
#print axioms Cayley.finite_scale
#print axioms Cayley.annihilate
#print axioms Cayley.eval_zero
#print axioms Cayley.ext_ok
#print axioms Cayley.prod_test
#print axioms Cayley.separator_diagonal
#print axioms Cayley.reindex
#print axioms Cayley.killed
#print axioms Cayley.separator_zero
#print axioms Cayley.budget_upper
#print axioms Cayley.image_budget
#print axioms Cayley.flat_upper
#print axioms Cayley.free_upper


namespace FlatBridge
open MultiMap FullMap SparseMap Stretch Lean.Grind
variable {q a m : Nat} {F : Type} [Field F]

def flatIndex {q a : Nat} (j : Fin q) (l : Fin a) : Fin (q*a) :=
  ⟨j.val*a+l.val, by
    have hh := Nat.mul_le_mul_right a (Nat.succ_le_of_lt j.isLt)
    rw [Nat.succ_mul] at hh
    omega⟩

def blockIndex (ha : 0<a) (i : Fin (q*a)) : Fin q :=
  ⟨i.val/a,(Nat.div_lt_iff_lt_mul ha).mpr i.isLt⟩

def innerIndex (ha : 0<a) (i : Fin (q*a)) : Fin a :=
  ⟨i.val%a,Nat.mod_lt _ ha⟩

theorem flatIndex_recover (ha : 0<a) (i : Fin (q*a)) :
    flatIndex (blockIndex ha i) (innerIndex ha i)=i := by
  apply Fin.ext
  change (i.val/a)*a+i.val%a=i.val
  rw [Nat.mul_comm]
  exact Nat.div_add_mod _ _

theorem flatIndex_div (ha : 0<a) (j : Fin q) (l : Fin a) :
    (flatIndex j l).val/a=j.val := by
  change (j.val*a+l.val)/a=j.val
  rw [Nat.mul_comm j.val a,Nat.mul_add_div ha,Nat.div_eq_of_lt l.isLt,Nat.add_zero]

theorem flatIndex_mod (j : Fin q) (l : Fin a) :
    (flatIndex j l).val%a=l.val := by
  change (j.val*a+l.val)%a=l.val
  rw [Nat.mul_comm j.val a,Nat.mul_add_mod,Nat.mod_eq_of_lt l.isLt]

def tagOf (hq : 0<q) (h : Fin (m*q)) : Fin m :=
  ⟨h.val/q,(Nat.div_lt_iff_lt_mul hq).mpr h.isLt⟩

def labelOf (h : Fin (m*q)) : Nat := h.val%q

theorem tag_label_injective (hq : 0<q) {h h' : Fin (m*q)}
    (ht : tagOf hq h=tagOf hq h') (hl : labelOf h=labelOf h') : h=h' := by
  have he := congrArg Fin.val ht
  change h.val/q=h'.val/q at he
  change h.val%q=h'.val%q at hl
  apply Fin.ext
  calc
    h.val = q*(h.val/q)+h.val%q := (Nat.div_add_mod _ _).symm
    _ = q*(h'.val/q)+h'.val%q := by rw [he,hl]
    _ = h'.val := Nat.div_add_mod _ _

def gridXs (x : Fin (q*a) → Fin (m*q)) : List (List Nat) :=
  List.ofFn (fun j : Fin q => List.ofFn (fun l : Fin a => labelOf (x (flatIndex j l))))

def gridTags (hq : 0<q) (x : Fin (q*a) → Fin (m*q)) : List (Fin m) :=
  List.ofFn (fun i => tagOf hq (x i))

theorem grid_flat (x : Fin (q*a) → Fin (m*q)) : FlatOK a (gridXs x) := by
  intro b hb
  obtain ⟨j,rfl⟩ := List.mem_ofFn.mp hb
  exact List.length_ofFn

theorem grid_valid (hq : 0<q) (x : Fin (q*a) → Fin (m*q)) :
    ∀ b∈gridXs x, ∀ y∈b, y<q := by
  intro b hb y hy
  obtain ⟨j,rfl⟩ := List.mem_ofFn.mp hb
  obtain ⟨l,rfl⟩ := List.mem_ofFn.mp hy
  exact Nat.mod_lt _ hq

def toProduct (hq : 0<q) (_ha : 0<a) (h : Fin (m*q))
    (x : Fin (q*a) → Fin (m*q)) : ProductCell m q a where
  base := ⟨labelOf h,Nat.mod_lt _ hq,gridXs x,List.length_ofFn,grid_flat x,grid_valid hq x⟩
  output := tagOf hq h
  tags := gridTags hq x
  size := List.length_ofFn

theorem grid_elem (x : Fin (q*a) → Fin (m*q)) (j : Fin q) (l : Fin a) :
    ((gridXs x)[j.val]'(by simp [gridXs]))[l.val]'(by simp [gridXs]) =
      labelOf (x (flatIndex j l)) := by
  simp [gridXs]

theorem tags_elem (hq : 0<q) (x : Fin (q*a) → Fin (m*q)) (i : Fin (q*a)) :
    (gridTags hq x)[i.val]'(by simp [gridTags]) = tagOf hq (x i) := by
  simp [gridTags]

-- Replicate equality of the two coordinate lists is precisely equality
-- of all flat target labels, since div and remainder determine a label.
theorem wideDelta_toProduct (hq : 0<q) (ha : 0<a) (h : Fin (m*q))
    (x : Fin (q*a)→Fin (m*q)) :
    wideDelta (F:=F) (toProduct hq ha h x) = if ∀ i, h=x i then 1 else 0 := by
  classical
  have he : ((gridTags hq x)=List.replicate (q*a) (tagOf hq h) ∧
      gridXs x=List.replicate q (List.replicate a (labelOf h))) ↔
      ∀ i, h=x i := by
    constructor
    · rintro ⟨ht,hl⟩ i
      have htag : tagOf hq (x i)=tagOf hq h := by
        have ht' := congrArg (fun l : List (Fin m) => l[i.val]?) ht
        simpa [gridTags] using ht'
      let j := blockIndex ha i
      let l := innerIndex ha i
      have hlabel : labelOf (x (flatIndex j l))=labelOf h := by
        have hh := congrArg (fun rows : List (List Nat) => (rows.getD j.val []).getD l.val 0) hl
        simpa [gridXs,j,l,List.getD_eq_getElem?_getD] using hh
      rw [flatIndex_recover ha i] at hlabel
      exact (tag_label_injective hq htag hlabel).symm
    · intro hd
      constructor
      · apply List.ext_getElem (by simp [gridTags])
        intro i hi hj
        have hi' : i<q*a := by simpa [gridTags] using hi
        simp [gridTags,← hd ⟨i,hi'⟩]
      · apply List.ext_getElem (by simp [gridXs])
        intro j hj hj'
        have hjq : j<q := by simpa [gridXs] using hj
        simp only [gridXs,List.getElem_ofFn,List.getElem_replicate]
        apply List.ext_getElem (by simp)
        intro l hl hl'
        have hla : l<a := by simpa using hl
        simp [← hd (flatIndex ⟨j,hjq⟩ ⟨l,hla⟩)]
  unfold wideDelta
  change (if gridTags hq x = List.replicate (q*a) (tagOf hq h) ∧
       gridXs x=List.replicate q (List.replicate a (labelOf h)) then 1 else 0) = _
  by_cases hh : ∀ i, h=x i
  · rw [ite_eq_left (he.mpr hh),ite_eq_left hh]
  · rw [ite_eq_right (fun he' => hh (he.mp he')),ite_eq_right hh]

/- The j-th entry of a block read is the matrix row at its actual
position, not merely a formal list of rows. -/
omit [Field F] in
theorem readBlock_at {G : Type} (A : InputMatrices G) (j k : Nat)
    (b : List Nat) (l : Nat) (hl : l<b.length) :
    (readBlock A j k b)[l]'(by rw [readBlock_length]; exact hl) = A j (k+l) b[l] := by
  induction b generalizing k l with
  | nil => simp at hl
  | cons x xs ih =>
    cases l with
    | zero => simp [readBlock]
    | succ l =>
      have hl' : l<xs.length := by simpa using hl
      change (readBlock A j (k+1) xs)[l]'(by rw [readBlock_length]; exact hl') =
        A j (k+(l+1)) xs[l]
      rw [ih (k+1) l hl']
      rw [show k+1+l=k+(l+1) by omega]

theorem rect_index_lt (rows a j l : Nat) (hj : j<rows) (hl : l<a) :
    j*a+l<rows*a := by
  have hh := Nat.mul_le_mul_right a (Nat.succ_le_of_lt hj)
  rw [Nat.succ_mul] at hh
  omega

omit [Field F] in
theorem readSlots_at {G : Type} (A : InputMatrices G) (base : Nat)
    (xs : List (List Nat)) (hf : FlatOK a xs) (j l : Nat)
    (hj : j<xs.length) (hl : l<a) :
    (readSlots A base xs)[j*a+l]'(by rw [readSlots_length _ _ _ hf]; exact rect_index_lt _ _ _ _ hj hl) =
      A (base+j) l ((xs[j]'hj)[l]'(by rw [hf _ (List.getElem_mem hj)]; exact hl)) := by
  induction xs generalizing base j with
  | nil => simp at hj
  | cons b bs ih =>
    have hb := hf b (by simp)
    have ht : FlatOK a bs := fun y hy => hf y (by simp [hy])
    cases j with
    | zero =>
      have hbl : l<(readBlock A base 0 b).length := by rw [readBlock_length,hb]; exact hl
      change ((readBlock A base 0 b) ++ readSlots A (base+1) bs)[0*a+l]'
        (by rw [List.length_append,Nat.zero_mul,Nat.zero_add]; omega) = A (base+0) l (b[l]'(by omega))
      simp only [Nat.zero_mul,Nat.zero_add,Nat.add_zero,List.getElem_append_left hbl]
      simpa only [Nat.zero_add] using readBlock_at A base 0 b l (by omega)
    | succ j =>
      have hj' : j<bs.length := by simpa using hj
      have hlen : (readBlock A base 0 b).length=a := (readBlock_length A base 0 b).trans hb
      change ((readBlock A base 0 b) ++ readSlots A (base+1) bs)[(j+1)*a+l]'
        (by rw [List.length_append,hlen,readSlots_length _ _ _ ht,Nat.succ_mul];
            have hm := Nat.mul_le_mul_right a (Nat.succ_le_of_lt hj'); rw [Nat.succ_mul] at hm; omega) =
        A (base+(j+1)) l ((bs[j]'hj')[l]'(by rw [ht _ (List.getElem_mem hj')]; exact hl))
      have happ : (readBlock A base 0 b).length ≤ (j+1)*a+l := by
        rw [hlen,Nat.succ_mul]
        omega
      rw [List.getElem_append_right happ]
      have hix : (j+1)*a+l-(readBlock A base 0 b).length = j*a+l := by
        rw [hlen,Nat.succ_mul]
        omega
      -- simp transports the dependent index proof.
      simp only [hix,ih (base+1) ht j hj' ,show base+1+j=base+(j+1) by omega]

omit [Field F] in
theorem grid_row_at {G : Type} (ha : 0<a) (A : InputMatrices G)
    (x : Fin (q*a)→Fin (m*q)) (i : Fin (q*a)) :
    (readSlots A 0 (gridXs x))[i.val]'(by rw [readSlots_length _ _ _ (grid_flat x)]; simp [gridXs]) =
      A (i.val/a) (i.val%a) (labelOf (x i)) := by
  let j := blockIndex ha i
  let l := innerIndex ha i
  have he : (flatIndex j l).val=i.val := congrArg Fin.val (flatIndex_recover ha i)
  change j.val*a+l.val=i.val at he
  have hre := readSlots_at A 0 (gridXs x) (grid_flat x) j.val l.val
    (by simp [gridXs]) l.isLt
  simp only [Nat.zero_add,grid_elem] at hre
  have hflat := flatIndex_recover ha i
  rw [hflat] at hre
  have he' : i.val/a*a+i.val%a=i.val := he
  simpa [j,l,blockIndex,innerIndex,he'] using hre

omit [Field F] in
theorem input_columns (hq : 0<q) (ha : 0<a) (A : Inputs F m) :
    ∃ cols : Fin (q*a)→Fin m→List Nat→Fin (m*q)→F,
    ∀ h : Fin (m*q), ∀ x : Fin (q*a)→Fin (m*q), ∀ c : Fin m,
      List.zipWith (fun (row : List Nat→Fin m→F) d w=>row w d)
        (readSlots (A c) 0 (toProduct hq ha h x).base.xs)
        (toProduct hq ha h x).tags =
      ((List.finRange (q*a)).map (fun j w=>cols j c w (x j))) := by
  refine ⟨fun j c w lab => A c (j.val/a) (j.val%a) (labelOf lab) w (tagOf hq lab),?_⟩
  intro h x c
  change List.zipWith (fun (row : List Nat→Fin m→F) d w=>row w d)
    (readSlots (A c) 0 (gridXs x)) (gridTags hq x) = _
  have hlen : (readSlots (A c) 0 (gridXs x)).length=q*a := by
    rw [readSlots_length _ _ _ (grid_flat x)]
    simp [gridXs]
  apply List.ext_getElem (by simp [List.length_zipWith,hlen,gridTags])
  intro k hk hl
  have hk' : k<q*a := by simpa [List.length_zipWith,hlen,gridTags] using hk
  let i : Fin (q*a) := ⟨k,hk'⟩
  rw [List.getElem_zipWith,List.getElem_map]
  have hi : (List.finRange (q*a))[k]'(by simpa using hk') = i := by
    rw [List.getElem_finRange]
    rfl
  rw [hi]
  have hrow := grid_row_at ha (A c) x i
  have htag := tags_elem hq x i
  change (readSlots (A c) 0 (gridXs x))[k] = _ at hrow
  change (gridTags hq x)[k]'(by simpa [gridTags] using hk') = _ at htag
  rw [hrow,htag]

omit [Field F] in
theorem output_columns (hq : 0<q) (ha : 0<a) (B : Outputs F m) :
    ∃ out : Fin (m*q)→Fin m→List Nat→F,
    ∀ h : Fin (m*q), ∀ x : Fin (q*a)→Fin (m*q), ∀ c : Fin m,
      (fun w => B c (toProduct hq ha h x).base.h w (toProduct hq ha h x).output) =
      out h c := by
  exact ⟨fun h c w => B c (labelOf h) w (tagOf hq h),fun _ _ _ => rfl⟩

#print axioms FlatBridge.flatIndex_recover
#print axioms FlatBridge.tag_label_injective
#print axioms FlatBridge.wideDelta_toProduct
#print axioms FlatBridge.readBlock_at
#print axioms FlatBridge.readSlots_at
#print axioms FlatBridge.grid_row_at
#print axioms FlatBridge.input_columns
#print axioms FlatBridge.output_columns

end FlatBridge

/-! Put both inequalities on the same set of target widths. -/
namespace Cayley
open Lean.Grind RowExtension ClosureLine MultiMap FlatBridge
variable {F : Type} [Field F] {q a m : Nat}

def relabel {I J : Type} (f : I → J) : Expr F I → Expr F J
  | .const z => .const z
  | .var i => .var (f i)
  | .add p r => .add (relabel f p) (relabel f r)
  | .mul p r => .mul (relabel f p) (relabel f r)

theorem relabel_value {I J : Type} (f : I → J) (y : J → F) (p : Expr F I) :
    (relabel f p).value y = p.value (fun i => y (f i)) := by
  induction p with
  | const => rfl
  | var => rfl
  | add p r ip ir => simp only [relabel,Expr.value,ip,ir]
  | mul p r ip ir => simp only [relabel,Expr.value,ip,ir]

def arrange (hq : 0 < q) (ha : 0 < a) (p : Point (q*a) (m*q)) : ProductCell m q a :=
  toProduct hq ha p.1 p.2

theorem arrange_actual (hq : 0 < q) (ha : 0 < a)
    (y : ProductCell m q a → F) (hy : productImage y) :
    ImageAt (n:=m*q) (k:=q*a) m (FullMap.words q (a*(q-1))) (a*(q-1)) (fun p => y (arrange (m:=m) (q:=q) (a:=a) hq ha p)) := by
  obtain ⟨A,B,rfl⟩ := hy
  obtain ⟨cols,ei⟩ := input_columns hq ha A
  obtain ⟨out,eo⟩ := output_columns hq ha B
  refine ⟨cols,out,?_⟩
  intro h x
  simp only [arrange,actual,actualFlat]
  apply congrArg List.sum
  apply List.map_congr_left
  intro c _
  simp only [term,ei h x c,eo h x c]

theorem free_lower (inf : InfinitePoints F) (b a m : Nat) (hb : 3 ≤ b) (ha : 1 ≤ a) :
    Attains F b a m (m*(b+1)) := by
  let f : Point ((b+1)*a) (m*(b+1)) → ProductCell m (b+1) a :=
    arrange (m:=m) (q:=b+1) (a:=a) (by omega) ha
  have hd : diagonal (F:=F) (k:=(b+1)*a) (n:=m*(b+1)) =
      fun p => wideDelta (f p) := by
    funext p
    exact (wideDelta_toProduct (F:=F) (by omega : 0 < b+1) ha p.1 p.2).symm
  intro p hp
  rw [hd,← relabel_value]
  apply direct_sum_lower inf b a m hb ha
  intro y hy
  rw [relabel_value]
  exact hp _ (arrange_actual (m:=m) (q:=b+1) (a:=a) (by omega) ha y hy)

/-- The largest target width for which the diagonal is in the polynomial
closure of the actual coordinate restriction image is exactly m(b+1). -/
theorem free_geometric_max (inf : InfinitePoints F) (b a m : Nat)
    (hb : 3 ≤ b) (ha : 1 ≤ a) :
    Attains F b a m (m*(b+1)) ∧
    ∀ n : Nat, Attains F b a m n → n ≤ m*(b+1) :=
  ⟨free_lower inf b a m hb ha,fun _ h => free_upper ha h⟩

end Cayley
#print axioms Cayley.relabel_value
#print axioms Cayley.arrange_actual
#print axioms Cayley.free_lower
#print axioms Cayley.free_geometric_max

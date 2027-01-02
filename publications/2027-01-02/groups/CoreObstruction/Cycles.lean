import Std

/- prop:functional. The finite graph part; valuation and linear rank
   interpretations enter as external inputs. A zero column may be assigned
   any successor and weight s+1, excluding every path through it from
   equality at threshold s (including when other weights vanish). -/
namespace Cycles

variable {A : Type} (d : A → A)

def step : Nat → A → A
  | 0, x => x
  | n+1, x => step n (d x)

def walk : Nat → A → List A
  | 0, _ => []
  | n+1, x => x :: walk n (d x)

def recurrent (x : A) : Prop := ∃ n, step d (n+1) x = x

theorem commute (n : Nat) (x : A) : step d n (d x) = d (step d n x) := by
  induction n generalizing x with
  | zero => rfl
  | succ n ih => exact ih (d x)

theorem propagate {x : A} (h : recurrent d x) (n : Nat) :
    recurrent d (step d n x) := by
  obtain ⟨m, hm⟩ := h
  refine ⟨m, ?_⟩
  induction n with
  | zero => exact hm
  | succ n ih =>
    rw [show step d (n+1) x = d (step d n x) from commute d n x, commute d (m+1), ih]

theorem walkLength (n : Nat) (x : A) : (walk d n x).length = n := by
  induction n generalizing x with
  | zero => rfl
  | succ n ih => simp [walk, ih]

theorem occurs {x y : A} {n : Nat} (h : y ∈ walk d n x) :
    ∃ k, k < n ∧ step d k x = y := by
  induction n generalizing x with
  | zero => simp [walk] at h
  | succ n ih =>
    rw [walk, List.mem_cons] at h
    rcases h with h | h
    · exact ⟨0, by omega, h.symm⟩
    · obtain ⟨k, hk, he⟩ := ih h
      exact ⟨k+1, by omega, he⟩

theorem noRepeat (n : Nat) (x : A) (h : ¬recurrent d (step d n x)) :
    (walk d (n+1) x).Nodup := by
  induction n generalizing x with
  | zero => simp [walk]
  | succ n ih =>
    rw [walk, List.nodup_cons]
    refine ⟨?_, ih (d x) h⟩
    intro hx
    obtain ⟨k, _, he⟩ := occurs d hx
    exact h (propagate d ⟨k, he⟩ (n+1))

theorem cardBound {xs ys : List A} (hn : xs.Nodup)
    (h : ∀ z ∈ xs, z ∈ ys) : xs.length ≤ ys.length := by
  classical
  induction xs generalizing ys with
  | nil => simp
  | cons x xs ih =>
    rw [List.nodup_cons] at hn
    have hx := h x (by simp)
    have hl := List.length_erase_of_mem hx
    have ht : xs.length ≤ (ys.erase x).length := by
      apply ih hn.2
      intro z hz
      have he : z ≠ x := by intro e; subst z; exact hn.1 hz
      exact (List.mem_erase_of_ne he).mpr (h z (by simp [hz]))
    cases ys with
    | nil => simp at hx
    | cons y ys => simp only [List.length_cons] at hl ⊢; omega

theorem landing {all : List A} (ha : ∀ x, x ∈ all) {T : Nat}
    (ht : all.length ≤ T) (x : A) : recurrent d (step d T x) := by
  apply Classical.byContradiction
  intro h
  have b := cardBound (noRepeat d T x h) (fun z _ => ha z)
  rw [walkLength] at b
  omega

theorem transient {all cyc src : List A} (ha : ∀ x, x ∈ all) {T G H : Nat}
    (ht : all.length ≤ T) (hc : ∀ x, recurrent d x → x ∈ cyc)
    (hn : (src.map (step d T)).Nodup) (hg : G ≤ src.length)
    (hf : all.length ≤ G + H) : all.length ≤ cyc.length + H := by
  have b : (src.map (step d T)).length ≤ cyc.length := by
    apply cardBound hn
    intro z hz
    obtain ⟨x, _, rfl⟩ := List.mem_map.mp hz
    exact hc _ (landing d ha ht x)
  rw [List.length_map] at b
  omega

theorem mapWalk (n : Nat) (x : A) : (walk d n x).map d = walk d n (d x) := by
  induction n generalizing x with
  | zero => rfl
  | succ n ih => simp [walk, ih]

theorem extend (n : Nat) (x : A) : walk d (n+1) x = walk d n x ++ [step d n x] := by
  induction n generalizing x with
  | zero => rfl
  | succ n ih => exact congrArg (List.cons x) (ih (d x))

theorem rotation {n : Nat} {x : A} (h : step d n x = x) :
    ((walk d n x).map d).Perm (walk d n x) := by
  rw [mapWalk]
  cases n with
  | zero => exact .nil
  | succ n =>
    rw [extend d n (d x), show step d n (d x) = x from h]
    exact List.perm_append_comm

theorem powerPerm {xs : List A} (hp : (xs.map d).Perm xs) (n : Nat) :
    (xs.map (step d n)).Perm xs := by
  induction n with
  | zero => simp [show step d 0 = id from rfl]
  | succ n ih =>
    have p := (hp.map (step d n)).trans ih
    rw [List.map_map] at p
    exact p

def total (w : A → Nat) (xs : List A) := (xs.map w).sum

def window (w : A → Nat) (r : Nat) (x : A) := total w (walk d r x)

theorem permTotal (w : A → Nat) {xs ys : List A} (h : xs.Perm ys) :
    total w xs = total w ys := by
  unfold total
  induction h with
  | nil => rfl
  | cons _ _ ih => simp [ih]
  | swap => simp; omega
  | trans _ _ ih jh => exact ih.trans jh

theorem windowAdd (w : A → Nat) (r : Nat) (xs : List A) :
    total (window d w (r+1)) xs =
    total w xs + total (window d w r) (xs.map d) := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    have hw : window d w (r+1) x = w x + window d w r (d x) := by
      simp [window, total, walk]
    unfold total at ih ⊢
    simp only [List.map_cons, List.sum_cons, hw, ih]
    omega

theorem sumWindows (w : A → Nat) {xs : List A} (hp : (xs.map d).Perm xs) (r : Nat) :
    total (window d w r) xs = r * total w xs := by
  induction r with
  | zero =>
    clear hp
    induction xs with
    | nil => rfl
    | cons x xs ih =>
      have hw : window d w 0 x = 0 := rfl
      unfold total at ih ⊢
      simp only [List.map_cons, List.sum_cons, hw, ih, Nat.zero_add, Nat.zero_mul]
  | succ r ih =>
    rw [windowAdd, permTotal _ hp, ih, Nat.succ_mul, Nat.add_comm]

theorem totalBound {v : A → Nat} {xs : List A} {s : Nat} (h : ∀ x ∈ xs, s ≤ v x) :
    s * xs.length ≤ total v xs ∧
    (total v xs = s * xs.length → ∀ x ∈ xs, v x = s) := by
  induction xs with
  | nil => simp [total]
  | cons x xs ih =>
    have hx := h x (by simp)
    obtain ⟨b, e⟩ := ih (fun y hy => h y (by simp [hy]))
    rw [List.length_cons, Nat.mul_succ, show total v (x :: xs) = v x + total v xs by simp [total]]
    refine ⟨by omega, ?_⟩
    intro he y hy
    rcases List.mem_cons.mp hy with rfl | hy
    · omega
    · exact e (by omega) y hy

theorem dichotomy (w : A → Nat) {xs : List A} (hp : (xs.map d).Perm xs)
    {q r : Nat} (hr : 0 < r) (h : ∀ x ∈ xs, q*r ≤ window d w r x) :
    q * xs.length ≤ total w xs ∧
    ((total w xs = q * xs.length ∧ (∀ x ∈ xs, window d w r x = q*r) ∧
       (xs.map (step d r)).Perm xs) ∨ q * xs.length + 1 ≤ total w xs) := by
  obtain ⟨b, e⟩ := totalBound h
  rw [sumWindows d w hp, Nat.mul_comm q r, Nat.mul_assoc] at b e
  have hb := Nat.le_of_mul_le_mul_left b hr
  refine ⟨hb, ?_⟩
  by_cases he : total w xs = q * xs.length
  · refine Or.inl ⟨he, ?_, powerPerm d hp r⟩
    rw [Nat.mul_comm q r]
    exact e (by rw [he])
  · exact Or.inr (by omega)

theorem sameTurn (w : A → Nat) {x : A} {m : Nat} (hx : step d m x = x)
    (k : Nat) : step d m (step d k x) = step d k x ∧
      window d w m (step d k x) = total w (walk d m x) := by
  induction k with
  | zero => exact ⟨hx, rfl⟩
  | succ k ih =>
    rw [show step d (k+1) x = d (step d k x) from commute d k x]
    refine ⟨by rw [commute, ih.1], ?_⟩
    unfold window
    rw [← mapWalk]
    exact (permTotal w (rotation d ih.1)).trans ih.2

theorem cycleAlternative (w : A → Nat) {x : A} {m q r : Nat}
    (hx : step d m x = x) (hn : (walk d m x).Nodup) (hr : 0 < r)
    (h : ∀ y, q*r ≤ window d w r y) :
    (((walk d m x).map (step d r)).Nodup ∧
       ∀ y ∈ walk d m x, window d w r y = q*r) ∨
    (∀ y ∈ walk d m x, step d m y = y ∧ q*m+1 ≤ window d w m y) := by
  obtain ⟨_, he | hs⟩ := dichotomy d w (rotation d hx) hr (fun y _ => h y)
  · exact Or.inl ⟨he.2.2.nodup_iff.mpr hn, he.2.1⟩
  · rw [walkLength] at hs
    right
    intro y hy
    obtain ⟨k, _, rfl⟩ := occurs d hy
    obtain ⟨e, t⟩ := sameTurn d w hx k
    exact ⟨e, by rw [t]; exact hs⟩

theorem discardBound (w : A → Nat) {all cyc src sharp : List A} {T G H q r : Nat}
    (ha : ∀ x, x ∈ all) (ht : all.length ≤ T) (hc : ∀ x, recurrent d x → x ∈ cyc)
    (hn : (src.map (step d T)).Nodup) (hg : G ≤ src.length)
    (hf : all.length ≤ G + H)
    (hs : sharp.Nodup) (hp : (sharp.map d).Perm sharp)
    (he : ∀ x ∈ sharp, window d w r x = q*r)
    (rankCap : ∀ l : List A, (∀ x ∈ l, window d w r x = q*r) →
      (l.map (step d r)).Nodup → l.length ≤ H) :
    all.length - cyc.length + sharp.length ≤ 2*H := by
  have bt := transient d ha ht hc hn hg hf
  have bs := rankCap sharp he ((powerPerm d hp r).nodup_iff.mpr hs)
  omega

end Cycles
#print axioms Cycles.step
#print axioms Cycles.walk
#print axioms Cycles.recurrent
#print axioms Cycles.commute
#print axioms Cycles.propagate
#print axioms Cycles.walkLength
#print axioms Cycles.occurs
#print axioms Cycles.noRepeat
#print axioms Cycles.cardBound
#print axioms Cycles.landing
#print axioms Cycles.transient
#print axioms Cycles.mapWalk
#print axioms Cycles.extend
#print axioms Cycles.rotation
#print axioms Cycles.powerPerm
#print axioms Cycles.total
#print axioms Cycles.window
#print axioms Cycles.permTotal
#print axioms Cycles.windowAdd
#print axioms Cycles.sumWindows
#print axioms Cycles.totalBound
#print axioms Cycles.dichotomy
#print axioms Cycles.sameTurn
#print axioms Cycles.cycleAlternative
#print axioms Cycles.discardBound

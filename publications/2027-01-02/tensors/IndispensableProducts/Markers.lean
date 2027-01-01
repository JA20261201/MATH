import Std

namespace GateMarkers

/-- Scan a genuine consecutive list, retaining precisely the selected indices. -/
def scan (keep : Nat → Bool) (s : Nat) : Nat → List Nat
  | 0 => []
  | n+1 => if keep s then s::scan keep (s+1) n else scan keep (s+1) n

theorem scan_eq_filter (keep : Nat → Bool) (s n : Nat) :
    scan keep s n = (List.range' s n).filter keep := by
  induction n generalizing s with
  | zero => rfl
  | succ n ih =>
    rw [scan,List.range'_succ,List.filter_cons,ih]

theorem scan_partition (keep : Nat → Bool) (s n : Nat) :
    (scan keep s n).length + (scan (fun i => !(keep i)) s n).length = n := by
  induction n generalizing s with
  | zero => rfl
  | succ n ih =>
    have h := ih (s+1)
    cases hk : keep s <;> simp [scan,hk] <;> omega

/-- After deleting indices, the p-th surviving index lies between its
original lower bound s+p and that bound plus the number deleted. -/
theorem scan_index_bound (keep : Nat → Bool) (s n : Nat)
    (p : Nat) (hp : p < (scan keep s n).length) :
    s+p ≤ (scan keep s n)[p] ∧
      (scan keep s n)[p] ≤ s+p+(scan (fun i => !(keep i)) s n).length := by
  induction n generalizing s p with
  | zero => simp [scan] at hp
  | succ n ih =>
    cases hk : keep s
    · simp only [scan,hk,Bool.false_eq_true,ite_false,Bool.not_false,ite_true] at hp ⊢
      have h := ih (s+1) p hp
      simp only [List.length_cons]
      omega
    · simp only [scan,hk,ite_true,Bool.not_true,Bool.false_eq_true,ite_false] at hp ⊢
      cases p with
      | zero => simp
      | succ p =>
        have hp' : p < (scan keep (s+1) n).length := by simpa using hp
        have h := ih (s+1) p hp'
        simp only [List.getElem_cons_succ]
        omega

/-- Period a+1 separates distinct indices with distance at most a. -/
theorem periodic_injective (a x y : Nat) (hxy : x ≤ y+a) (hyx : y ≤ x+a)
    (hmod : x%(a+1)=y%(a+1)) : x=y := by
  have hx := Nat.mod_add_div x (a+1)
  have hy := Nat.mod_add_div y (a+1)
  by_cases he : x/(a+1)=y/(a+1)
  · rw [he] at hx
    omega
  · rcases Nat.lt_or_gt_of_ne he with hlt | hgt
    · have hm := Nat.mul_le_mul_left (a+1) (show x/(a+1)+1 ≤ y/(a+1) by omega)
      rw [Nat.mul_add,Nat.mul_one] at hm
      omega
    · have hm := Nat.mul_le_mul_left (a+1) (show y/(a+1)+1 ≤ x/(a+1) by omega)
      rw [Nat.mul_add,Nat.mul_one] at hm
      omega

/-- Mismatch pairs are taken from actual aligned survivor lists. -/
def mismatchPairs (a : Nat) (xs ys : List Nat) : List (Nat × Nat) :=
  (xs.zip ys).filter (fun p => p.1%(a+1) != p.2%(a+1))

def mismatchCount (a : Nat) (xs ys : List Nat) : Nat :=
  (mismatchPairs a xs ys).length

theorem hamming_eq (a : Nat) (xs ys : List Nat) :
    mismatchCount a xs ys =
      (((xs.map (fun x => x%(a+1))).zip (ys.map (fun y => y%(a+1)))).filter
        (fun p => p.1 != p.2)).length := by
  rw [List.zip_map]
  unfold mismatchCount mismatchPairs
  induction xs.zip ys with
  | nil => rfl
  | cons p rest ih =>
    by_cases h : p.1%(a+1)=p.2%(a+1)
    · simp [h,ih]
    · simp [h,ih]

/-- The two deletions have the same survivor length, and every aligned
survivor pair differs by at most the common deletion count. -/
theorem aligned_bound (keep keep' : Nat → Bool) (k a : Nat)
    (hd : (scan (fun i => !(keep i)) 0 k).length = a)
    (hd' : (scan (fun i => !(keep' i)) 0 k).length = a) :
    (scan keep 0 k).length = (scan keep' 0 k).length ∧
      ∀ p ∈ (scan keep 0 k).zip (scan keep' 0 k),
        p.1 ≤ p.2+a ∧ p.2 ≤ p.1+a := by
  have hl := scan_partition keep 0 k
  have hl' := scan_partition keep' 0 k
  have he : (scan keep 0 k).length = (scan keep' 0 k).length := by omega
  refine ⟨he,?_⟩
  intro p hp
  obtain ⟨i,hi,hi'⟩ := List.getElem_of_mem hp
  rw [List.length_zip] at hi
  have h1 : i < (scan keep 0 k).length := by omega
  have h2 : i < (scan keep' 0 k).length := by omega
  have hb := scan_index_bound keep 0 k i h1
  have hb' := scan_index_bound keep' 0 k i h2
  rw [List.getElem_zip] at hi'
  subst p
  simp only [Nat.zero_add] at *
  omega

/-- Every distinct aligned index pair yields an actual letter mismatch. -/
theorem mismatch_of_distinct (a : Nat) (xs ys : List Nat)
    (hbound : ∀ p ∈ xs.zip ys, p.1 ≤ p.2+a ∧ p.2 ≤ p.1+a)
    (p : Nat × Nat) (hp : p ∈ xs.zip ys) (hne : p.1 ≠ p.2) :
    p ∈ mismatchPairs a xs ys := by
  apply List.mem_filter.mpr
  refine ⟨hp,?_⟩
  have h := hbound p hp
  have hh : p.1%(a+1) ≠ p.2%(a+1) := fun eq =>
    hne (periodic_injective a p.1 p.2 h.1 h.2 eq)
  simpa using hh

/-- Every marker retained by the first deletion but deleted by the
second must appear as a first index of a mismatched pair. -/
theorem lost_marker_mem (a : Nat) (xs ys : List Nat)
    (he : xs.length = ys.length)
    (hbound : ∀ p ∈ xs.zip ys, p.1 ≤ p.2+a ∧ p.2 ≤ p.1+a)
    (j : Nat) (hx : j ∈ xs) (hy : j ∉ ys) :
    j ∈ (mismatchPairs a xs ys).map Prod.fst := by
  have hm : j ∈ (xs.zip ys).map Prod.fst := by
    simpa [List.map_fst_zip (Nat.le_of_eq he)] using hx
  obtain ⟨p,hp,hpj⟩ := List.mem_map.mp hm
  have hs : p.2 ∈ ys := by
    have hm' : p.2 ∈ (xs.zip ys).map Prod.snd := List.mem_map.mpr ⟨p,hp,rfl⟩
    simpa [List.map_snd_zip (Nat.le_of_eq he.symm)] using hm'
  have hne : p.1 ≠ p.2 := by
    intro eq
    exact hy (by rwa [← hpj,eq])
  exact List.mem_map.mpr ⟨p,mismatch_of_distinct a xs ys hbound p hp hne,hpj⟩

/-- Distinct lost markers inject into actual mismatched pairs, giving a
Hamming lower bound with no assumed cardinality inequality. -/
theorem marker_count (a : Nat) (xs ys markers : List Nat)
    (he : xs.length = ys.length) (hn : markers.Nodup)
    (hbound : ∀ p ∈ xs.zip ys, p.1 ≤ p.2+a ∧ p.2 ≤ p.1+a)
    (hm : ∀ j ∈ markers, j ∈ xs ∧ j ∉ ys) :
    markers.length ≤ mismatchCount a xs ys := by
  have hsub : markers ⊆ (mismatchPairs a xs ys).map Prod.fst :=
    fun j hj => lost_marker_mem a xs ys he hbound j (hm j hj).1 (hm j hj).2
  have h := hn.length_le_of_subset hsub
  simpa [mismatchCount] using h

/-- An additional mismatched survivor index outside the lost marker
list gives one more mismatch. The extra pair may survive both deletion
sets: only distinction at the aligned position is required. -/
theorem marker_count_extra (a : Nat) (xs ys markers : List Nat)
    (he : xs.length = ys.length) (hn : markers.Nodup)
    (hbound : ∀ p ∈ xs.zip ys, p.1 ≤ p.2+a ∧ p.2 ≤ p.1+a)
    (hm : ∀ j ∈ markers, j ∈ xs ∧ j ∉ ys)
    (p : Nat × Nat) (hp : p ∈ xs.zip ys) (hne : p.1 ≠ p.2)
    (hextra : p.1 ∉ markers) :
    markers.length+1 ≤ mismatchCount a xs ys := by
  have hn' : (p.1::markers).Nodup := List.nodup_cons.mpr ⟨hextra,hn⟩
  have hsub : (p.1::markers) ⊆ (mismatchPairs a xs ys).map Prod.fst := by
    intro j hj
    rcases List.mem_cons.mp hj with rfl | hj
    · exact List.mem_map.mpr ⟨p,mismatch_of_distinct a xs ys hbound p hp hne,rfl⟩
    · exact lost_marker_mem a xs ys he hbound j (hm j hj).1 (hm j hj).2
  have h := hn'.length_le_of_subset hsub
  simpa [mismatchCount] using h

#print axioms GateMarkers.scan_eq_filter
#print axioms GateMarkers.scan_partition
#print axioms GateMarkers.scan_index_bound
#print axioms GateMarkers.periodic_injective
#print axioms GateMarkers.hamming_eq
#print axioms GateMarkers.aligned_bound
#print axioms GateMarkers.mismatch_of_distinct
#print axioms GateMarkers.lost_marker_mem
#print axioms GateMarkers.marker_count
#print axioms GateMarkers.marker_count_extra

end GateMarkers

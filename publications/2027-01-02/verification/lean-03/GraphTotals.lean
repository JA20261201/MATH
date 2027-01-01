import Std

/-! Finite graph / real-place bit layer of Hexagon 2612.13376v1.
No arithmetic geometry, Brauer reciprocity or compatible-system assertions
are formalized here. The parity and odd-edge equality hypotheses are the
outputs of those arguments in the paper. -/
namespace GraphBits

/-- A labelled edge with its nonnegative multiplicity. -/
structure Edge (V : Type) where
  u : V
  v : V
  multiplicity : Nat

/-- Undirected adjacency in the odd-multiplicity support. -/
def OddAdj {V : Type} (E : List (Edge V)) (u v : V) : Prop :=
  ∃ e ∈ E, e.multiplicity % 2 = 1 ∧
    ((e.u = u ∧ e.v = v) ∨ (e.u = v ∧ e.v = u))

theorem oddAdj_symm {V : Type} {E : List (Edge V)} {u v : V}
    (h : OddAdj E u v) : OddAdj E v u := by
  obtain ⟨e, he, ho, hab⟩ := h
  exact ⟨e, he, ho, hab.elim Or.inr Or.inl⟩

/-- Reachability by a finite walk of odd edges (including a zero-edge walk). -/
inductive Reach {V : Type} (adj : V → V → Prop) (q : V) : V → Prop
  | refl : Reach adj q q
  | step {u v : V} : Reach adj q u → adj u v → Reach adj q v

/-- One bit assignment for every real place, satisfying its odd-edge equalities. -/
def Coherent {V : Type} (adj : V → V → Prop) (b : V → Bool) : Prop :=
  ∀ u v, adj u v → b u = b v

def bitSum {V : Type} (xs : List (V → Bool)) (v : V) : Nat :=
  match xs with
  | [] => 0
  | b :: rest => (if b v then 1 else 0) + bitSum rest v

/-- Terminal parity constraints after the paper's Brauer reciprocity argument.
The real-place list has length `realCount` and the two sums have parities
`degree % 2` and zero. -/
def BitModel {V : Type} (adj : V → V → Prop) (q t : V)
    (realCount degree : Nat) : Prop :=
  ∃ xs : List (V → Bool), xs.length = realCount ∧
    (∀ b ∈ xs, Coherent adj b) ∧
    bitSum xs q % 2 = degree % 2 ∧ bitSum xs t % 2 = 0

theorem coherent_on_reach {V : Type} {adj : V → V → Prop} {q t : V}
    {b : V → Bool} (hc : Coherent adj b) (hp : Reach adj q t) : b q = b t := by
  induction hp with
  | refl => rfl
  | step p e ih => exact ih.trans (hc _ _ e)

theorem bitSum_eq_of_pointwise {V : Type} (xs : List (V → Bool)) (q t : V)
    (h : ∀ b ∈ xs, b q = b t) : bitSum xs q = bitSum xs t := by
  induction xs with
  | nil => rfl
  | cons b bs ih =>
    have hhead := h b (by simp)
    have htail := ih (fun x hx => h x (by simp [hx]))
    simp [bitSum, hhead, htail]

theorem bitSum_replicate {V : Type} (b : V → Bool) (n : Nat) (v : V) :
    bitSum (List.replicate n b) v = if b v then n else 0 := by
  induction n with
  | zero => simp [bitSum]
  | succ n ih =>
    rw [List.replicate_succ, bitSum, ih]
    cases b v <;> simp [Nat.add_comm]

/-- The necessary direction: any odd walk forces the terminal sums equal. -/
theorem path_obstruction {V : Type} {adj : V → V → Prop} {q t : V}
    {realCount degree : Nat} (hp : Reach adj q t) (hd : degree % 2 = 1) :
    ¬ BitModel adj q t realCount degree := by
  rintro ⟨xs, _, hc, hq, ht⟩
  have he := bitSum_eq_of_pointwise xs q t (fun b hb => coherent_on_reach (hc b hb) hp)
  rw [he, ht, hd] at hq
  omega

/-- A constant-one assignment at every real place witnesses even degree. -/
theorem even_witness {V : Type} (adj : V → V → Prop) (q t : V)
    (realCount degree : Nat) (hr : realCount % 2 = degree % 2)
    (hd : degree % 2 = 0) : BitModel adj q t realCount degree := by
  let b : V → Bool := fun _ => true
  refine ⟨List.replicate realCount b, by simp, ?_, ?_, ?_⟩
  · intro c hc
    have he : c = b := List.eq_of_mem_replicate hc
    subst c
    intro u v h
    rfl
  · rw [bitSum_replicate]
    exact hr
  · rw [bitSum_replicate]
    exact hr.trans hd

/-- Indicator of the connected component of q. -/
noncomputable def componentBit {V : Type} (adj : V → V → Prop) (q : V) (v : V) : Bool := by
  classical
  exact if Reach adj q v then true else false

theorem componentBit_coherent {V : Type} (adj : V → V → Prop) (q : V)
    (hs : ∀ u v, adj u v → adj v u) : Coherent adj (componentBit adj q) := by
  classical
  intro u v huv
  have he : Reach adj q u ↔ Reach adj q v :=
    ⟨fun h => Reach.step h huv, fun h => Reach.step h (hs u v huv)⟩
  simp [componentBit, he]

/-- A disconnected-graph witness at every real place. -/
theorem disconnected_witness {V : Type} (adj : V → V → Prop) (q t : V)
    (realCount degree : Nat) (hr : realCount % 2 = degree % 2)
    (hs : ∀ u v, adj u v → adj v u) (hp : ¬ Reach adj q t) :
    BitModel adj q t realCount degree := by
  classical
  let b := componentBit adj q
  have hq : b q = true := by simp [b, componentBit, Reach.refl]
  have ht : b t = false := by simp [b, componentBit, hp]
  refine ⟨List.replicate realCount b, by simp, ?_, ?_, ?_⟩
  · intro c hc
    have he : c = b := List.eq_of_mem_replicate hc
    subst c
    exact componentBit_coherent adj q hs
  · rw [bitSum_replicate, hq]
    exact hr
  · rw [bitSum_replicate, ht]
    rfl

/-- Exact bit criterion, conditional only on the real-count parity relation. -/
theorem graph_bit_iff {V : Type} (adj : V → V → Prop) (q t : V)
    (realCount degree : Nat) (hr : realCount % 2 = degree % 2)
    (hs : ∀ u v, adj u v → adj v u) :
    BitModel adj q t realCount degree ↔ degree % 2 = 0 ∨ ¬ Reach adj q t := by
  classical
  constructor
  · intro hm
    by_cases hd : degree % 2 = 0
    · exact Or.inl hd
    · right
      intro hp
      exact path_obstruction hp (by omega) hm
  · rintro (hd | hp)
    · exact even_witness adj q t realCount degree hr hd
    · exact disconnected_witness adj q t realCount degree hr hs hp

/-- Specialization to the actual odd-edge multiset construction. -/
theorem odd_edge_bit_iff {V : Type} (E : List (Edge V)) (q t : V)
    (realCount degree : Nat) (hr : realCount % 2 = degree % 2) :
    BitModel (OddAdj E) q t realCount degree ↔
      degree % 2 = 0 ∨ ¬ Reach (OddAdj E) q t :=
  graph_bit_iff _ _ _ _ _ hr (fun _ _ h => oddAdj_symm h)

/-- Degree parity from the real/complex place count, n = r1 + 2 r2. -/
theorem place_count_bit_iff {V : Type} (E : List (Edge V)) (q t : V)
    (r1 r2 : Nat) : BitModel (OddAdj E) q t r1 (r1 + 2*r2) ↔
      (r1 + 2*r2) % 2 = 0 ∨ ¬ Reach (OddAdj E) q t :=
  odd_edge_bit_iff E q t r1 (r1 + 2*r2) (by omega)

/-- Path of length n on vertices 0,...,n, edge i joining i to i+1. -/
def PathAdj (n : Nat) (a : Nat → Nat) (u v : Nat) : Prop :=
  ∃ i, i < n ∧ a i % 2 = 1 ∧ ((u = i ∧ v = i+1) ∨ (v = i ∧ u = i+1))

theorem pathAdj_symm {n : Nat} {a : Nat → Nat} {u v : Nat}
    (h : PathAdj n a u v) : PathAdj n a v u := by
  obtain ⟨i, hi, ho, hends⟩ := h
  exact ⟨i, hi, ho, hends.elim Or.inr Or.inl⟩

theorem path_reach_all_odd {n : Nat} {a : Nat → Nat}
    (h : ∀ i < n, a i % 2 = 1) : Reach (PathAdj n a) 0 n := by
  have walk : ∀ k ≤ n, Reach (PathAdj n a) 0 k := by
    intro k
    induction k with
    | zero => intro _; exact Reach.refl
    | succ k ih =>
      intro hk
      exact Reach.step (ih (by omega)) ⟨k, by omega, h k (by omega), Or.inl ⟨rfl, rfl⟩⟩
  exact walk n (by omega)

/-- Missing / even edge k is a cut: no reachable vertex exceeds k. -/
theorem path_cut {n k : Nat} {a : Nat → Nat} {v : Nat}
    (_hk : k < n) (he : a k % 2 = 0) (hp : Reach (PathAdj n a) 0 v) : v ≤ k := by
  induction hp with
  | refl => omega
  | step p e ih =>
    obtain ⟨i, hi, ho, hends⟩ := e
    have hne : i ≠ k := by
      intro h
      subst i
      omega
    rcases hends with ⟨hu, hv⟩ | ⟨hv, hu⟩ <;> omega

/-- Exact connectivity of any multiplicity-weighted finite path. -/
theorem path_reach_iff {n : Nat} {a : Nat → Nat} :
    Reach (PathAdj n a) 0 n ↔ ∀ i < n, a i % 2 = 1 := by
  constructor
  · intro hp i hi
    by_cases h : a i % 2 = 1
    · exact h
    · have he : a i % 2 = 0 := by omega
      have hc := path_cut hi he hp
      omega
  · exact path_reach_all_odd

/-- The finite edge list of this path. -/
def pathEdges (n : Nat) (a : Nat → Nat) : List (Edge Nat) :=
  (List.range n).map (fun i => ⟨i, i+1, a i⟩)

theorem path_list_adj (n : Nat) (a : Nat → Nat) (u v : Nat) :
    OddAdj (pathEdges n a) u v ↔ PathAdj n a u v := by
  constructor
  · rintro ⟨edge, hm, ho, hend⟩
    obtain ⟨i, hi, he⟩ := List.mem_map.mp hm
    subst edge
    refine ⟨i, List.mem_range.mp hi, ho, ?_⟩
    rcases hend with ⟨h1,h2⟩ | ⟨h1,h2⟩
    · exact Or.inl ⟨h1.symm,h2.symm⟩
    · exact Or.inr ⟨h1.symm,h2.symm⟩
  · rintro ⟨i, hi, ho, hend⟩
    refine ⟨⟨i,i+1,a i⟩, List.mem_map.mpr ⟨i,List.mem_range.mpr hi,rfl⟩,ho,?_⟩
    rcases hend with ⟨h1,h2⟩ | ⟨h1,h2⟩
    · exact Or.inl ⟨h1.symm,h2.symm⟩
    · exact Or.inr ⟨h1.symm,h2.symm⟩

theorem reach_congr {V : Type} (adj adj' : V → V → Prop) (q t : V)
    (he : ∀ u v, adj u v ↔ adj' u v) : Reach adj q t ↔ Reach adj' q t := by
  constructor
  · intro hp
    induction hp with
    | refl => exact Reach.refl
    | step p e ih => exact Reach.step ih ((he _ _).mp e)
  · intro hp
    induction hp with
    | refl => exact Reach.refl
    | step p e ih => exact Reach.step ih ((he _ _).mpr e)

/-- Exact bit criterion for the finite list of path edges, arbitrary multiplicities. -/
theorem path_list_bit_iff (n : Nat) (a : Nat → Nat) (realCount degree : Nat)
    (hr : realCount % 2 = degree % 2) :
    BitModel (OddAdj (pathEdges n a)) 0 n realCount degree ↔
      degree % 2 = 0 ∨ ¬ (∀ i < n, a i % 2 = 1) := by
  rw [odd_edge_bit_iff _ _ _ _ _ hr,
      reach_congr _ _ _ _ (path_list_adj n a), path_reach_iff]

/-- Over Q (one real place), the full path of multiplicity one fails. -/
theorem full_path_fails (n : Nat) : ¬ BitModel (PathAdj n (fun _ => 1)) 0 n 1 1 :=
  path_obstruction (path_reach_all_odd (by simp)) (by decide)

/-- Every proper subfamily (one omitted edge, others arbitrary) works over Q. -/
theorem proper_path_works (n : Nat) (a : Nat → Nat) (k : Nat)
    (hk : k < n) (hm : a k = 0) : BitModel (PathAdj n a) 0 n 1 1 := by
  apply disconnected_witness _ _ _ _ _ (by decide) (fun _ _ h => pathAdj_symm h)
  intro hp
  have hc := path_cut hk (by simp [hm]) hp
  omega

/-- Repeating one edge restores a model on the whole path over Q. -/
theorem repetition_restores (n k : Nat) (hk : k < n) :
    BitModel (PathAdj n (fun i => if i = k then 2 else 1)) 0 n 1 1 := by
  apply disconnected_witness _ _ _ _ _ (by decide) (fun _ _ h => pathAdj_symm h)
  intro hp
  have hc := path_cut hk (by simp) hp
  omega

/-- Quantified arbitrary-length consequence (n≥2 as in the paper). -/
theorem arbitrarily_long_paths (n : Nat) (_hn : 2 ≤ n) :
    (¬ BitModel (PathAdj n (fun _ => 1)) 0 n 1 1) ∧
    (∀ a : Nat → Nat, (∃ k < n, a k = 0) → BitModel (PathAdj n a) 0 n 1 1) ∧
    (∀ k < n, BitModel (PathAdj n (fun i => if i = k then 2 else 1)) 0 n 1 1) := by
  refine ⟨full_path_fails n, ?_, ?_⟩
  · rintro a ⟨k, hk, hm⟩
    exact proper_path_works n a k hk hm
  · exact repetition_restores n

/-- A literal proper subfamily is represented by a zero/one edge indicator. -/
theorem proper_subfamily_list_works (n : Nat) (chosen : List Nat) (k : Nat)
    (hk : k < n) (hm : k ∉ chosen) :
    BitModel (OddAdj (pathEdges n (fun i => if i ∈ chosen then 1 else 0))) 0 n 1 1 := by
  apply (path_list_bit_iff n _ 1 1 (by decide)).mpr
  right
  intro h
  have hf := h k hk
  simp [hm] at hf

#print axioms odd_edge_bit_iff
#print axioms place_count_bit_iff
#print axioms path_list_bit_iff
#print axioms proper_subfamily_list_works
#print axioms path_reach_iff
#print axioms arbitrarily_long_paths
end GraphBits

/-! The extension below works with raw records, possibly repeated or
reversed. A sum is first taken over *each unordered endpoint pair*; its
parity, not the parity of each individual record, governs the graph.
The original GraphBits definitions are preserved above. -/
namespace GraphBits.Totals

def joins {V : Type} (e : Edge V) (u v : V) : Prop :=
  (e.u = u ∧ e.v = v) ∨ (e.u = v ∧ e.v = u)

instance {V : Type} [DecidableEq V] (e : Edge V) (u v : V) :
    Decidable (joins e u v) := inferInstanceAs (Decidable
      ((e.u = u ∧ e.v = v) ∨ (e.u = v ∧ e.v = u)))

theorem joins_symm {V : Type} (e : Edge V) (u v : V) :
    joins e u v ↔ joins e v u :=
  ⟨fun h => h.elim Or.inr Or.inl, fun h => h.elim Or.inr Or.inl⟩

theorem joins_same {V : Type} {e d : Edge V}
    (h : joins e d.u d.v) (u v : V) :
    joins e u v ↔ joins d u v := by
  rcases h with ⟨h1,h2⟩ | ⟨h1,h2⟩
  · unfold joins
    rw [h1,h2]
  · unfold joins
    rw [h1,h2]
    constructor <;> rintro (⟨a,b⟩ | ⟨a,b⟩)
    · exact Or.inr ⟨b,a⟩
    · exact Or.inl ⟨b,a⟩
    · exact Or.inr ⟨b,a⟩
    · exact Or.inl ⟨b,a⟩

/-- Sum multiplicities of all records joining the indicated endpoints. -/
def total {V : Type} [DecidableEq V] : List (Edge V) → V → V → Nat
  | [], _, _ => 0
  | e::E, u, v => (if joins e u v then e.multiplicity else 0) + total E u v

theorem total_symm {V : Type} [DecidableEq V] (E : List (Edge V)) (u v : V) :
    total E u v = total E v u := by
  induction E with
  | nil => rfl
  | cons e E ih => simp only [total, joins_symm e u v, ih]

theorem total_append {V : Type} [DecidableEq V] (E F : List (Edge V)) (u v : V) :
    total (E ++ F) u v = total E u v + total F u v := by
  induction E with
  | nil => simp [total]
  | cons e E ih => simp [total, ih, Nat.add_assoc]

def combined {V : Type} (e d : Edge V) : Edge V :=
  ⟨d.u, d.v, e.multiplicity+d.multiplicity⟩

/-- Insert a record, merging it into the first matching unordered pair. -/
def insert {V : Type} [DecidableEq V] (e : Edge V) : List (Edge V) → List (Edge V)
  | [] => [e]
  | d::ds => if joins e d.u d.v then combined e d :: ds else d :: insert e ds

/-- This aggregation is valid for arbitrary length, orientation, zeros and loops. -/
def merge {V : Type} [DecidableEq V] : List (Edge V) → List (Edge V)
  | [] => []
  | e::E => insert e (merge E)

theorem insert_total {V : Type} [DecidableEq V] (e : Edge V) (E : List (Edge V)) (u v : V) :
    total (insert e E) u v =
      (if joins e u v then e.multiplicity else 0) + total E u v := by
  induction E with
  | nil => rfl
  | cons d ds ih =>
    by_cases h : joins e d.u d.v
    · have hm := joins_same h u v
      simp only [insert, ite_eq_left h, total, combined]
      change (if joins d u v then e.multiplicity+d.multiplicity else 0) + total ds u v =
        (if joins e u v then e.multiplicity else 0) +
          ((if joins d u v then d.multiplicity else 0) + total ds u v)
      by_cases hd : joins d u v
      · simp only [ite_eq_left hd, ite_eq_left (hm.mpr hd)]
        omega
      · simp only [ite_eq_right hd, ite_eq_right (fun he => hd (hm.mp he))]
        omega
    · simp only [insert, ite_eq_right h, total, ih]
      omega

theorem merge_total {V : Type} [DecidableEq V] (E : List (Edge V)) (u v : V) :
    total (merge E) u v = total E u v := by
  induction E with
  | nil => rfl
  | cons e E ih => simp only [merge, insert_total, ih, total]

/-- Endpoint uniqueness, treating both orientations as the same pair. -/
def pairUnique {V : Type} : List (Edge V) → Prop
  | [] => True
  | e::E => (∀ d ∈ E, ¬ joins d e.u e.v) ∧ pairUnique E

theorem joins_pair_symm {V : Type} {e d : Edge V} (h : joins e d.u d.v) :
    joins d e.u e.v := by
  rcases h with ⟨hu,hv⟩ | ⟨hu,hv⟩
  · exact Or.inl ⟨hu.symm,hv.symm⟩
  · exact Or.inr ⟨hv.symm,hu.symm⟩

theorem combined_joins {V : Type} (e d : Edge V) (u v : V) :
    joins (combined e d) u v ↔ joins d u v := Iff.rfl

-- A pair absent from the inserted record and all old entries remains absent.
theorem insert_absent {V : Type} [DecidableEq V] (e : Edge V) (E : List (Edge V))
    (u v : V) (he : ¬ joins e u v) (hE : ∀ d ∈ E, ¬ joins d u v) :
    ∀ d ∈ insert e E, ¬ joins d u v := by
  induction E with
  | nil =>
    intro d hd
    simp [insert] at hd
    subst d
    exact he
  | cons d ds ih =>
    by_cases h : joins e d.u d.v
    · intro c hc
      simp only [insert, ite_eq_left h, List.mem_cons] at hc
      rcases hc with hh | hh
      · subst c
        exact (fun hc' => hE d (by simp) ((combined_joins e d u v).mp hc'))
      · exact hE c (by simp [hh])
    · intro c hc
      simp only [insert, ite_eq_right h, List.mem_cons] at hc
      rcases hc with hh | hh
      · subst c
        exact hE d (by simp)
      · exact ih (fun a ha => hE a (by simp [ha])) c hh

theorem insert_unique {V : Type} [DecidableEq V] (e : Edge V) (E : List (Edge V))
    (hE : pairUnique E) : pairUnique (insert e E) := by
  induction E with
  | nil => simp [insert, pairUnique]
  | cons d ds ih =>
    change (∀ c ∈ ds, ¬ joins c d.u d.v) ∧ pairUnique ds at hE
    by_cases h : joins e d.u d.v
    · simp only [insert, ite_eq_left h, pairUnique]
      exact hE
    · simp only [insert, ite_eq_right h, pairUnique]
      exact ⟨insert_absent e ds d.u d.v h hE.1, ih hE.2⟩

theorem merge_unique {V : Type} [DecidableEq V] (E : List (Edge V)) :
    pairUnique (merge E) := by
  induction E with
  | nil => trivial
  | cons e E ih => exact insert_unique e (merge E) ih

theorem total_zero_if_absent {V : Type} [DecidableEq V] (E : List (Edge V)) (u v : V)
    (h : ∀ d ∈ E, ¬ joins d u v) : total E u v = 0 := by
  induction E with
  | nil => rfl
  | cons e E ih => simp only [total, ite_eq_right (h e (by simp)), Nat.zero_add,
      ih (fun d hd => h d (by simp [hd]))]

/-- On aggregated data, the old existential odd adjacency equals odd total. -/
theorem unique_odd_iff {V : Type} [DecidableEq V] (E : List (Edge V)) (u v : V)
    (hE : pairUnique E) : OddAdj E u v ↔ total E u v % 2 = 1 := by
  induction E with
  | nil => simp [OddAdj, total]
  | cons e E ih =>
    change (∀ d ∈ E, ¬ joins d e.u e.v) ∧ pairUnique E at hE
    by_cases he : joins e u v
    · have habs : ∀ d ∈ E, ¬ joins d u v := by
        intro d hd hm
        have hj : joins d e.u e.v := by
          rcases he with ⟨h1,h2⟩ | ⟨h1,h2⟩
          · rwa [h1,h2]
          · rw [h1,h2]
            exact (joins_symm d u v).mp hm
        exact hE.1 d hd hj
      -- The endpoint equality of the first record makes all other joins impossible.
      have ht := total_zero_if_absent E u v habs
      simp only [total, ite_eq_left he, ht, Nat.add_zero]
      constructor
      · rintro ⟨d,hd,ho,hm⟩
        rcases List.mem_cons.mp hd with hh | hh
        · subst d
          exact ho
        · exact False.elim (habs d hh hm)
      · intro h
        exact ⟨e,by simp,h,he⟩
    · simp only [total, ite_eq_right he, Nat.zero_add]
      rw [← ih hE.2]
      constructor
      · rintro ⟨d,hd,ho,hm⟩
        rcases List.mem_cons.mp hd with hh | hh
        · subst d
          exact False.elim (he hm)
        · exact ⟨d,hh,ho,hm⟩
      · rintro ⟨d,hd,ho,hm⟩
        exact ⟨d,by simp [hd],ho,hm⟩

def TotalOddAdj {V : Type} [DecidableEq V] (E : List (Edge V)) (u v : V) : Prop :=
  total E u v % 2 = 1

theorem merge_odd_iff {V : Type} [DecidableEq V] (E : List (Edge V)) (u v : V) :
    OddAdj (merge E) u v ↔ TotalOddAdj E u v := by
  rw [unique_odd_iff _ _ _ (merge_unique E), merge_total]
  rfl

theorem total_adj_symm {V : Type} [DecidableEq V] (E : List (Edge V)) (u v : V) :
    TotalOddAdj E u v → TotalOddAdj E v u := by
  unfold TotalOddAdj
  rw [total_symm E u v]
  exact id

def bit (b : Bool) : Nat := if b then 1 else 0

/-- The raw pair equation is the sum of the record contributions,
before reducing modulo 2. No per-record parity equation is imposed. -/
def pairEquationSum {V : Type} [DecidableEq V] (b : V → Bool)
    (E : List (Edge V)) (u v : V) : Nat :=
  match E with
  | [] => 0
  | e::es => (if joins e u v then e.multiplicity * (bit (b u) + bit (b v)) else 0)
       + pairEquationSum b es u v

theorem pairEquation_sum_eq {V : Type} [DecidableEq V] (b : V → Bool)
    (E : List (Edge V)) (u v : V) :
    pairEquationSum b E u v = total E u v * (bit (b u) + bit (b v)) := by
  induction E with
  | nil => simp [pairEquationSum,total]
  | cons e es ih =>
    simp only [pairEquationSum,total,ih,Nat.add_mul]
    split <;> simp

def PairEquations {V : Type} [DecidableEq V] (E : List (Edge V)) (b : V → Bool) : Prop :=
  ∀ u v, pairEquationSum b E u v % 2 = 0

theorem bool_parity {m : Nat} (a b : Bool) :
    m * (bit a + bit b) % 2 = 0 ↔ (m % 2 = 1 → a = b) := by
  cases a <;> cases b <;> simp [bit] <;> omega

theorem pairEquations_iff {V : Type} [DecidableEq V] (E : List (Edge V))
    (b : V → Bool) : PairEquations E b ↔ Coherent (TotalOddAdj E) b := by
  unfold PairEquations Coherent TotalOddAdj
  constructor
  · intro h u v
    have hh := h u v
    rw [pairEquation_sum_eq] at hh
    exact (bool_parity (b u) (b v)).mp hh
  · intro h u v
    rw [pairEquation_sum_eq]
    exact (bool_parity (b u) (b v)).mpr (h u v)

def RawBitModel {V : Type} [DecidableEq V] (E : List (Edge V)) (q t : V)
    (realCount degree : Nat) : Prop :=
  ∃ xs : List (V → Bool), xs.length = realCount ∧
    (∀ b ∈ xs, PairEquations E b) ∧
    bitSum xs q % 2 = degree % 2 ∧ bitSum xs t % 2 = 0

theorem raw_model_iff {V : Type} [DecidableEq V] (E : List (Edge V)) (q t : V)
    (realCount degree : Nat) :
    RawBitModel E q t realCount degree ↔ BitModel (TotalOddAdj E) q t realCount degree := by
  unfold RawBitModel BitModel
  constructor
  · rintro ⟨xs,hlen,h,hq,ht⟩
    exact ⟨xs,hlen,fun b hb => (pairEquations_iff E b).mp (h b hb),hq,ht⟩
  · rintro ⟨xs,hlen,h,hq,ht⟩
    exact ⟨xs,hlen,fun b hb => (pairEquations_iff E b).mpr (h b hb),hq,ht⟩

theorem raw_graph_bit_iff {V : Type} [DecidableEq V] (E : List (Edge V))
    (q t : V) (realCount degree : Nat) (hr : realCount % 2 = degree % 2) :
    RawBitModel E q t realCount degree ↔
      degree % 2 = 0 ∨ ¬ Reach (OddAdj (merge E)) q t := by
  rw [raw_model_iff, graph_bit_iff _ _ _ _ _ hr (total_adj_symm E),
      reach_congr _ _ q t (fun u v => (merge_odd_iff E u v).symm)]

/-- Raw records for a specified path may repeat edges or reverse them.
The only requirement is that no odd-total adjacency lies off that path.
The exact criterion then uses the sums of all records along each link. -/
theorem raw_path_bit_iff (E : List (Edge Nat)) (n realCount degree : Nat)
    (hr : realCount % 2 = degree % 2)
    (pathSupport : ∀ u v, TotalOddAdj E u v →
       ∃ i < n, (u = i ∧ v = i+1) ∨ (v = i ∧ u = i+1)) :
    RawBitModel E 0 n realCount degree ↔
      degree % 2 = 0 ∨ ¬ (∀ i < n, total E i (i+1) % 2 = 1) := by
  have hh : ∀ u v, TotalOddAdj E u v ↔ PathAdj n (fun i => total E i (i+1)) u v := by
    intro u v
    constructor
    · intro h
      obtain ⟨i,hi,he⟩ := pathSupport u v h
      refine ⟨i,hi,?_,he⟩
      rcases he with ⟨hu,hv⟩ | ⟨hv,hu⟩
      · simpa [TotalOddAdj,hu,hv] using h
      · simpa [TotalOddAdj,hu,hv,total_symm E (i+1) i] using h
    · rintro ⟨i,_,hi,he⟩
      rcases he with ⟨hu,hv⟩ | ⟨hv,hu⟩
      · simpa [TotalOddAdj,hu,hv] using hi
      · simpa [TotalOddAdj,hu,hv,total_symm E (i+1) i] using hi
  rw [raw_model_iff,graph_bit_iff _ _ _ _ _ hr (total_adj_symm E),
      reach_congr _ _ _ _ hh,path_reach_iff]

theorem odd_total_has_record {V : Type} [DecidableEq V] (E : List (Edge V))
    (u v : V) (h : TotalOddAdj E u v) :
    ∃ e ∈ E, joins e u v := by
  classical
  by_cases hh : ∃ e ∈ E, joins e u v
  · exact hh
  · have habs : ∀ e ∈ E, ¬ joins e u v := by
      intro e he hj
      exact hh ⟨e,he,hj⟩
    unfold TotalOddAdj at h
    rw [total_zero_if_absent E u v habs] at h
    omega

/-- A simpler sufficient input for a raw path: every listed record
joins adjacent vertices of the indicated path (in either orientation). -/
theorem raw_path_from_records (E : List (Edge Nat)) (n realCount degree : Nat)
    (hr : realCount % 2 = degree % 2)
    (onPath : ∀ e ∈ E, ∃ i < n, joins e i (i+1)) :
    RawBitModel E 0 n realCount degree ↔
      degree % 2 = 0 ∨ ¬ (∀ i < n, total E i (i+1) % 2 = 1) := by
  apply raw_path_bit_iff E n realCount degree hr
  intro u v h
  obtain ⟨e,he,hends⟩ := odd_total_has_record E u v h
  obtain ⟨i,hi,hiends⟩ := onPath e he
  refine ⟨i,hi,?_⟩
  rcases hiends with ⟨h1,h2⟩ | ⟨h1,h2⟩ <;>
    rcases hends with ⟨h3,h4⟩ | ⟨h3,h4⟩
  · exact Or.inl ⟨h3.symm.trans h1,h4.symm.trans h2⟩
  · exact Or.inr ⟨h3.symm.trans h1,h4.symm.trans h2⟩
  · exact Or.inr ⟨h4.symm.trans h2,h3.symm.trans h1⟩
  · exact Or.inl ⟨h4.symm.trans h2,h3.symm.trans h1⟩

/-- Two identical-multiplicity reverse records impose no parity constraint,
even though each record separately may have an odd multiplicity. -/
theorem reverse_pair_cancels {V : Type} [DecidableEq V] (u v : V) (m : Nat)
    (b : V → Bool) : PairEquations [⟨u,v,m⟩,⟨v,u,m⟩] b := by
  apply (pairEquations_iff _ b).mpr
  intro x y ho
  have hh : joins (⟨u,v,m⟩ : Edge V) x y ↔ joins (⟨v,u,m⟩ : Edge V) x y :=
    joins_same (e := ⟨u,v,m⟩) (d := ⟨v,u,m⟩) (Or.inr ⟨rfl,rfl⟩) x y
  unfold TotalOddAdj at ho
  by_cases he : joins (⟨u,v,m⟩ : Edge V) x y
  · simp only [total, ite_eq_left he, ite_eq_left (hh.mp he), Nat.add_zero] at ho
    omega
  · simp only [total, ite_eq_right he, ite_eq_right (fun h => he (hh.mpr h)), Nat.add_zero] at ho
    omega

#print axioms total_append
#print axioms merge_total
#print axioms merge_unique
#print axioms merge_odd_iff
#print axioms pairEquation_sum_eq
#print axioms pairEquations_iff
#print axioms raw_graph_bit_iff
#print axioms raw_path_bit_iff
#print axioms raw_path_from_records
#print axioms reverse_pair_cancels

end GraphBits.Totals

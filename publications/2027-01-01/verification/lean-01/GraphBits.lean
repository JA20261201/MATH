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

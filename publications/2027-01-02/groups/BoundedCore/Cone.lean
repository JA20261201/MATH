import Std

/-!
C333. Basis-level extension of a pair of square-zero alternating arrows.
On each side the old basis is ordered by outgoing sources, incoming
targets, then unused directions. An edge is labelled by its source index
in the list of edges, not by the vector index in the extended space.
This file concerns the split-basis combinatorics, not the reduction of
linear maps to split bases or the preservation of diagram output.
-/

namespace C333Cone

def cone (a b i z P Z H : Nat) : Prop :=
  i <= P /\ z <= Z /\ a <= i + Z + H /\ b <= z + P + H

/-- On one side, the first a slots are old. Every outgoing source in
the old space is unchanged, and old incoming targets stay in place.
The incoming targets of new arrows can be old unused directions. -/
def slots (a i z P Z w : Nat) (src dst : Nat -> Nat) : Prop :=
  a <= w /\ i <= P /\ z <= Z /\
  (forall j, j < P -> src j < w) /\
  (forall j, j < Z -> dst j < w) /\
  (forall j k, j < P -> k < P -> src j = src k -> j = k) /\
  (forall j k, j < Z -> k < Z -> dst j = dst k -> j = k) /\
  (forall j k, j < P -> k < Z -> Not (src j = dst k)) /\
  (forall j, j < i -> src j = j) /\
  (forall j, j < z -> dst j = i + j) /\
  (forall j, i <= j -> j < P -> a <= src j)

def source (a i j : Nat) : Nat :=
  if j < i then j else a + (j - i)

def target (a i P j : Nat) : Nat :=
  if i + j < a then i + j else P + j

theorem constructSlots {a i z P Z w : Nat} (old : i + z <= a)
    (pi : i <= P) (qz : z <= Z) (room : a + P <= w + i)
    (total : P + Z <= w) :
    slots a i z P Z w (source a i) (target a i P) := by
  refine ⟨by omega, pi, qz, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro j hj
    unfold source
    split <;> omega
  · intro j hj
    unfold target
    split <;> omega
  · intro j k hj hk
    unfold source
    split <;> split <;> omega
  · intro j k hj hk
    unfold target
    split <;> split <;> omega
  · intro j k hj hk
    unfold source target
    split <;> split <;> omega
  · intro j hj
    exact ite_eq_left hj
  · intro j hj
    exact ite_eq_left (by omega)
  · intro j hj hP
    unfold source
    split <;> omega

/-- Finite pigeonhole bound, with no monotonicity assumption. -/
theorem countSlots {m n : Nat} (f : Nat -> Nat)
    (bound : forall j, j < m -> f j < n)
    (inj : forall j k, j < m -> k < m -> f j = f k -> j = k) :
    m <= n := by
  have distinct : ((List.range m).map f).Nodup := by
    apply List.pairwise_map.mpr
    apply List.Pairwise.imp_of_mem _ List.nodup_range
    intro j k hj hk diff eq
    exact diff (inj j k (List.mem_range.mp hj) (List.mem_range.mp hk) eq)
  have sub : (List.range m).map f ⊆ List.range n := by
    intro x hx
    obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hx
    exact List.mem_range.mpr (bound j (List.mem_range.mp hj))
  simpa using distinct.length_le_of_subset sub

theorem necessaryRoom {a i z P Z w : Nat} {src dst : Nat -> Nat}
    (ok : slots a i z P Z w src dst) : a + P <= w + i := by
  obtain ⟨aw, ip, _, bound, _, inj, _, _, _, _, extra⟩ := ok
  have h : P - i <= w - a := by
    apply countSlots (fun j => src (i + j) - a)
    · intro j hj
      have := bound (i + j) (by omega)
      have lo := extra (i+j) (by omega) (by omega)
      omega
    · intro j k hj hk eq
      have l := extra (i+j) (by omega) (by omega)
      have r := extra (i+k) (by omega) (by omega)
      have := inj (i+j) (i+k) (by omega) (by omega) (by omega)
      omega
  omega

/-- The edge with index j < P joins srcA j to dstB j;
the edge with index k < Z joins srcB k to dstA k. The disjointness
conditions on both sides prohibit nonzero two-step compositions. -/
def extension (a b i z P Z w : Nat) : Prop :=
  exists srcA dstA srcB dstB : Nat -> Nat,
    slots a i z P Z w srcA dstA /\ slots b z i Z P w srcB dstB

theorem extensionIff {a b i z P Z H : Nat} (ha : i + z <= a) (hb : i + z <= b) :
    extension a b i z P Z (P + Z + H) <-> cone a b i z P Z H := by
  constructor
  · rintro ⟨_, _, _, _, left, right⟩
    have l := necessaryRoom left
    have r := necessaryRoom right
    exact ⟨left.2.1, right.2.1, by omega, by omega⟩
  · rintro ⟨ip, zq, la, lb⟩
    exact ⟨_, _, _, _, constructSlots ha ip zq (by omega) (by omega),
      constructSlots (by omega) zq ip (by omega) (by omega)⟩

/-- At a given height, each rank takes its least possible value. -/
def rankAt (d i z h : Nat) : Nat := i + (d - (i + z) - h)

def top (a b i z : Nat) : Nat := max (a - (i + z)) (b - (i + z))

theorem atHeight {a b i z P Z H : Nat} :
    cone a b i z P Z H <->
      rankAt b i z H <= P /\ rankAt a z i H <= Z := by
  unfold cone rankAt
  omega

theorem generated {a b i z P Z H : Nat} :
    cone a b i z P Z H <->
    exists h, h <= top a b i z /\ h <= H /\
      rankAt b i z h <= P /\ rankAt a z i h <= Z := by
  rw [atHeight]
  unfold rankAt top
  constructor
  · intro ok
    exact ⟨min H (max (a - (i + z)) (b - (i + z))), by omega⟩
  · rintro ⟨h, _, _, _, _⟩
    omega

def minimal (a b i z P Z H : Nat) : Prop :=
  cone a b i z P Z H /\
    forall p q h, cone a b i z p q h -> p <= P -> q <= Z -> h <= H ->
      p = P /\ q = Z /\ h = H

theorem minimalIff {a b i z P Z H : Nat} :
    minimal a b i z P Z H <->
    H <= top a b i z /\ P = rankAt b i z H /\ Z = rankAt a z i H := by
  constructor
  · rintro ⟨ok, least⟩
    obtain ⟨h, ht, hh, hp, hz⟩ := generated.mp ok
    obtain ⟨eqp, eqz, eqh⟩ := least _ _ h (atHeight.mpr ⟨Nat.le_refl _, Nat.le_refl _⟩) hp hz hh
    subst h
    exact ⟨ht, eqp.symm, eqz.symm⟩
  · rintro ⟨ht, rfl, rfl⟩
    refine ⟨atHeight.mpr ⟨Nat.le_refl _, Nat.le_refl _⟩, ?_⟩
    intro p q h ok hp hq hh
    have bounds := atHeight.mp ok
    unfold top at ht
    unfold rankAt at hp hq bounds ⊢
    omega

theorem minimalSize {a b i z P Z H : Nat} (ha : i + z <= a) (hb : i + z <= b)
    (ok : minimal a b i z P Z H) :
    P + Z + H + i + z <= a + b := by
  obtain ⟨ht, rfl, rfl⟩ := minimalIff.mp ok
  unfold top at ht
  unfold rankAt
  omega

theorem clip {a b i z P Z H cap : Nat} (ha : i + z <= a) (hb : i + z <= b)
    (size : a + b <= cap + i + z) :
    cone a b i z P Z H <-> cone a b i z (min P cap) (min Z cap) (min H cap) := by
  unfold cone
  omega

/-- Uniform clipping for any family of bounded signatures. -/
def spectrum (sig : Nat -> Nat -> Nat -> Nat -> Prop) (P Z H : Nat) : Prop :=
  exists a b i z, sig a b i z /\ cone a b i z P Z H

theorem clipSpectrum {sig : Nat -> Nat -> Nat -> Nat -> Prop} {cap P Z H : Nat}
    (bounded : forall a b i z, sig a b i z ->
      i + z <= a /\ i + z <= b /\ a + b <= cap) :
    spectrum sig P Z H <-> spectrum sig (min P cap) (min Z cap) (min H cap) := by
  constructor
  · rintro ⟨a, b, i, z, member, ok⟩
    obtain ⟨ha, hb, sum⟩ := bounded a b i z member
    exact ⟨a, b, i, z, member, (clip ha hb (by omega)).mp ok⟩
  · rintro ⟨a, b, i, z, member, ok⟩
    obtain ⟨ha, hb, sum⟩ := bounded a b i z member
    exact ⟨a, b, i, z, member, (clip ha hb (by omega)).mpr ok⟩

/-- The whole union is generated by its members of total size at most
cap, even if the indexing family has repeated or redundant cones. -/
theorem boundedGenerators {sig : Nat -> Nat -> Nat -> Nat -> Prop} {cap P Z H : Nat}
    (bounded : forall a b i z, sig a b i z ->
      i + z <= a /\ i + z <= b /\ a + b <= cap) :
    spectrum sig P Z H <->
      exists p q h, p + q + h <= cap /\ spectrum sig p q h /\
        p <= P /\ q <= Z /\ h <= H := by
  constructor
  · rintro ⟨a, b, i, z, member, ok⟩
    obtain ⟨ha, hb, sum⟩ := bounded a b i z member
    obtain ⟨h, ht, hh, hp, hq⟩ := generated.mp ok
    have least : minimal a b i z (rankAt b i z h) (rankAt a z i h) h :=
      minimalIff.mpr ⟨ht, rfl, rfl⟩
    have size := minimalSize ha hb least
    exact ⟨_, _, h, by omega, ⟨a, b, i, z, member, least.1⟩, hp, hq, hh⟩
  · rintro ⟨p, q, h, _, ⟨a, b, i, z, member, ok⟩, hp, hq, hh⟩
    refine ⟨a, b, i, z, member, ?_⟩
    unfold cone at ok ⊢
    omega

end C333Cone

#print axioms C333Cone.cone
#print axioms C333Cone.slots
#print axioms C333Cone.source
#print axioms C333Cone.target
#print axioms C333Cone.constructSlots
#print axioms C333Cone.countSlots
#print axioms C333Cone.necessaryRoom
#print axioms C333Cone.extension
#print axioms C333Cone.extensionIff
#print axioms C333Cone.rankAt
#print axioms C333Cone.top
#print axioms C333Cone.atHeight
#print axioms C333Cone.generated
#print axioms C333Cone.minimal
#print axioms C333Cone.minimalIff
#print axioms C333Cone.minimalSize
#print axioms C333Cone.clip
#print axioms C333Cone.spectrum
#print axioms C333Cone.clipSpectrum
#print axioms C333Cone.boundedGenerators
